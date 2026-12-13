"""Fixed-depth exact-overlap and finite-shot size sweep for the Figure 5 cascade."""
import argparse
import csv
from pathlib import Path

from figure5 import ansatz

import numpy as np
from scipy.optimize import minimize
from figure5.measurements import infidelity

from figure5.calibration import (
    CNOT_LAYERS, FIT_SEED, load_fitting_protocol,
)
from figure5.model import (
    ROOT, SEED, TOMOGRAPHY_REPEATS, build_targets, make_scorer,
)

SIZES = tuple(2**power for power in range(2, 15))
BUDGETS = (1000, 10000, 100000)


def load_previous_8192():
    path = ROOT / "data/cascade_crossover_8192_shot_sweep.csv"
    with path.open() as stream:
        return [r for r in csv.DictReader(stream)
                if int(r["accepted_shots_per_method"]) in BUDGETS]


def sweep_size(size, layers, writer, stream, previous_8192, tomography_cache):
    data = build_targets(size)
    score = make_scorer(data)
    times, targets = data[3], data[5]
    setup = {shots: load_fitting_protocol(data, size, shots, layers) for shots in BUDGETS}
    prepare, initial_angles, initial_prior, _, _, _ = setup[BUDGETS[0]]

    # Every arm sees the same checkpoint sequence. The exact-overlap
    # arm feeds its own fitted angles forward through that sequence.
    sites = size.bit_length() - 1
    permutations = ansatz.cnot_permutations(sites)
    angles = initial_angles.copy()
    for i, target in enumerate(targets[:-1]):
        result = minimize(
            ansatz.hea_loss, angles, args=(permutations, target, sites),
            jac=True, method="L-BFGS-B", options={"maxiter": 200, "ftol": 0.0, "gtol": 0.0}
        )
        angles = result.x.copy()
        estimate = prepare(angles)
        writer.writerow([size, layers, sites, "exact overlap", "", 0, i + 1,
                         times[i], times[i + 1], score(i, estimate), result.fun, result.nit, ""])

    for shots in BUDGETS:
        cached = [r for r in previous_8192 if int(r["components"]) == size
                  and int(r["accepted_shots_per_method"]) == shots]
        if cached:
            assert len(cached) == TOMOGRAPHY_REPEATS * (len(times) - 1)
            for row in cached:
                i = int(row["checkpoint"]) - 1
                np.testing.assert_array_equal([float(row["incoming_time"]), float(row["endpoint_time"])],
                                              times[i:i + 2])
                prefix = [size, layers, sites]
                fields = [shots, row["replicate"], i + 1, times[i], times[i + 1]]
                writer.writerow(prefix + ["parameter shift"] + fields + [
                    row["parameter_shift_error"], row["fit_infidelity"], row["updates"],
                    setup[shots][3]])
                writer.writerow(prefix + ["tomography"] + fields + [
                    row["tomography_error"], row["tomography_infidelity"], "", ""])
            stream.flush()
            continue

        cached_tomography = {
            (int(row["replicate"]), int(row["checkpoint"])): row
            for row in tomography_cache.get((size, shots), ())
        }
        if cached_tomography:
            assert set(cached_tomography) == {
                (repeat, checkpoint)
                for repeat in range(TOMOGRAPHY_REPEATS)
                for checkpoint in range(1, len(times))
            }
        _, _, _, min_probe_shots, fit_checkpoint, tomography_checkpoint = setup[shots]
        for repeat in range(TOMOGRAPHY_REPEATS):
            count_rng, layer_rng = (
                np.random.default_rng(child)
                for child in np.random.SeedSequence([FIT_SEED, size, repeat, shots]).spawn(2)
            )
            tomo_rng = np.random.default_rng(np.random.SeedSequence([SEED, size, repeat, shots]))
            angles = initial_angles.copy()
            prior = initial_prior.copy()
            for i, target in enumerate(targets[:-1]):
                estimate, angles, updates = fit_checkpoint(
                    target, shots, angles, count_rng, layer_rng
                )
                fit_error = score(i, estimate)
                if cached_tomography:
                    row = cached_tomography[repeat, i + 1]
                    np.testing.assert_array_equal(
                        [float(row["incoming_time"]), float(row["endpoint_time"])], times[i:i + 2]
                    )
                    tomo_error = float(row["relative_ode_error"])
                    tomo_loss = float(row["infidelity"])
                else:
                    reconstructed, prior = tomography_checkpoint(target, shots, prior, tomo_rng)
                    tomo_error = score(i, reconstructed)
                    tomo_loss = infidelity(target, reconstructed)
                prefix = [size, layers, sites]
                fields = [shots, repeat, i + 1, times[i], times[i + 1]]
                writer.writerow(prefix + ["parameter shift"] + fields + [
                    fit_error, infidelity(target, estimate), updates, min_probe_shots])
                writer.writerow(prefix + ["tomography"] + fields + [
                    tomo_error, tomo_loss, "", ""])
        stream.flush()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sizes", type=int, nargs="+", choices=SIZES, default=SIZES)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--fresh-8192", action="store_true")
    parser.add_argument("--layers", type=int, default=CNOT_LAYERS)
    parser.add_argument("--reuse-tomography", type=Path, help="Reuse matched earlier tomography rows.")
    args = parser.parse_args()
    if args.layers < 1:
        parser.error("--layers must be positive")
    previous = load_previous_8192() if args.layers == CNOT_LAYERS and not args.fresh_8192 else []
    tomography_cache = {}
    if args.reuse_tomography:
        with args.reuse_tomography.open() as stream:
            for row in csv.DictReader(stream):
                if row["method"] == "tomography":
                    key = int(row["components"]), int(row["accepted_shots"])
                    tomography_cache.setdefault(key, []).append(row)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open("w", newline="") as stream:
        writer = csv.writer(stream)
        writer.writerow(["components", "cnot_layers", "qubits", "method", "accepted_shots",
                         "replicate", "checkpoint", "incoming_time", "endpoint_time",
                         "relative_ode_error", "infidelity", "iterations", "min_probe_shots"])
        for size in args.sizes:
            sweep_size(size, args.layers, writer, stream, previous, tomography_cache)


if __name__ == "__main__":
    main()
