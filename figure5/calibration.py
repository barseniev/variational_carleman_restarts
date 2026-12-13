"""Calibrate the prepared state and set the per-setting shot floor."""
import numpy as np
from scipy.optimize import minimize

from figure5 import ansatz
from figure5.measurements import make_protocol
from figure5.model import SEED

CNOT_LAYERS = 4
FIT_SEED = 22491


def load_fitting_protocol(data, size, shots, layers=CNOT_LAYERS):
    sites = size.bit_length() - 1
    permutations = ansatz.cnot_permutations(sites)
    forward, loss = ansatz.hea_forward, ansatz.hea_loss
    initial_direction = data[0] / np.linalg.norm(data[0])
    seed = np.zeros((layers + 1) * sites)
    seed[-sites:] = ansatz.product_angles(initial_direction, sites)
    seed += np.random.default_rng(SEED).normal(scale=0.05, size=seed.size)
    calibration = minimize(
        loss, seed, args=(permutations, initial_direction, sites), jac=True,
        method="L-BFGS-B", options={"maxiter": 100, "ftol": 0.0, "gtol": 0.0}
    )

    def prepared_state(angles):
        return forward(angles.reshape(-1, sites), permutations)

    training_shots = shots - max(2, shots // 10)
    min_probe_shots = min(128, training_shots // (2 * sites))
    if min_probe_shots < 1:
        raise ValueError("The shot budget cannot fund one complete layer update.")
    fit_checkpoint, tomography_checkpoint = make_protocol(prepared_state, sites, min_probe_shots, size)
    return (prepared_state, calibration.x, initial_direction**2, min_probe_shots,
            fit_checkpoint, tomography_checkpoint)
