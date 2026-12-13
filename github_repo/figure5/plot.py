"""Validate balanced checkpoint panels and render the published size sweep."""
import csv
from collections import defaultdict

import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
import numpy as np

BUDGETS = (1000, 10000, 100000)
COLORS = {1000: "#B6402D", 10000: "#176D8A", 100000: "#278150"}


def plot_sweep(source, destination):
    rows = []
    for path in (source,):
        with path.open() as stream:
            rows.extend(csv.DictReader(stream))

    layer_values = {int(row["cnot_layers"]) for row in rows}
    assert len(layer_values) == 1
    layers = layer_values.pop()
    assert layers == 4
    groups = defaultdict(list)
    checkpoint_sets = defaultdict(set)
    completed = set()
    for row in rows:
        size = int(row["components"])
        method = row["method"]
        shots = int(row["accepted_shots"]) if row["accepted_shots"] else None
        index = int(row["replicate"]), int(row["checkpoint"])
        key = size, method, shots
        assert (key, index) not in completed
        completed.add((key, index))
        groups[key].append(float(row["relative_ode_error"]))
        checkpoint_sets[key].add(index)

    sizes = sorted({size for size, _, _ in groups})
    for size in sizes:
        indices = {checkpoint for _, checkpoint in checkpoint_sets[size, "exact overlap", None]}
        assert indices and len(groups[size, "exact overlap", None]) == len(indices)
        for shots in BUDGETS:
            expected = {(rep, cp) for rep in range(8) for cp in indices}
            for method in ("parameter shift", "tomography"):
                assert checkpoint_sets[size, method, shots] == expected

    def medians(method, shots=None):
        return [100 * np.median(groups[size, method, shots]) for size in sizes]

    plt.rcParams.update({"pdf.fonttype": 42, "font.size": 10.5, "axes.labelsize": 11,
                         "axes.titlesize": 13, "legend.fontsize": 9})
    fig = plt.figure(figsize=(9, 5), layout="constrained")
    grid = fig.add_gridspec(2, 1, height_ratios=(.62, 3.0))
    legend_axis = fig.add_subplot(grid[0])
    legend_axis.set_axis_off()
    axis = fig.add_subplot(grid[1])
    method_styles = {
        "parameter shift": ("-", "o", "Parameter-shift fit"),
        "tomography": ("--", "s", "Positivity-aware tomography"),
    }
    for shots in BUDGETS:
        for method, (linestyle, marker, _) in method_styles.items():
            color = COLORS[shots]
            axis.plot(sizes, medians(method, shots), color=color, linestyle=linestyle,
                      marker=marker, linewidth=1.65, markersize=4.5,
                      markerfacecolor=color if method == "parameter shift" else "white")
    exact_errors = medians("exact overlap")
    axis.plot(sizes, exact_errors, color="#24262b", linestyle="-.",
              marker="D", linewidth=1.7, markersize=4)
    exact_key = Line2D([], [], color="#24262b", linestyle="-.", marker="D",
                       label="Exact-overlap fit (no shot noise)")
    selected = []
    for shots in BUDGETS:
        for method, (linestyle, marker, _) in method_styles.items():
            short_name = "Parameter shift" if method == "parameter shift" else "Tomography"
            color = COLORS[shots]
            selected.append(Line2D([], [], color=color, linestyle=linestyle, marker=marker,
                                   markerfacecolor=color if method == "parameter shift" else "white",
                                   label=f"{short_name}, {shots:,} shots"))
        if shots == BUDGETS[0]:
            selected.append(exact_key)
    legend_axis.legend(handles=selected, loc="center",
                       ncol=3, frameon=False, handlelength=2.2, columnspacing=1.6)
    axis.set(xscale="log", yscale="log",
             xlabel="System size (physical components)",
             ylabel="Median downstream relative ODE error (%)")
    low, high = axis.get_ylim()
    possible_ticks = (.001, .002, .005, .01, .02, .05, .1, .2, .5, 1, 2, 5, 10, 20, 30, 50)
    ticks = [tick for tick in possible_ticks if low <= tick <= high]
    axis.set_yticks(ticks, [f"{tick:g}" for tick in ticks])
    axis.set_xticks(sizes, [f"{size:,}" for size in sizes])
    axis.minorticks_off()
    axis.spines[["top", "right"]].set_visible(False)
    axis.grid(axis="y", alpha=.22)
    fig.suptitle(f"{layers} CNOT layers across cascade sizes", fontsize=14)
    destination.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(destination)
    plt.close(fig)
    return {size: {(method, shots): float(np.median(groups[size, method, shots]))
                   for method in method_styles for shots in BUDGETS} for size in sizes}
