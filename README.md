# Variational restarts for quantum Carleman simulation

Reproduction code for the five main figures in the accompanying manuscript. Run each notebook from this repository root in its own Python kernel.

| Figure | Notebook | What it runs |
| --- | --- | --- |
| 1 | [fig1_circuit.ipynb](fig1_circuit.ipynb) | Renders the two Quantikz schematic panels. |
| 2 | [fig2_checkpoint_bounds.ipynb](fig2_checkpoint_bounds.ipynb) | Runs the noiseless gate-level readout loop and evaluates both checkpoint-error envelopes. Also regenerates the projected-map comparison in Supplementary Figure S1 and the tube diagnostics in Supplementary Figure S2. |
| 3 | [fig3_variational_fitting.ipynb](fig3_variational_fitting.ipynb) | Repeats the depth and warm-start comparisons with exact overlaps. Reproduces the submitted figure and the reported fitting results. |
| 4 | [fig4_closed_loop_horizon.ipynb](fig4_closed_loop_horizon.ipynb) | Runs both cascade restart policies, evaluates the bounds, and marks the initial horizon on the closed-loop error plot. |
| 5 | [fig5_shot_sweep.ipynb](fig5_shot_sweep.ipynb) | Validates and plots the archived rows. The optional full simulation independently regenerates the data. |

Use Python 3.12 and install the pinned packages.

```sh
python -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
jupyter notebook
```

Open a notebook and select **Restart Kernel and Run All Cells**. Outputs are written under `output/`. Figure 1 also requires `pdflatex`, Standalone, AMS LaTeX, Upgreek and Quantikz from TeX Live. Figures 2–4 regenerate their numerical inputs. Figure 5 ships the plotted rows and cached 8,192-component measurements as CSVs in `data/`.

To rerun every Figure 5 measurement, including previously cached rows, start Jupyter with the following environment variable.

```sh
CARLEMAN_FIG5_RECOMPUTE=1 jupyter notebook
```

The notebook invokes the `figure5` package. `dynamics` and `ansatz` define the model and preparation circuit. `model` builds targets and scores endpoints, `calibration` initializes fits, `measurements` simulates accepted-shot readout, `sweep` runs the experiment, and `plot` verifies row coverage and produces the figure. The full run is substantially slower than plotting the archived data.

The separate [Lean project](formal-verification/README.md) checks selected mathematical statements. It is independent of the notebooks and does not certify their floating-point outputs.
