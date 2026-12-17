CARLEMAN RESTART CIRCUITS

Source
https://github.com/barseniev/variational_carleman_restarts
Commit f56e67f0480be202fa7f4849ff2fbcdcb3fe9b66
Notebook fig2_checkpoint_bounds.ipynb, refined_exact_readout loop.
The source snapshot is included as repository_source.zip.

Both OpenQASM 2.0 files use the first incoming restart record (t = 0),
Carleman order N = 2 and a segment of length 0.0625. The 128-node
LCHS operator is synthesized to qelib1.inc gates. The PDFs group the
LCHS node operations to keep the circuit diagrams readable. Terminal
measurements provide the sampling equivalents of the notebook's
statevector readouts. Later checkpoints use different preparation
and fitted-state angles.

01_norm_fidelity.qasm
The 12-qubit circuit prepares the input, applies LCHS evolution and
applies the inverse fitted-state preparation to data[0]. The output
register is wired data[0:1], label[0:1], node[0:6], select[0] in ascending
classical bit order. Accept shots with label[1:0] = 01, node = 0 and
select = 0. The acceptance probability p gives the endpoint norm
s * sqrt(Z * p), where s is the notebook's refined_scale and Z = r^2+r^4
for incoming norm r. The fraction with data = 00 among accepted shots
gives the conditional fidelity.

02_phase_readout.qasm
The 13-qubit interferometer measures the interference bit. The file
defaults to the real quadrature. To run the imaginary quadrature,
replace the marked u1(0) gate near the end with u1(-pi/2), keeping all
other gates fixed. In each run, estimate P(0) - P(1) from the measured
bit without postselection. Combine the two estimates as Re + i Im.
The argument of this complex overlap supplies the phase used for restart.

03_phase_readout_imaginary.qasm has the alternate phase set already.

Verification
The imported QASM statevectors agreed with the notebook circuits up to
global phase, with Euclidean discrepancies below 2.8e-6 after synthesis.
The norm-readout probability and complex phase overlap agreed within
4e-12. The complete 192-segment simulation uses classical feedback to
recompute the next Record and candidate angles. Run the included
fig2_checkpoint_bounds.ipynb to reproduce that loop and Figure 2.
