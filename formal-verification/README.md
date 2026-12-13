# Lean verification of the Carleman restart bounds

The project pins Lean and mathlib to version 4.24.0. With Lean installed, run the following from this directory.

    lake exe cache get
    lake build
    lake env lean CheckAxioms.lean

## Checked statements

| Manuscript statement | Lean declaration |
| --- | --- |
| Theorem 1, deterministic endpoint bound for a quadratic ODE | Carleman.quadratic_restart_endpoint |
| Local error budget with fidelity, norm and angular phase allowances | Carleman.restart_local_angular |
| Total failure bound from conditional segment failure allowances | Carleman.successive_success |
| Common local allowance and contractive propagation | Carleman.uniform_budget and Carleman.contractive_budget |
| Results, Euclidean Carleman horizon | `Carleman.truncationRatio_nonzero`, `Carleman.finite_horizon_iff`, and the zero and dissipative cases in `Carleman/Horizon.lean` |
| Supplement S1, scalar Duhamel integration and geometric truncation tail | Carleman.duhamel_integral and Carleman.geometric_truncation_tail |
| Supplement S2, uniform quadratic discrepancy on an incoming ball | Carleman.quadratic_ball_bound |
| Supplement S4, norm restoration and expected attempts under heralding | Carleman.restored_norm_interval and Carleman.geometric_waiting_cost |
| Theorem 2, arbitrary-order componentwise endpoint bound from the exact finite Taylor expansion | Carleman.polynomial_component_endpoint |
| Supplement S8, expansion of a finite tensor-polynomial difference | `Carleman.tensorMonomial_sub` and `Carleman.tensorPolynomial_increment` |
| Supplement S7, integer allocation of accepted shots | `Carleman.training_shots_exact` and `Carleman.accepted_shots_exact` |
| Supplement S5, quadratic recurrence used in Figure 2 | Carleman.component_endpoint |
| Supplement S6, scalar quadratic-form bound underlying the shift | Carleman.shift_quadratic_form |
| Supplement S6, accounting under assumed per-execution and shot caps | Carleman.capped_restart_queries |

The deterministic theorem states the logarithmic-norm hypothesis as a quadratic-form bound throughout the tube. For a quadratic vector field, the difference of the two vector fields is the midpoint Jacobian applied to the state difference. Lean derives the squared-distance differential inequality, applies the integrating factor, rules out a first exit, and unrolls the endpoint recurrence. The amplification uses a continuous primitive differentiable inside each segment. This includes the piecewise constant logarithmic-norm bounds used for the numerical figures. Complex dynamics can be represented on their underlying real inner-product space.

Lean checks that a unit phase can align a nonzero overlap. The local theorem takes the aligned overlap and the fit tolerance as hypotheses. It checks the conversion from angular error to vector error and its combination with the same-input circuit and truncation allowances. The probability proof takes the conditional first-failure mass inequality as an input. It does not show that an optimizer succeeds within a given measurement budget.

Still outside this formalization are the full identification of the Duhamel series with the truncated Carleman hierarchy, certified numerical circuit and figure values, finite-shot concentration and optimizer performance, and the physical oracle cost model. The checked proofs use no project-specific axioms. `CheckAxioms.lean` audits the exported theorems. A fresh rebuild with Lean 4.24.0 and the dependency revisions in `lake-manifest.json` checked 42 declarations. The axiom report contains only `propext`, `Classical.choice`, and `Quot.sound`. In this rebuild, the compiler was invoked directly with the pinned dependency caches and a fresh output directory for the project modules.

## Complexity

Carleman/Complexity.lean checks the finite sum of per-segment oracle costs, the linear Big-O bound under uniform shot and query caps, and the O(M log(M+2)) bound under logarithmic shot caps. The composite theorem is Carleman.capped_restart_queries. It also checks the inverse-fourth-power arithmetic for an additive fidelity precision proportional to the square of the state-error tolerance. The external simulation and concentration bounds and the optimizer's guarantees are inputs to this cost model.

## Componentwise endpoint bound

Carleman/Component.lean verifies Theorem 2's recurrence for any finite
truncation degree and complex physical state. The proof takes the
exact finite Taylor expansion in tensor coordinates as input. Lean
checks the triangle inequality for the expanded map, monotonicity of
tensor products of coordinate magnitudes, induction over checkpoints,
and the Euclidean bound. The coordinate expansion of each tensor
monomial is checked separately by Carleman.tensorMonomial_add.
The full polynomial difference is checked as a sum over nonempty subsets of tensor positions. The endpoint theorem takes the equivalent expansion grouped by degree as input. Identifying those grouped coefficients with the circuit map's Fréchet derivatives and validating the numerical map margins are outside this check.
The order-two induction used in Figure 2 is also available as
Carleman.component_endpoint.
