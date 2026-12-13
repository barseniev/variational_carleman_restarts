import Carleman.Statistics
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open scoped BigOperators
open Filter Asymptotics

namespace Carleman

/-- Resource accounting for a fixed attempted-run cap at each segment.
All cost and sample bounds are inputs, so the lemma applies to adaptive
fits as long as their caps hold uniformly over histories. -/
theorem oracle_budget (M : ℕ) (queries runs q samples : ℕ → ℝ)
    (hq : ∀ j < M, 0 ≤ q j)
    (measured : ∀ j < M, queries j ≤ runs j * q j)
    (shotCap : ∀ j < M, runs j ≤ samples j) :
    (∑ j ∈ Finset.range M, queries j) ≤ ∑ j ∈ Finset.range M, samples j * q j := by
  apply Finset.sum_le_sum
  intro j hj
  have hjM := Finset.mem_range.mp hj
  exact (measured j hjM).trans (mul_le_mul_of_nonneg_right (shotCap j hjM) (hq j hjM))

/-- Uniform per-segment inputs give the explicit finite total bound. -/
theorem uniform_oracle_budget (M : ℕ) (queries runs q : ℕ → ℝ) (Q R : ℝ)
    (hq : ∀ j < M, 0 ≤ q j)
    (hR : 0 ≤ R)
    (measured : ∀ j < M, queries j ≤ runs j * q j)
    (shotCap : ∀ j < M, runs j ≤ R)
    (queryCap : ∀ j < M, q j ≤ Q) :
    (∑ j ∈ Finset.range M, queries j) ≤ (M : ℝ) * (R * Q) := by
  calc
    _ ≤ ∑ j ∈ Finset.range M, R * q j :=
      oracle_budget M queries runs q (fun _ => R) hq measured shotCap
    _ ≤ ∑ _j ∈ Finset.range M, R * Q := by
      exact Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left
        (queryCap j (Finset.mem_range.mp hj)) hR)
    _ = _ := by simp [nsmul_eq_mul]

/-- Fixed run caps give linear resources in M. This theorem does not assign
a failure probability to those caps. -/
theorem linear_queries (total : ℕ → ℝ) (C : ℝ)
    (nonneg : ∀ M, 0 ≤ total M) (bound : ∀ M, total M ≤ C * (M : ℝ)) :
    total =O[atTop] (fun M => (M : ℝ)) := by
  apply isBigO_iff.mpr
  refine ⟨C, Eventually.of_forall (fun M => ?_)⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (nonneg M),
    abs_of_nonneg (Nat.cast_nonneg M)]
  exact bound M

/-- With a uniform query cap and a shot cap proportional to log(A*(M+1)),
the fixed-whole-run-confidence query bound is O(M*(1+log(M+1))). The budget
model assumes a per-segment cost bound after all shot caps are imposed. -/
theorem confidence_queries (total : ℕ → ℝ) (C A : ℝ)
    (hC : 0 ≤ C) (hA : 1 ≤ A)
    (nonneg : ∀ M, 0 ≤ total M)
    (bound : ∀ M, total M ≤ C * ((M : ℝ) * Real.log (A * ((M : ℝ) + 1)))) :
    total =O[atTop] (fun M => (M : ℝ) * (1 + Real.log ((M : ℝ) + 1))) := by
  apply isBigO_iff.mpr
  refine ⟨C * (1 + Real.log A), Eventually.of_forall (fun M => ?_)⟩
  have hM : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
  have ha : 0 ≤ Real.log A := Real.log_nonneg hA
  have hm : 0 ≤ Real.log ((M : ℝ) + 1) := Real.log_nonneg (by linarith)
  have goalNonneg : 0 ≤ (M : ℝ) * (1 + Real.log ((M : ℝ) + 1)) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (nonneg M), abs_of_nonneg goalNonneg]
  have sumBound : Real.log A + Real.log ((M : ℝ) + 1) ≤
      (1 + Real.log A) * (1 + Real.log ((M : ℝ) + 1)) := by
    nlinarith [mul_nonneg ha hm]
  calc
    _ ≤ C * ((M : ℝ) * Real.log (A * ((M : ℝ) + 1))) := bound M
    _ = C * ((M : ℝ) * (Real.log A + Real.log ((M : ℝ) + 1))) := by
      rw [Real.log_mul (by linarith) (by linarith)]
    _ ≤ C * ((M : ℝ) * ((1 + Real.log A) * (1 + Real.log ((M : ℝ) + 1)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sumBound hM) hC
    _ = _ := by ring

/-- The asserted fixed-confidence complexity implication, from explicit
per-run and attempted-shot caps through the finite sum to Big-O. -/
theorem capped_restart_queries (queries runs q : ℕ → ℕ → ℝ) (Q R A : ℝ)
    (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hA : 1 ≤ A)
    (nonneg : ∀ M j, 0 ≤ queries M j)
    (qNonneg : ∀ M j, 0 ≤ q M j)
    (perRun : ∀ M j, q M j ≤ Q)
    (product : ∀ M j, queries M j ≤ runs M j * q M j)
    (shots : ∀ M j, runs M j ≤ R * Real.log (A * ((M : ℝ) + 1))) :
    (fun M => ∑ j ∈ Finset.range M, queries M j)
      =O[atTop] (fun M => (M : ℝ) * (1 + Real.log ((M : ℝ) + 1))) := by
  apply confidence_queries _ (Q * R) A (mul_nonneg hQ hR) hA
  · intro M
    exact Finset.sum_nonneg (fun j _ => nonneg M j)
  · intro M
    have hlog : 0 ≤ Real.log (A * ((M : ℝ) + 1)) := by
      apply Real.log_nonneg
      calc
        1 ≤ A := hA
        _ = A * 1 := (mul_one A).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) M]) (by linarith)
    calc
      _ ≤ (M : ℝ) * ((R * Real.log (A * ((M : ℝ) + 1))) * Q) :=
        uniform_oracle_budget M (queries M) (runs M) (q M) Q _
          (fun j _ => qNonneg M j) (mul_nonneg hR hlog)
          (fun j _ => product M j) (fun j _ => shots M j) (fun j _ => perRun M j)
      _ = _ := by ring

/-- The finite-precision exponent used in the proposition for generic additive
fidelity estimation. Estimating F to a margin proportional to eps² introduces
eps⁻⁴ into an inverse-square sampling bound. -/
theorem fidelity_precision_factor (ε κ : ℝ) (he : 0 < ε) (hk : 0 < κ) :
    1 / (κ * ε ^ 2) ^ 2 = (1 / κ ^ 2) * (1 / ε ^ 4) := by
  field_simp [he.ne', hk.ne']

end Carleman
