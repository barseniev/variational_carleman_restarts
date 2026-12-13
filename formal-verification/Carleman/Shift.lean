import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

open scoped BigOperators

namespace Carleman

/-- S4. The adjacent block couplings are controlled by the weighted
diagonal form. Keeping the last boundary term simplifies induction. -/
private theorem adjacent (x : ℕ → ℝ) (n : ℕ) :
    2 * (∑ i ∈ Finset.range n, ((i : ℝ) + 1) * (x i * x (i + 1))) ≤
      2 * (∑ i ∈ Finset.range (n + 1), ((i : ℝ) + 1) * (x i)^2) -
        ((n : ℝ) + 2) * (x n)^2 := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [Nat.cast_succ]
      have hp := mul_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity)
        (sq_nonneg (x n - x (n + 1)))
      nlinarith [sq_nonneg (x n)]

/-- S4. Upper bound on the scalar quadratic form obtained by replacing
every block by its norm. The shift is N times max(0, μ + β). -/
theorem shift_quadratic_form (x : ℕ → ℝ) (n : ℕ) (μ β : ℝ) (hβ : 0 ≤ β) :
    μ * (∑ i ∈ Finset.range (n + 1), ((i : ℝ) + 1) * (x i)^2) +
      β * (∑ i ∈ Finset.range n, ((i : ℝ) + 1) * (x i * x (i + 1))) ≤
        (((n : ℝ) + 1) * max 0 (μ + β)) * (∑ i ∈ Finset.range (n + 1), (x i)^2) := by
  let S := ∑ i ∈ Finset.range (n + 1), ((i : ℝ) + 1) * (x i)^2
  have hn : 0 ≤ ((n : ℝ) + 2) * (x n)^2 := by positivity
  have adj : (∑ i ∈ Finset.range n, ((i : ℝ) + 1) * (x i * x (i + 1))) ≤ S := by
    have hh := adjacent x n
    change _ ≤ 2 * S - _ at hh
    linarith
  have hβadj := mul_le_mul_of_nonneg_left adj hβ
  calc
    _ ≤ (μ + β) * S := by change μ * S + _ ≤ _; linarith
    _ = ∑ i ∈ Finset.range (n + 1), ((μ + β) * ((i : ℝ) + 1)) * (x i)^2 := by
      unfold S
      simp only [Finset.mul_sum, mul_assoc]
    _ ≤ ∑ i ∈ Finset.range (n + 1), (((n : ℝ) + 1) * max 0 (μ + β)) * (x i)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : (i : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hscale : (μ + β) * ((i : ℝ) + 1) ≤ (((n : ℝ) + 1) * max 0 (μ + β)) := by
        calc
          _ ≤ max 0 (μ + β) * ((i : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
          _ ≤ max 0 (μ + β) * ((n : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (add_le_add_right hi' 1) (le_max_left _ _)
          _ = _ := mul_comm _ _
      exact mul_le_mul_of_nonneg_right hscale (sq_nonneg _)
    _ = _ := (Finset.mul_sum ..).symm

end Carleman
