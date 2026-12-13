import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

open scoped BigOperators

namespace Carleman

/-- The budget in the endpoint theorem. The factor L (j+1) k propagates the
defect introduced at the end of segment j to checkpoint k. -/
def budget (L : ℕ → ℕ → ℝ) (b : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, L (j + 1) k * b j

/-- Unroll the local-to-global comparison, with the ODE comparison supplied
as a one-step hypothesis. The recurrence need only hold before checkpoint M. -/
theorem endpoint_bound (M : ℕ) (E b : ℕ → ℝ) (L : ℕ → ℕ → ℝ)
    (initial : E 0 = 0)
    (nonneg : ∀ j, 0 ≤ L j (j + 1))
    (identity : ∀ j, L j j = 1)
    (compose : ∀ i j k, i ≤ j → j ≤ k → L i k = L j k * L i j)
    (step : ∀ j < M, E j ≤ budget L b j → E (j + 1) ≤ L j (j + 1) * E j + b j) :
    ∀ k ≤ M, E k ≤ budget L b k := by
  intro k
  induction k with
  | zero =>
      intro _
      simp [initial, budget]
  | succ k ih =>
      intro hk
      have hkM : k < M := Nat.lt_of_succ_le hk
      have hsum : (∑ j ∈ Finset.range k, L (j + 1) (k + 1) * b j) =
          L k (k + 1) * budget L b k := by
        rw [budget, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [compose (j + 1) k (k + 1)
          (Nat.succ_le_of_lt (Finset.mem_range.mp hj)) (Nat.le_succ k), mul_assoc]
      have hbudget : budget L b (k + 1) = L k (k + 1) * budget L b k + b k := by
        unfold budget at *
        rw [Finset.sum_range_succ, hsum, identity, one_mul]
      calc
        E (k + 1) ≤ L k (k + 1) * E k + b k := step k hkM (ih (Nat.le_of_lt hkM))
        _ ≤ L k (k + 1) * budget L b k + b k :=
          add_le_add_right (mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt hkM)) (nonneg k)) _
        _ = budget L b (k + 1) := hbudget.symm

/-- A common upper bound on the local allowances yields a uniform checkpoint
bound if the sum of amplification weights is bounded. -/
theorem uniform_budget (L : ℕ → ℕ → ℝ) (b : ℕ → ℝ) (k : ℕ) (a S : ℝ)
    (ha : 0 ≤ a)
    (weights : ∀ j < k, 0 ≤ L (j + 1) k)
    (allowance : ∀ j < k, b j ≤ a)
    (sumWeights : (∑ j ∈ Finset.range k, L (j + 1) k) ≤ S) :
    budget L b k ≤ a * S := by
  unfold budget
  calc
    (∑ j ∈ Finset.range k, L (j + 1) k * b j)
        ≤ ∑ j ∈ Finset.range k, L (j + 1) k * a := by
          apply Finset.sum_le_sum
          intro j hj
          exact mul_le_mul_of_nonneg_left (allowance j (Finset.mem_range.mp hj))
            (weights j (Finset.mem_range.mp hj))
    _ = (∑ j ∈ Finset.range k, L (j + 1) k) * a := (Finset.sum_mul ..).symm
    _ ≤ S * a := mul_le_mul_of_nonneg_right sumWeights ha
    _ = a * S := mul_comm _ _

/-- Abstract the segment success events by the mass of successful histories.
The hypothesis is the first-failure mass bound, as obtained by multiplying
the conditional failure bound by the mass of previously successful histories. -/
theorem successive_success (p zeta : ℕ → ℝ) (M : ℕ)
    (start : p 0 = 1)
    (atMostOne : ∀ j < M, p j ≤ 1)
    (nonneg : ∀ j < M, 0 ≤ zeta j)
    (conditional : ∀ j < M, p j - p (j + 1) ≤ zeta j * p j) :
    1 - (∑ j ∈ Finset.range M, zeta j) ≤ p M := by
  have aux : ∀ k ≤ M, 1 - (∑ j ∈ Finset.range k, zeta j) ≤ p k := by
    intro k
    induction k with
    | zero =>
        intro _
        simp [start]
    | succ k ih =>
        intro hk
        have hkt : k < M := Nat.lt_of_succ_le hk
        have hm : zeta k * p k ≤ zeta k * 1 :=
          mul_le_mul_of_nonneg_left (atMostOne k hkt) (nonneg k hkt)
        rw [mul_one] at hm
        have hp := conditional k hkt
        have hl := ih (Nat.le_of_lt hkt)
        rw [Finset.sum_range_succ]
        linarith
  exact aux M le_rfl

end Carleman
