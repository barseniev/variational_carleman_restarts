import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

namespace Carleman

/-- S3. Transfer a success-probability interval to an interval for the
restored norm by monotonicity of the square root. -/
theorem restored_norm_interval (scale pLow p pHigh : ℝ)
    (scale_nonneg : 0 ≤ scale) (lower : pLow ≤ p) (upper : p ≤ pHigh) :
    scale * Real.sqrt pLow ≤ scale * Real.sqrt p ∧
    scale * Real.sqrt p ≤ scale * Real.sqrt pHigh := by
  exact ⟨mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt lower) scale_nonneg,
         mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt upper) scale_nonneg⟩

/-- A fixed nonnegative budget b and a contraction factor 0 ≤ a < 1 give
a uniform total error bound independently of the checkpoint count. -/
theorem contractive_budget (E : ℕ → ℝ) (a b : ℝ)
    (ha : 0 ≤ a) (ltOne : a < 1) (hb : 0 ≤ b)
    (initial : E 0 = 0)
    (step : ∀ j, E (j + 1) ≤ a * E j + b) :
    ∀ k, E k ≤ b / (1 - a) := by
  have hp : 0 < 1 - a := sub_pos.mpr ltOne
  have fixedPoint : a * (b / (1 - a)) + b = b / (1 - a) := by
    field_simp [hp.ne']
    ring
  intro k
  induction k with
  | zero =>
      rw [initial]
      exact div_nonneg hb hp.le
  | succ k ih =>
      calc
        _ ≤ a * E k + b := step k
        _ ≤ a * (b / (1 - a)) + b := add_le_add_right (mul_le_mul_of_nonneg_left ih ha) _
        _ = _ := fixedPoint

/-- S3. Sum the survival probabilities of the waiting time to the first
success under the independent Bernoulli model. -/
theorem geometric_waiting_cost (p : ℝ) (positive : 0 < p) (probability : p ≤ 1) :
    (∑' k : ℕ, (1 - p) ^ k) = 1 / p := by
  have hn : ‖1 - p‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr probability)]
    linarith
  rw [tsum_geometric_of_norm_lt_one hn, sub_sub_cancel, one_div]

end Carleman
