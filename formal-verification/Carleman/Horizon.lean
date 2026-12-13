import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

open MeasureTheory

namespace Carleman

/-- Scalar factor controlling the geometric tail on one segment. -/
noncomputable def truncationRatio (q μ h : ℝ) : ℝ :=
  q * ∫ s in (0 : ℝ)..h, Real.exp (μ * s)

theorem truncationRatio_nonzero (q μ h : ℝ) (hμ : μ ≠ 0) :
    truncationRatio q μ h = q * (Real.exp (μ * h) - 1) / μ := by
  let F : ℝ → ℝ := fun s => Real.exp (μ * s) / μ
  have hd (s : ℝ) : HasDerivAt F (Real.exp (μ * s)) s := by
    have hg : HasDerivAt (fun x : ℝ => μ * x) μ s := by
      simpa using (hasDerivAt_id s).const_mul μ
    convert hg.exp.div_const μ using 1
    field_simp
  have hi : Continuous (fun s : ℝ => Real.exp (μ * s)) :=
    (continuous_const.mul continuous_id).rexp
  unfold truncationRatio
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hi.intervalIntegrable _ _)]
  simp [F, sub_div, mul_div_assoc]

/-- In the nonzero finite-horizon case, the logarithmic expression
is exactly the threshold for the scalar ratio to be less than one. -/
theorem finite_horizon_iff (q μ h : ℝ) (hq : 0 < q) (hμ : μ ≠ 0) (hfinite : -q < μ) :
    truncationRatio q μ h < 1 ↔ h < Real.log (1 + μ / q) / μ := by
  have hpos : 0 < 1 + μ / q := by
    have h := (div_lt_div_iff_of_pos_right hq).2 hfinite
    rw [neg_div, div_self hq.ne'] at h
    linarith
  rw [truncationRatio_nonzero q μ h hμ]
  rcases lt_or_gt_of_ne hμ with hn | hp
  · rw [div_lt_iff_of_neg hn, one_mul, lt_div_iff_of_neg hn]
    calc
      _ ↔ μ / q < Real.exp (μ * h) - 1 := by rw [div_lt_iff₀ hq, mul_comm]
      _ ↔ 1 + μ / q < Real.exp (μ * h) := by constructor <;> intro H <;> linarith
      _ ↔ Real.exp (Real.log (1 + μ / q)) < Real.exp (μ * h) := by
        rw [Real.exp_log hpos]
      _ ↔ _ := by rw [Real.exp_lt_exp, mul_comm h μ]
  · rw [div_lt_iff₀ hp, one_mul, lt_div_iff₀ hp]
    calc
      _ ↔ Real.exp (μ * h) - 1 < μ / q := by rw [lt_div_iff₀ hq, mul_comm]
      _ ↔ Real.exp (μ * h) < 1 + μ / q := by constructor <;> intro H <;> linarith
      _ ↔ Real.exp (μ * h) < Real.exp (Real.log (1 + μ / q)) := by
        rw [Real.exp_log hpos]
      _ ↔ _ := by rw [Real.exp_lt_exp, mul_comm h μ]

theorem zero_log_norm_horizon_iff (q h : ℝ) (hq : 0 < q) :
    truncationRatio q 0 h < 1 ↔ h < 1 / q := by
  have hz : truncationRatio q 0 h = q * h := by simp [truncationRatio]
  rw [hz, lt_div_iff₀ hq, mul_comm h q]

theorem zero_strength_no_finite_horizon (μ h : ℝ) :
    truncationRatio 0 μ h < 1 := by
  simp [truncationRatio]

theorem dissipative_no_finite_horizon (q μ h : ℝ) (hq : 0 < q) (hd : μ ≤ -q) :
    truncationRatio q μ h < 1 := by
  have hn : μ < 0 := by linarith
  rw [truncationRatio_nonzero q μ h hn.ne, div_lt_iff_of_neg hn, one_mul]
  have hp := mul_pos hq (Real.exp_pos (μ * h))
  nlinarith

end Carleman
