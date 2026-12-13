import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

namespace Carleman

private theorem norm_triangle {H : Type*} [SeminormedAddCommGroup H] (x y z : H) :
    ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
  calc
    ‖x - z‖ = ‖(x - y) + (y - z)‖ := by rw [sub_add_sub_cancel]
    _ ≤ _ := norm_add_le _ _

/-- There is a unit phase aligning the overlap whenever it is nonzero.
For a normalized fit, the squared overlap is its fidelity. -/
theorem align_overlap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) (hne : inner ℂ x y ≠ 0) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ (inner ℂ x (c • y)).re = Real.sqrt (‖inner ℂ x y‖ ^ 2) := by
  let z := inner ℂ x y
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  let c : ℂ := star z / (‖z‖ : ℂ)
  have hc : ‖c‖ = 1 := by
    simp [c, hn]
  have hmul : c * z = (‖z‖ : ℂ) := by
    have hz : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hn
    unfold c
    rw [div_mul_eq_mul_div, mul_comm (star z) z]
    rw [show z * star z = (‖z‖ : ℂ) ^ 2 from Complex.mul_conj' z]
    field_simp [hz]
  refine ⟨c, hc, ?_⟩
  rw [inner_smul_right]
  change (c * z).re = _
  rw [hmul, Complex.ofReal_re, Real.sqrt_sq (norm_nonneg _)]

/-- Distance between unit vectors after choosing the fitted phase to make
the overlap real and nonnegative. F is the squared overlap. -/
theorem aligned_direction_bound {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) (F τ : ℝ)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (aligned : (inner ℂ x y).re = Real.sqrt F)
    (fit : 1 - τ ≤ F) (hF : F ≤ 1) :
    ‖x - y‖ ≤ Real.sqrt (2 * (1 - Real.sqrt (1 - τ))) := by
  have hs : Real.sqrt (1 - τ) ≤ Real.sqrt F := Real.sqrt_le_sqrt fit
  have hs1 : Real.sqrt F ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hF
  have hnonneg : 0 ≤ 2 * (1 - Real.sqrt (1 - τ)) := by linarith
  have hsq := norm_sub_sq (𝕜 := ℂ) x y
  change ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * (inner ℂ x y).re + ‖y‖ ^ 2 at hsq
  rw [hx, hy, aligned] at hsq
  have htarget := Real.sq_sqrt hnonneg
  have hleft := norm_nonneg (x - y)
  have hright := Real.sqrt_nonneg (2 * (1 - Real.sqrt (1 - τ)))
  nlinarith

/-- Restore the norm of the aligned direction and allow an error in the
norm and in the phase applied to the fitted vector. -/
theorem scaled_transfer_bound {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x alignedFit estimatedFit : H) (r rhat direction dr da : ℝ)
    (hunit : ‖estimatedFit‖ = 1)
    (hr : 0 ≤ r) (hdir : ‖x - alignedFit‖ ≤ direction)
    (hnorm : |r - rhat| ≤ dr) (phaseChange : ‖alignedFit - estimatedFit‖ ≤ da) :
    ‖r • x - rhat • estimatedFit‖ ≤ dr + r * (direction + da) := by
  have hnormvec : ‖r • estimatedFit - rhat • estimatedFit‖ ≤ dr := by
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, hunit, mul_one]
    exact hnorm
  have hfit : ‖r • x - r • estimatedFit‖ ≤ r * (direction + da) := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left
      ((norm_triangle x alignedFit estimatedFit).trans
        (add_le_add hdir phaseChange)) hr
  calc
    ‖r • x - rhat • estimatedFit‖
        ≤ ‖r • x - r • estimatedFit‖ + ‖r • estimatedFit - rhat • estimatedFit‖ :=
          norm_triangle _ _ _
    _ ≤ r * (direction + da) + dr := add_le_add hfit hnormvec
    _ = dr + r * (direction + da) := add_comm _ _

/-- Compose the two same-input map errors with the transfer error. -/
theorem local_error_budget {H : Type*} [SeminormedAddCommGroup H]
    (exactFlow truncated realized returned : H)
    (C circuit readout : ℝ)
    (truncation : ‖exactFlow - truncated‖ ≤ C)
    (implementation : ‖truncated - realized‖ ≤ circuit)
    (transfer : ‖realized - returned‖ ≤ readout) :
    ‖exactFlow - returned‖ ≤ C + circuit + readout := by
  calc
    ‖exactFlow - returned‖ ≤ ‖exactFlow - realized‖ + ‖realized - returned‖ :=
      norm_triangle _ _ _
    _ ≤ (‖exactFlow - truncated‖ + ‖truncated - realized‖) + ‖realized - returned‖ :=
      add_le_add_right (norm_triangle _ _ _) _
    _ ≤ C + circuit + readout := add_le_add (add_le_add truncation implementation) transfer

end Carleman
