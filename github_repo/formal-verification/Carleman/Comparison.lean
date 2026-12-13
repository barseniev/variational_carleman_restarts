import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
import Carleman.FirstExit

open Set

namespace Carleman

/-- Differential comparison for the squared state distance. The primitive
is twice the integrated logarithmic norm. The differential inequality is
only required in the interior, allowing a piecewise smooth growth bound. -/
theorem integrating_factor {a b : ℝ} (f df G dG : ℝ → ℝ)
    (hf : Continuous f) (hG : Continuous G)
    (derivF : ∀ t ∈ Ioo a b, HasDerivAt f (df t) t)
    (derivG : ∀ t ∈ Ioo a b, HasDerivAt G (dG t) t)
    (diffIneq : ∀ t ∈ Ioo a b, df t ≤ dG t * f t)
    (hab : a ≤ b) :
    f b ≤ Real.exp (G b - G a) * f a := by
  let scaled := fun t => Real.exp (-G t) * f t
  have hd : ∀ t ∈ Ioo a b,
      HasDerivAt scaled (Real.exp (-G t) * (df t - dG t * f t)) t := by
    intro t ht
    convert ((derivG t ht).neg.exp.mul (derivF t ht)) using 1
    simp only [Pi.neg_apply]
    ring
  have hs : Continuous scaled := hG.neg.rexp.mul hf
  have anti : AntitoneOn scaled (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hs.continuousOn
    · rw [interior_Icc]
      exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hd t ht).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (diffIneq t ht))
  have hb : Real.exp (-G b) * f b ≤ Real.exp (-G a) * f a :=
    anti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have mul := mul_le_mul_of_nonneg_left hb (Real.exp_pos (G b)).le
  simpa only [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul,
    sub_eq_add_neg] using mul

/-- Apply the differential comparison up to first contact with the tube.
Here D is the state distance and A is a primitive of the logarithmic norm. -/
theorem tube_comparison {a b σ : ℝ} (D A dA dEnergy : ℝ → ℝ)
    (hD : Continuous D) (hA : Continuous A) (nonneg : ∀ t, 0 ≤ D t)
    (derivA : ∀ t ∈ Ioo a b, HasDerivAt A (dA t) t)
    (derivEnergy : ∀ t ∈ Ioo a b, HasDerivAt (fun s => D s ^ 2) (dEnergy t) t)
    (diffIneq : ∀ t ∈ Ioo a b, D t < σ → dEnergy t ≤ 2 * dA t * D t ^ 2)
    (strict : ∀ t ∈ Icc a b, Real.exp (A t - A a) * D a < σ) :
    ∀ t ∈ Icc a b, D t < σ ∧ D t ≤ Real.exp (A t - A a) * D a := by
  have compare : ∀ t ∈ Icc a b,
      (∀ s ∈ Ico a t, D s < σ) → D t ≤ Real.exp (A t - A a) * D a := by
    intro t ht inside
    have inclus (s : ℝ) (hs : s ∈ Ioo a t) : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_le ht.2⟩
    have energy := integrating_factor (fun s => D s ^ 2) dEnergy (fun s => 2 * A s)
      (fun s => 2 * dA s) (hD.pow 2) (continuous_const.mul hA)
      (fun s hs => derivEnergy s (inclus s hs))
      (fun s hs => (derivA s (inclus s hs)).const_mul 2)
      (fun s hs => diffIneq s (inclus s hs) (inside s ⟨hs.1.le, hs.2⟩)) ht.1
    have heq : Real.exp (2 * A t - 2 * A a) = (Real.exp (A t - A a)) ^ 2 := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [heq, ← mul_pow] at energy
    exact (sq_le_sq₀ (nonneg t) (mul_nonneg (Real.exp_pos _).le (nonneg a))).mp energy
  have inside := first_exit D (fun t => Real.exp (A t - A a) * D a) hD strict compare
  intro t ht
  exact ⟨inside t ht, compare t ht (fun s hs => inside s ⟨hs.1, hs.2.le.trans ht.2⟩)⟩

end Carleman
