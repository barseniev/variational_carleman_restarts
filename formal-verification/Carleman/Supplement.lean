import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

namespace Carleman

/-- S1. Given the homogeneous-term majorant, bound the entire omitted
tail with its closed form. The term sequence is indexed from degree one. -/
theorem geometric_truncation_tail {H : Type*} [NormedAddCommGroup H] [CompleteSpace H]
    (term : ℕ → H) (N : ℕ) (R ρ : ℝ)
    (hρ : 0 ≤ ρ) (converges : ρ < 1)
    (majorant : ∀ n : ℕ, ‖term n‖ ≤ R * ρ ^ n) :
    ‖∑' n : ℕ, term (N + n)‖ ≤ R * ρ ^ N / (1 - ρ) := by
  have hrs : ‖ρ‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hρ]
  have hs := (hasSum_geometric_of_norm_lt_one hrs).mul_left (R * ρ ^ N)
  have hw : ∀ n, ‖term (N + n)‖ ≤ (R * ρ ^ N) * ρ ^ n := by
    intro n
    simpa only [pow_add, mul_assoc] using majorant (N + n)
  have hn := Summable.of_nonneg_of_le (fun n => norm_nonneg (term (N + n))) hw hs.summable
  calc
    ‖∑' n : ℕ, term (N + n)‖ ≤ ∑' n : ℕ, ‖term (N + n)‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n : ℕ, (R * ρ ^ N) * ρ ^ n := hn.tsum_le_tsum hw hs.summable
    _ = R * ρ ^ N / (1 - ρ) := by rw [hs.tsum_eq, div_eq_mul_inv]

/-- S2. Uniform quadratic discrepancy on the incoming ball, using an
abstract bilinear map with a product-norm bound. -/
theorem quadratic_ball_bound {H K : Type*}
    [SeminormedAddCommGroup H] [SeminormedAddCommGroup K]
    (Q : H →+ H →+ K) (u v : H) (A σ : ℝ)
    (hA : 0 ≤ A) (hσ : 0 ≤ σ) (ball : ‖v - u‖ ≤ σ)
    (qnorm : ∀ x y, ‖Q x y‖ ≤ A * (‖x‖ * ‖y‖)) :
    ‖Q v v - Q u u‖ ≤ A * (σ * (2 * ‖u‖ + σ)) := by
  have hv : ‖v‖ ≤ ‖u‖ + σ := by
    calc
      ‖v‖ = ‖u + (v - u)‖ := by
        congr 1
        abel
      _ ≤ ‖u‖ + ‖v - u‖ := norm_add_le _ _
      _ ≤ ‖u‖ + σ := add_le_add_left ball _
  have split : Q v v - Q u u = Q (v - u) v + Q u (v - u) := by
    simp only [map_sub, AddMonoidHom.sub_apply]
    abel
  rw [split]
  calc
    _ ≤ ‖Q (v - u) v‖ + ‖Q u (v - u)‖ := norm_add_le _ _
    _ ≤ A * (‖v - u‖ * ‖v‖) + A * (‖u‖ * ‖v - u‖) := add_le_add (qnorm _ _) (qnorm _ _)
    _ ≤ A * (σ * (‖u‖ + σ)) + A * (‖u‖ * σ) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (mul_le_mul ball hv (norm_nonneg _) hσ) hA)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ball (norm_nonneg _)) hA)
    _ = A * (σ * (2 * ‖u‖ + σ)) := by ring

/-- The angular allowance in the paper bounds the chord distance. The
argument is any real representative of the phase difference. -/
theorem phase_chord (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hnorm :
      ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = 2 - 2 * Real.cos θ := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hcos := Real.cos_two_mul' (θ / 2)
  rw [show (2 : ℝ) * (θ / 2) = θ by ring] at hcos
  have hs := Real.sin_sq_add_cos_sq (θ / 2)
  have hsin := Real.abs_sin_le_abs (x := θ / 2)
  have hsinSq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 :=
    sq_le_sq.mpr hsin
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [hnorm, sq_abs]
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq

end Carleman
