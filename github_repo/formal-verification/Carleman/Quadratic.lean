import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic

namespace Carleman

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The quadratic vector field, with arbitrary (possibly nonsymmetric)
bilinear Q. -/
def vectorField (A₁ : H →ₗ[ℝ] H) (Q : H →ₗ[ℝ] H →ₗ[ℝ] H) (x : H) : H :=
  A₁ x + Q x x

/-- Jacobian action at x applied to w. -/
def jacobianAction (A₁ : H →ₗ[ℝ] H) (Q : H →ₗ[ℝ] H →ₗ[ℝ] H) (x w : H) : H :=
  A₁ w + Q x w + Q w x

/-- For a quadratic field, averaging the Jacobian on the joining line
is exactly its evaluation at the midpoint. -/
theorem midpoint_jacobian (A₁ : H →ₗ[ℝ] H) (Q : H →ₗ[ℝ] H →ₗ[ℝ] H) (u v : H) :
    vectorField A₁ Q v - vectorField A₁ Q u =
      jacobianAction A₁ Q ((1 / 2 : ℝ) • (u + v)) (v - u) := by
  simp only [vectorField, jacobianAction, map_sub, map_smul, map_add,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply]
  module

/-- Turn the logarithmic-norm hypothesis at the midpoint into the
squared-distance derivative and inequality used by the tube proof. -/
theorem quadratic_distance_derivative (A₁ : H →ₗ[ℝ] H) (Q : H →ₗ[ℝ] H →ₗ[ℝ] H)
    (u v : ℝ → H) (t ell : ℝ)
    (hu : HasDerivAt u (vectorField A₁ Q (u t)) t)
    (hv : HasDerivAt v (vectorField A₁ Q (v t)) t)
    (logNorm : ∀ w : H, inner ℝ w (jacobianAction A₁ Q ((1 / 2 : ℝ) • (u t + v t)) w)
      ≤ ell * ‖w‖ ^ 2) :
    ∃ d ≤ 2 * ell * ‖v t - u t‖ ^ 2, HasDerivAt (fun s => ‖v s - u s‖ ^ 2) d t := by
  have hw := (hv.sub hu).norm_sq
  rw [midpoint_jacobian A₁ Q (u t) (v t)] at hw
  refine ⟨_, ?_, hw⟩
  change 2 * inner ℝ (v t - u t) _ ≤ _
  calc
    _ ≤ 2 * (ell * ‖v t - u t‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (logNorm (v t - u t)) (by norm_num)
    _ = _ := by ring

end

end Carleman
