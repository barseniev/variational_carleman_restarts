import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

open Set MeasureTheory

namespace Carleman

/-- S1 and S2. The cancellation in the Duhamel majorant: the multiplicity
of the homogeneous products is canceled by integrating the corresponding
power of the scalar comparison variable. -/
theorem duhamel_integral (ρ ρ' : ℝ → ℝ) (t : ℝ) (n : ℕ)
    (ht : 0 ≤ t) (h0 : ρ 0 = 0)
    (cont : Continuous ρ) (cont' : Continuous ρ')
    (deriv : ∀ s ∈ Ioo 0 t, HasDerivAt ρ (ρ' s) s) :
    (∫ s in (0 : ℝ)..t, (n + 1 : ℝ) * (ρ' s * ρ s ^ n)) = ρ t ^ (n + 1) := by
  let f := fun s => ρ s ^ (n + 1)
  have fcont : Continuous f := cont.pow _
  have gcont : Continuous (fun s => (n + 1 : ℝ) * (ρ' s * ρ s ^ n)) :=
    continuous_const.mul (cont'.mul (cont.pow _))
  have fd : ∀ s ∈ Ioo 0 t, HasDerivAt f ((n + 1 : ℝ) * (ρ' s * ρ s ^ n)) s := by
    intro s hs
    convert (deriv s hs).pow (n + 1) using 1
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht fcont.continuousOn fd
    (gcont.intervalIntegrable _ _)]
  simp [f, h0]

end Carleman
