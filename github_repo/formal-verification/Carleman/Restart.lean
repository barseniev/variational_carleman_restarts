import Carleman.Comparison
import Carleman.Endpoint
import Carleman.Local
import Carleman.Supplement
import Carleman.Quadratic

open Set

namespace Carleman

/-- Amplification from the primitive of the logarithmic-norm bound. -/
noncomputable def amplification (A : ℝ → ℝ) (t : ℕ → ℝ) (i j : ℕ) : ℝ :=
  Real.exp (A (t j) - A (t i))

/-- The deterministic endpoint theorem starting from the differential
inequality for the squared distance between the two exact segment flows.
The local error allowance is relative to the flow from the incoming record. -/
theorem restart_endpoint (M : ℕ) (t : ℕ → ℝ) (b E : ℕ → ℝ) (σ : ℝ)
    (A dA : ℝ → ℝ) (D dEnergy : ℕ → ℝ → ℝ)
    (grid : ∀ j < M, t j ≤ t (j + 1))
    (initial : E 0 = 0)
    (hA : Continuous A)
    (hD : ∀ j < M, Continuous (D j))
    (nonneg : ∀ j < M, ∀ s, 0 ≤ D j s)
    (incoming : ∀ j < M, D j (t j) = E j)
    (derivA : ∀ j < M, ∀ s ∈ Ioo (t j) (t (j + 1)), HasDerivAt A (dA s) s)
    (derivEnergy : ∀ j < M, ∀ s ∈ Ioo (t j) (t (j + 1)),
      HasDerivAt (fun x => D j x ^ 2) (dEnergy j s) s)
    (diffIneq : ∀ j < M, ∀ s ∈ Ioo (t j) (t (j + 1)),
      D j s < σ → dEnergy j s ≤ 2 * dA s * D j s ^ 2)
    (tube : ∀ j < M, ∀ s ∈ Icc (t j) (t (j + 1)),
      Real.exp (A s - A (t j)) * budget (amplification A t) b j < σ)
    (localBound : ∀ j < M, E (j + 1) ≤ D j (t (j + 1)) + b j) :
    ∀ k ≤ M, E k ≤ budget (amplification A t) b k := by
  apply endpoint_bound M E b (amplification A t) initial
  · intro j
    exact (Real.exp_pos _).le
  · intro j
    simp [amplification]
  · intro i j k _ _
    unfold amplification
    rw [← Real.exp_add]
    congr 1
    ring
  · intro j hM hE
    have strict : ∀ s ∈ Icc (t j) (t (j + 1)),
        Real.exp (A s - A (t j)) * D j (t j) < σ := by
      intro s hs
      rw [incoming j hM]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le) (tube j hM s hs)
    have hcompare := tube_comparison (D j) A dA (dEnergy j)
      (hD j hM) hA (nonneg j hM) (derivA j hM) (derivEnergy j hM)
      (diffIneq j hM) strict (t (j + 1)) ⟨grid j hM, le_rfl⟩
    rw [incoming j hM] at hcompare
    exact (localBound j hM).trans (add_le_add_right hcompare.2 _)


/-- Specialization to the quadratic ODE in Methods. The logarithmic-norm
hypothesis is stated as a quadratic-form inequality throughout the tube. -/
theorem quadratic_restart_endpoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : ℕ) (t : ℕ → ℝ) (b E : ℕ → ℝ) (σ : ℝ)
    (A₁ : H →ₗ[ℝ] H) (Q : H →ₗ[ℝ] H →ₗ[ℝ] H)
    (A dA : ℝ → ℝ) (u : ℝ → H) (v : ℕ → ℝ → H)
    (grid : ∀ j < M, t j ≤ t (j + 1))
    (initial : E 0 = 0)
    (hA : Continuous A) (hu : Continuous u) (hv : ∀ j < M, Continuous (v j))
    (incoming : ∀ j < M, ‖v j (t j) - u (t j)‖ = E j)
    (derivA : ∀ j < M, ∀ s ∈ Ioo (t j) (t (j + 1)), HasDerivAt A (dA s) s)
    (odeU : ∀ j < M, ∀ s ∈ Ioo (t j) (t (j + 1)),
      HasDerivAt u (vectorField A₁ Q (u s)) s)
    (odeV : ∀ j < M, ∀ s ∈ Ioo (t j) (t (j + 1)),
      HasDerivAt (v j) (vectorField A₁ Q (v j s)) s)
    (logNorm : ∀ j < M, ∀ s ∈ Ioo (t j) (t (j + 1)), ∀ x : H,
      ‖x - u s‖ < σ → ∀ w : H, inner ℝ w (jacobianAction A₁ Q x w) ≤ dA s * ‖w‖ ^ 2)
    (tube : ∀ j < M, ∀ s ∈ Icc (t j) (t (j + 1)),
      Real.exp (A s - A (t j)) * budget (amplification A t) b j < σ)
    (localBound : ∀ j < M, E (j + 1) ≤ ‖v j (t (j + 1)) - u (t (j + 1))‖ + b j) :
    ∀ k ≤ M, E k ≤ budget (amplification A t) b k := by
  let D := fun j s => ‖v j s - u s‖
  let dEnergy := fun j s => 2 * inner ℝ (v j s - u s)
    (vectorField A₁ Q (v j s) - vectorField A₁ Q (u s))
  apply restart_endpoint M t b E σ A dA D dEnergy grid initial hA
  · intro j hj
    exact ((hv j hj).sub hu).norm
  · intro j hj s
    exact norm_nonneg _
  · exact incoming
  · exact derivA
  · intro j hj s hs
    exact ((odeV j hj s hs).sub (odeU j hj s hs)).norm_sq
  · intro j hj s hs hinside
    have hinside' : ‖v j s - u s‖ < σ := hinside
    have mid : ‖(1 / 2 : ℝ) • (u s + v j s) - u s‖ < σ := by
      have midpoint : (1 / 2 : ℝ) • (u s + v j s) - u s =
          (1 / 2 : ℝ) • (v j s - u s) := by module
      rw [midpoint, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith [norm_nonneg (v j s - u s)]
    unfold D dEnergy
    rw [midpoint_jacobian]
    calc
      _ ≤ 2 * (dA s * ‖v j s - u s‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (logNorm j hj s hs _ mid _) (by norm_num)
      _ = _ := by ring
  · exact tube
  · exact localBound

/-- The displayed local budget with the norm, angular chord and fidelity
terms combined. The realized endpoint is represented by its norm r and
normalized direction x. -/
theorem restart_local {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (exactFlow truncated x alignedFit estimatedFit : H)
    (r rhat rbar F τ C circuit dr da : ℝ)
    (hr : 0 ≤ r) (hrbar : r ≤ rbar)
    (hx : ‖x‖ = 1) (ha : ‖alignedFit‖ = 1) (he : ‖estimatedFit‖ = 1)
    (align : (inner ℂ x alignedFit).re = Real.sqrt F)
    (fit : 1 - τ ≤ F) (hF : F ≤ 1) (hda : 0 ≤ da)
    (hnorm : |r - rhat| ≤ dr) (phaseChange : ‖alignedFit - estimatedFit‖ ≤ da)
    (htrunc : ‖exactFlow - truncated‖ ≤ C)
    (hcircuit : ‖truncated - r • x‖ ≤ circuit) :
    ‖exactFlow - rhat • estimatedFit‖ ≤
      C + circuit + (dr + rbar * (Real.sqrt (2 * (1 - Real.sqrt (1 - τ))) + da)) := by
  let direction := Real.sqrt (2 * (1 - Real.sqrt (1 - τ)))
  have hdir : ‖x - alignedFit‖ ≤ direction :=
    aligned_direction_bound x alignedFit F τ hx ha align fit hF
  have htransfer := scaled_transfer_bound x alignedFit estimatedFit r rhat
    direction dr da he hr hdir hnorm phaseChange
  have scaleLe : r * (direction + da) ≤ rbar * (direction + da) :=
    mul_le_mul_of_nonneg_right hrbar (add_nonneg (Real.sqrt_nonneg _) hda)
  exact local_error_budget exactFlow truncated (r • x) (rhat • estimatedFit)
    C circuit _ htrunc hcircuit (htransfer.trans (add_le_add_left scaleLe _))

/-- The angular form of the local allowance. Represent the estimated
phase by a real angular displacement θ from the aligned fit. -/
theorem restart_local_angular {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (exactFlow truncated x alignedFit : H)
    (θ r rhat rbar F τ C circuit dr da : ℝ)
    (hr : 0 ≤ r) (hrbar : r ≤ rbar)
    (hx : ‖x‖ = 1) (ha : ‖alignedFit‖ = 1)
    (align : (inner ℂ x alignedFit).re = Real.sqrt F)
    (fit : 1 - τ ≤ F) (hF : F ≤ 1) (hθ : |θ| ≤ da)
    (hnorm : |r - rhat| ≤ dr)
    (htrunc : ‖exactFlow - truncated‖ ≤ C)
    (hcircuit : ‖truncated - r • x‖ ≤ circuit) :
    ‖exactFlow - rhat • (Complex.exp ((θ : ℂ) * Complex.I) • alignedFit)‖ ≤
      C + circuit + (dr + rbar * (Real.sqrt (2 * (1 - Real.sqrt (1 - τ))) + da)) := by
  let c := Complex.exp ((θ : ℂ) * Complex.I)
  have hc : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have he : ‖c • alignedFit‖ = 1 := by rw [norm_smul, hc, ha, one_mul]
  have phaseChange : ‖alignedFit - c • alignedFit‖ ≤ da := by
    calc
      _ = ‖c • alignedFit - alignedFit‖ := norm_sub_rev _ _
      _ = ‖(c - 1) • alignedFit‖ := by rw [sub_smul, one_smul]
      _ = ‖c - 1‖ := by rw [norm_smul, ha, mul_one]
      _ ≤ da := (phase_chord θ).trans hθ
  exact restart_local exactFlow truncated x alignedFit (c • alignedFit)
    r rhat rbar F τ C circuit dr da hr hrbar hx ha he
    align fit hF ((abs_nonneg θ).trans hθ) hnorm phaseChange htrunc hcircuit

end Carleman
