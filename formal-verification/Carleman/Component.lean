import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

open scoped BigOperators

namespace Carleman

/-- Monotonicity and induction for an entrywise error recurrence. The
one-step bound is the result of expanding the quadratic circuit map.
All the quantities on the right are nonnegative error coefficients. -/
theorem component_endpoint {ι : Type*} [Fintype ι]
    (M : ℕ) (E X b : ℕ → ι → ℝ)
    (J : ℕ → ι → ι → ℝ) (Q : ι → ι → ι → ℝ)
    (nonneg : ∀ j i, 0 ≤ E j i)
    (nonnegJ : ∀ j i p, 0 ≤ J j i p)
    (nonnegQ : ∀ i p q, 0 ≤ Q i p q)
    (initial : ∀ i, E 0 i ≤ X 0 i)
    (step : ∀ j < M, ∀ i,
      E (j + 1) i ≤ b j i + (∑ p, J j i p * E j p) +
        ∑ p, ∑ q, Q i p q * (E j p * E j q))
    (certificate : ∀ j < M, ∀ i,
      b j i + (∑ p, J j i p * X j p) +
        (∑ p, ∑ q, Q i p q * (X j p * X j q)) ≤ X (j + 1) i) :
    ∀ j ≤ M, ∀ i, E j i ≤ X j i := by
  intro j
  induction j with
  | zero =>
      intro _ i
      exact initial i
  | succ j ih =>
      intro hj i
      have hM : j < M := Nat.lt_of_succ_le hj
      have leX := ih (Nat.le_of_lt hM)
      have lin : (∑ p, J j i p * E j p) ≤ ∑ p, J j i p * X j p :=
        Finset.sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left (leX p) (nonnegJ j i p))
      have quad : (∑ p, ∑ q, Q i p q * (E j p * E j q)) ≤
          ∑ p, ∑ q, Q i p q * (X j p * X j q) := by
        apply Finset.sum_le_sum
        intro p _
        apply Finset.sum_le_sum
        intro q _
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (leX p) (leX q) (nonneg j q) ((nonneg j p).trans (leX p)))
          (nonnegQ i p q)
      exact (step j hM i).trans ((add_le_add (add_le_add_left lin _) quad).trans (certificate j hM i))

/-- Coordinate of an order-m tensor power indexed by the tuple p. -/
def tensorMonomial {ι 𝕜 : Type*} [CommMonoid 𝕜] {m : ℕ}
    (v : ι → 𝕜) (p : Fin m → ι) : 𝕜 :=
  ∏ k, v (p k)

/-- Expand a tensor monomial around a reference vector by choosing
the increment at each position in a subset of the tensor indices. -/
theorem tensorMonomial_add {ι 𝕜 : Type*} [CommSemiring 𝕜] {m : ℕ}
    (x e : ι → 𝕜) (p : Fin m → ι) :
    tensorMonomial (fun i => x i + e i) p =
      ∑ S : Finset (Fin m), (∏ k ∈ S, e (p k)) * ∏ k ∈ Sᶜ, x (p k) := by
  simpa only [tensorMonomial, add_comm] using
    (Fintype.prod_add (fun k : Fin m => e (p k)) (fun k => x (p k)))

/-- Remove the constant term of the tensor expansion. Each remaining
summand has at least one increment factor. -/
theorem tensorMonomial_sub {ι 𝕜 : Type*} [CommRing 𝕜] {m : ℕ}
    (x e : ι → 𝕜) (p : Fin m → ι) :
    tensorMonomial (fun i => x i + e i) p - tensorMonomial x p =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin m))).erase ∅,
        (∏ k ∈ S, e (p k)) * ∏ k ∈ Sᶜ, x (p k) := by
  rw [tensorMonomial_add]
  have h := Finset.sum_erase_add (Finset.univ : Finset (Finset (Fin m)))
    (fun S => (∏ k ∈ S, e (p k)) * ∏ k ∈ Sᶜ, x (p k))
    (Finset.mem_univ (∅ : Finset (Fin m)))
  simp [tensorMonomial] at h ⊢

/-- Exact expansion of the difference of a finite tensor-polynomial
map at two inputs, before grouping the nonempty subsets by degree. -/
theorem tensorPolynomial_increment {ι κ 𝕜 : Type*} [Fintype ι] [CommRing 𝕜] (N : ℕ)
    (c : κ → 𝕜) (A : (m : Fin N) → κ → (Fin (m.val + 1) → ι) → 𝕜)
    (x e : ι → 𝕜) (i : κ) :
    (c i + ∑ m : Fin N, ∑ p, A m i p * tensorMonomial (fun k => x k + e k) p) -
      (c i + ∑ m : Fin N, ∑ p, A m i p * tensorMonomial x p) =
      ∑ m : Fin N, ∑ p, A m i p *
        (∑ S ∈ (Finset.univ : Finset (Finset (Fin (m.val + 1)))).erase ∅,
          (∏ k ∈ S, e (p k)) * ∏ k ∈ Sᶜ, x (p k)) := by
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [← mul_sub, tensorMonomial_sub]

/-- Theorem 2 for arbitrary truncation degree. The Taylor hypothesis is
the exact expansion of the scale-restored polynomial map in coordinates.
Lean checks the complex triangle inequality, tensor majorization,
checkpoint induction, and Euclidean comparison. -/
theorem polynomial_component_endpoint {ι : Type*} [Fintype ι]
    (M N : ℕ) (u x : ℕ → ι → ℂ) (F : ℕ → (ι → ℂ) → ι → ℂ)
    (T : ℕ → (m : Fin N) → ι → (Fin (m.val + 1) → ι) → ℂ)
    (d transfer X : ℕ → ι → ℝ)
    (initial : u 0 = x 0) (X_initial : ∀ i, 0 ≤ X 0 i)
    (taylor : ∀ j < M, ∀ i,
      F j (u j) i - F j (x j) i =
        ∑ m : Fin N, ∑ p : Fin (m.val + 1) → ι,
          T j m i p * tensorMonomial (fun k => u j k - x j k) p)
    (defect : ∀ j < M, ∀ i, ‖F j (x j) i - x (j + 1) i‖ ≤ d j i)
    (transfer_bound : ∀ j < M, ∀ i, ‖u (j + 1) i - F j (u j) i‖ ≤ transfer j i)
    (certificate : ∀ j < M, ∀ i,
      d j i + transfer j i +
        (∑ m : Fin N, ∑ p : Fin (m.val + 1) → ι,
          ‖T j m i p‖ * tensorMonomial (X j) p) ≤ X (j + 1) i) :
    ∀ j ≤ M,
      (∀ i, ‖u j i - x j i‖ ≤ X j i) ∧
        Real.sqrt (∑ i, ‖u j i - x j i‖ ^ 2) ≤ Real.sqrt (∑ i, X j i ^ 2) := by
  have entrywise : ∀ j ≤ M, ∀ i, ‖u j i - x j i‖ ≤ X j i := by
    intro j
    induction j with
    | zero =>
        intro _ i
        simpa [initial] using X_initial i
    | succ j ih =>
        intro hj i
        have hM : j < M := Nat.lt_of_succ_le hj
        have leX := ih (Nat.le_of_lt hM)
        have propagation : ‖F j (u j) i - F j (x j) i‖ ≤
            ∑ m : Fin N, ∑ p : Fin (m.val + 1) → ι,
              ‖T j m i p‖ * tensorMonomial (X j) p := by
          rw [taylor j hM i]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
          rw [norm_mul, tensorMonomial, norm_prod, tensorMonomial]
          exact mul_le_mul_of_nonneg_left
            (Finset.prod_le_prod (fun k _ => norm_nonneg _)
              (fun k _ => leX (p k))) (norm_nonneg _)
        have decompose : u (j + 1) i - x (j + 1) i =
            ((F j (x j) i - x (j + 1) i) + (u (j + 1) i - F j (u j) i)) +
              (F j (u j) i - F j (x j) i) := by ring
        rw [decompose]
        exact (norm_add_le _ _).trans
          ((add_le_add ((norm_add_le _ _).trans
            (add_le_add (defect j hM i) (transfer_bound j hM i))) propagation).trans
              (certificate j hM i))
  intro j hj
  refine ⟨entrywise j hj, Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)⟩
  exact pow_le_pow_left₀ (norm_nonneg _) (entrywise j hj i) 2

end Carleman
