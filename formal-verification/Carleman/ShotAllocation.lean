import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace Carleman

/-- Assign the quotient to every setting and one extra shot to the
first remainder settings, as in the Figure 5 simulator. -/
def trainingShotsAt (train settings i : ℕ) : ℕ :=
  train / settings + if i < train % settings then 1 else 0

/-- Integer division allocates the entire training budget when there
is a positive number of settings. -/
theorem training_shots_exact (train settings : ℕ) (hs : 0 < settings) :
    ∑ i ∈ Finset.range settings, trainingShotsAt train settings i = train := by
  have hr := Nat.mod_lt train hs
  have count :
      (Finset.range settings).filter (fun i => i < train % settings) =
        Finset.range (train % settings) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨h.trans hr, h⟩⟩
  simp only [trainingShotsAt, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← Finset.sum_filter, count]
  simp [Nat.mod_add_div, Nat.add_comm]

/-- The two candidate-selection batches and all training probes use
exactly the accepted-shot budget. -/
theorem accepted_shots_exact (budget selection settings : ℕ)
    (hselection : selection ≤ budget) (hs : 0 < settings) :
    (∑ i ∈ Finset.range settings, trainingShotsAt (budget - selection) settings i) +
      selection / 2 + (selection - selection / 2) = budget := by
  rw [training_shots_exact _ _ hs]
  omega

end Carleman
