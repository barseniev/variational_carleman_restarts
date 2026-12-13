import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed

open Set

namespace Carleman

/-- The distance comparison is needed only until the first contact with the
tube boundary. Prove that a strict comparison envelope rules out contact. -/
theorem first_exit {a b σ : ℝ} (distance upper : ℝ → ℝ)
    (hcont : Continuous distance)
    (strict : ∀ t ∈ Icc a b, upper t < σ)
    (compare : ∀ t ∈ Icc a b,
      (∀ s ∈ Ico a t, distance s < σ) → distance t ≤ upper t) :
    ∀ t ∈ Icc a b, distance t < σ := by
  intro t ht
  by_contra hn
  let hit := Icc a b ∩ {s | σ ≤ distance s}
  have compactHit : IsCompact hit := isCompact_Icc.inter_right (isClosed_le continuous_const hcont)
  have nonemptyHit : hit.Nonempty := ⟨t, ht, le_of_not_gt hn⟩
  obtain ⟨u, hu, least⟩ := compactHit.exists_isLeast nonemptyHit
  have earlier : ∀ s ∈ Ico a u, distance s < σ := by
    intro s hs
    by_contra hns
    have hsHit : s ∈ hit := ⟨⟨hs.1, hs.2.le.trans hu.1.2⟩, le_of_not_gt hns⟩
    exact (not_le_of_gt hs.2) (least hsHit)
  exact (not_le_of_gt ((compare u hu.1 earlier).trans_lt (strict u hu.1))) hu.2

end Carleman
