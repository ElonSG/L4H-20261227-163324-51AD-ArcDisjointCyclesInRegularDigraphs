import Mathlib.Tactic

namespace DirectedPacking.TwoDigons

theorem witness_matching_count (centers edges endpoints twinCenters : ℕ)
    (hMatching : 2 * edges ≤ centers)
    (hWitnesses : 2 * centers ≤ edges + endpoints + twinCenters) :
    3 * centers ≤ 2 * (endpoints + twinCenters) := by
  omega

theorem side_bound (a c w u : ℕ)
    (hWitnesses : 3 * a ≤ 2 * (w + u))
    (hIncidences : 2 * c + u + w ≤ 8) :
    a + c ≤ 5 := by omega

theorem order_bound (n a₁ a₂ c₁ c₂ : ℕ)
    (hPartition : n = 4 + a₁ + a₂ + c₁ + c₂)
    (h₁ : a₁ + c₁ ≤ 5) (h₂ : a₂ + c₂ ≤ 5) :
    n ≤ 14 := by omega

/-- The permanent twin leaves at most one additional predecessor per target.
If each of two mate vertices uses two targets, each mate is an internal target. -/
theorem two_mates (targets pTargets qTargets : Finset ℕ) (p q : ℕ)
    (hSize : targets.card = 4)
    (hp : p ∈ targets) (hq : q ∈ targets)
    (hSubp : pTargets ⊆ targets) (hSubq : qTargets ⊆ targets)
    (hpLoop : p ∉ pTargets) (hqLoop : q ∉ qTargets)
    (hDisjoint : Disjoint pTargets qTargets)
    (hNoDigon : ¬ (p ∈ qTargets ∧ q ∈ pTargets)) :
    pTargets.card ≤ 1 ∨ qTargets.card ≤ 1 := by
  by_contra! h
  have hUnion : pTargets ∪ qTargets = targets := by
    apply Finset.eq_of_subset_of_card_le (Finset.union_subset hSubp hSubq)
    rw [Finset.card_union_of_disjoint hDisjoint, hSize]
    omega
  have hpUnion : p ∈ pTargets ∪ qTargets := hUnion ▸ hp
  have hqUnion : q ∈ pTargets ∪ qTargets := hUnion ▸ hq
  exact hNoDigon ⟨(Finset.mem_union.mp hpUnion).resolve_left hpLoop,
    (Finset.mem_union.mp hqUnion).resolve_right hqLoop⟩

end DirectedPacking.TwoDigons

#print axioms DirectedPacking.TwoDigons.witness_matching_count
#print axioms DirectedPacking.TwoDigons.side_bound
#print axioms DirectedPacking.TwoDigons.order_bound
#print axioms DirectedPacking.TwoDigons.two_mates
