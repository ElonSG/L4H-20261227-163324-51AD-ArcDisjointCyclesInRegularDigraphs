import Mathlib.Tactic

namespace DirectedPacking.EighteenThreeDigons

theorem full_degree_count (m k : ℕ) (hm : 99 ≤ m)
    (hCounts : m ≤ 5 * (18 - k) + 6 * k) (hk : k ≤ 18) :
    9 ≤ k := by omega

theorem adjacent_full_pair (full nonneighbors : ℕ)
    (hFull : 9 ≤ full) (hMissing : nonneighbors ≤ 5) :
    nonneighbors < full - 1 := by omega

theorem neighbor_overlap (common outside : ℕ)
    (hOut : 6 ≤ common + outside) (hNonneighbors : outside ≤ 5)
    (hNoLoop : common ≤ 5) :
    1 ≤ common ∧ common ≤ 5 := by omega

theorem reserved_cycle_counts :
    108 - 2 * 3 = 102 ∧ 102 - 3 = 99 ∧ 99 - 3 = 96 ∧
    (∀ k : Fin 6, 73 ≤ (96 : ℕ) - 4 * k.val) ∧
    96 - 6 * 4 = 72 ∧ 3 + 2 + 6 + 10 = 21 ∧ 3 + 2 + 6 + 6 + 4 = 21 := by
  decide

end DirectedPacking.EighteenThreeDigons

#print axioms DirectedPacking.EighteenThreeDigons.full_degree_count
#print axioms DirectedPacking.EighteenThreeDigons.adjacent_full_pair
#print axioms DirectedPacking.EighteenThreeDigons.neighbor_overlap
#print axioms DirectedPacking.EighteenThreeDigons.reserved_cycle_counts
