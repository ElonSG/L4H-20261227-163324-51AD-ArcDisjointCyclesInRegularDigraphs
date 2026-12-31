import Mathlib.Tactic

namespace DirectedPacking.SixWeightedFourCycles

theorem directional_weight_bound (b a c w u e p singleWitnesses k : ℕ)
    (hPaired : 2 * a ≤ w + singleWitnesses)
    (hBudget : p + singleWitnesses ≤ 3 * b + k)
    (hUses : p + e = w + 2 * c + u) (hException : e ≤ u) :
    2 * (a + c) ≤ 3 * b + k := by
  omega

theorem total_cycle_count (n r b left right k1 k2 : ℕ)
    (hOrder : n = r + left + right)
    (hR : r ≤ 2 * b)
    (hLeft : 2 * left ≤ 3 * b + k1)
    (hRight : 2 * right ≤ 3 * b + k2)
    (hK1 : k1 ≤ b) (hK2 : k2 ≤ b) :
    2 * n ≤ 6 * b + 2 * r + k1 + k2 ∧
      2 * n ≤ 10 * b + k1 + k2 ∧ n ≤ 6 * b := by
  omega

theorem boundary_without_four_cycle (n r b left right : ℕ)
    (hOrder : n = r + left + right)
    (hR : r + 1 ≤ 2 * b)
    (hLeft : 2 * left + 2 ≤ 3 * b)
    (hRight : 2 * right + 2 ≤ 3 * b) :
    n + 3 ≤ 5 * b := by
  omega

end DirectedPacking.SixWeightedFourCycles

#print axioms DirectedPacking.SixWeightedFourCycles.directional_weight_bound
#print axioms DirectedPacking.SixWeightedFourCycles.total_cycle_count
#print axioms DirectedPacking.SixWeightedFourCycles.boundary_without_four_cycle
