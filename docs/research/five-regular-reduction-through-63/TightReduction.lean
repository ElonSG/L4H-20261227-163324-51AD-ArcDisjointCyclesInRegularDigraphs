import Mathlib.Tactic

namespace DirectedPacking.FiveTightReduction

open Finset

theorem bound_of_shore_counts (n r e b a₁ a₂ c : ℕ)
    (hPartition : n = r+a₁+a₂+c) (hFirst : a₁ ≤ r) (hSecond : a₂ ≤ r)
    (hBudget : c + e ≤ 5*r) (hPairs : c ≤ 2*e)
    (hSupport : r ≤ 2*b) (hInternal : 2*b ≤ e) :
    n ≤ 14*b ∧ 3*n ≤ 38*b := by omega


end DirectedPacking.FiveTightReduction

#print axioms DirectedPacking.FiveTightReduction.bound_of_shore_counts
