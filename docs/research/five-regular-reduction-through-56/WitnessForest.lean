import Mathlib.Tactic

namespace DirectedPacking.FiveWitnessForest

theorem bound (n r e b a₁ a₂ c : ℕ)
    (hPartition : n = r+a₁+a₂+c) (hFirst : 3*a₁ ≤ 2*r) (hSecond : 3*a₂ ≤ 2*r)
    (hBudget : c + e ≤ 5*r) (hPairs : c ≤ 2*e)
    (hSupport : r ≤ 2*b) : 3*n ≤ 34*b := by omega

theorem two_digons_exception (n e c a₁ a₂ k : ℕ)
    (hN : 16 ≤ n) (hE : e ≤ 8) (hC : c ≤ e)
    (hPartition : n = 4+c+a₁+a₂) (hA : 3*a₁ ≤ 8) (hB : 3*a₂ ≤ 8)
    (hK : e ≤ 2*k + 3) (hBudget : k+c+a₂+e ≤ 20) : False := by omega

end DirectedPacking.FiveWitnessForest

#print axioms DirectedPacking.FiveWitnessForest.bound
#print axioms DirectedPacking.FiveWitnessForest.two_digons_exception
