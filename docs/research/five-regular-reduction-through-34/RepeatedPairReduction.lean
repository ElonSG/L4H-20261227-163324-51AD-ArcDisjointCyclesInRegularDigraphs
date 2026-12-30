import Mathlib.Tactic

namespace DirectedPacking.FiveRepeatedPairReduction

theorem no_split_bound (n r e b t a₁ a₂ c : ℕ)
    (hPartition : n = r+a₁+a₂+c)
    (hFirst : 3*a₁ + 2*t ≤ 2*r)
    (hSecond : 3*a₂ + 2*t ≤ 2*r)
    (hBudget : c + e ≤ 5*r) (hPairs : c ≤ e+t)
    (hSupport : r ≤ 2*b) :
    6*n+5*t ≤ 29*r ∧ (b ≤ 5 → n ≤ 47) := by
  constructor
  · omega
  · intro hb
    by_cases ht : 0 < t <;> omega

theorem witness_groups_bound (a singles pairs : ℕ)
    (hWitnessGroups : a = singles + pairs)
    (hOrdinaryWitnesses : 2*singles ≤ a) :
    a ≤ 2*pairs := by omega

theorem bounded_support (n r a₁ a₂ c : ℕ)
    (hPartition : n = r+a₁+a₂+c)
    (hFirst : 3*a₁ ≤ 2*r) (hSecond : 3*a₂ ≤ 2*r)
    (hCapacity : c ≤ 2*r)
    (hSupport : r ≤ 10)
    (hDiscount : 9 ≤ r → c + max a₁ a₂ ≤ 2*r + (10-r)) :
    n ≤ 36 := by
  by_cases hr : r ≤ 8
  · omega
  · have h := hDiscount (by omega)
    omega

theorem ten_endpoints_bound (n a₁ a₂ e c q₁ q₂ δ₁ δ₂ k₁ k₂ : ℕ)
    (hPartition : n = 10+a₁+a₂+c)
    (hFirst : a₁ ≤ 6) (hSecond : a₂ ≤ 6)
    (hQ₁ : a₁ ≤ 2*q₁) (hQ₂ : a₂ ≤ 2*q₂)
    (hTwins₁ : 2*q₁ ≤ δ₁) (hTwins₂ : 2*q₂ ≤ δ₂)
    (hCap₁ : c + δ₁ ≤ 20) (hCap₂ : c + δ₂ ≤ 20)
    (hInternal₁ : c + 3*δ₁ ≤ e+4*q₁)
    (hInternal₂ : c + 3*δ₂ ≤ e+4*q₂)
    (hExternal₁ : c + 2*δ₁ + 2*a₁ ≤ k₁+20+2*q₁)
    (hExternal₂ : c + 2*δ₂ + 2*a₂ ≤ k₂+20+2*q₂)
    (hBudget₁ : k₁+e+c+a₂+q₂ ≤ 50)
    (hBudget₂ : k₂+e+c+a₁+q₁ ≤ 50) :
    n ≤ 34 := by
  interval_cases a₁ <;> interval_cases a₂ <;> omega

end DirectedPacking.FiveRepeatedPairReduction

#print axioms DirectedPacking.FiveRepeatedPairReduction.no_split_bound
#print axioms DirectedPacking.FiveRepeatedPairReduction.witness_groups_bound
#print axioms DirectedPacking.FiveRepeatedPairReduction.bounded_support
#print axioms DirectedPacking.FiveRepeatedPairReduction.ten_endpoints_bound
