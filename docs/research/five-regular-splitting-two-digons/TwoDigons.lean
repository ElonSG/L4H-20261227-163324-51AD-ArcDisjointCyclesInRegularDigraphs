import Mathlib.Tactic

namespace DirectedPacking.FiveTwoDigons

theorem small_support_bound (n r e a₁ a₂ c : ℕ)
    (hr : r ≤ 3) (he : e ≤ 5)
    (hPartition : n = r+a₁+a₂+c) (hFirst : a₁ ≤ r) (hSecond : a₂ ≤ r)
    (hBalanced : c ≤ e) : n ≤ 14 := by omega

theorem four_endpoint_exception (n e a₁ a₂ c k : ℕ)
    (hn : 18 ≤ n) (he : e ≤ 8) (hPartition : n = 4+a₁+a₂+c)
    (hFirst : a₁ ≤ 4) (hSecond : a₂ ≤ a₁)
    (hBalanced : c ≤ e) (hMass : e + 3*a₁ ≤ 2*k+12)
    (hBudget : k+c+a₂+e ≤ 20) :
    n = 18 ∧ e = 6 ∧ c = 6 ∧ a₁ = 4 ∧ a₂ = 4 ∧ k ≤ 4 := by
  interval_cases a₁ <;> interval_cases a₂ <;> omega

end DirectedPacking.FiveTwoDigons

#print axioms DirectedPacking.FiveTwoDigons.small_support_bound
#print axioms DirectedPacking.FiveTwoDigons.four_endpoint_exception
