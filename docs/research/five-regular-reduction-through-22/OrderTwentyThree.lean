import Mathlib.Tactic

namespace DirectedPacking.FiveOrderTwentyThree

theorem matching_loss (a₁ a₂ c t₁ t₂ g₁ g₂ e₁ e₂ : ℕ)
    (hPartition : 23 = 10 + a₁ + a₂ + c)
    (hg₁ : g₁ + 2 * a₁ = 10 + t₁) (hg₂ : g₂ + 2 * a₂ = 10 + t₂)
    (he₁ : e₁ + c + a₁ + t₁ = 10) (he₂ : e₂ + c + a₂ + t₂ = 10) :
    g₁ + g₂ + (g₁ + 3 * t₁ + 2 * e₁) ≤ 12 ∨
      g₁ + g₂ + (g₂ + 3 * t₂ + 2 * e₂) ≤ 12 := by
  omega

theorem nonmatching_impossible (r a₁ a₂ c t₁ t₂ : ℕ)
    (hPartition : 23 = r + a₁ + a₂ + c)
    (hSupport : r ≤ 9)
    (hGroups₁ : 2 * a₁ ≤ r + t₁) (hGroups₂ : 2 * a₂ ≤ r + t₂)
    (hIncidences₁ : c + a₁ + t₁ ≤ r)
    (hIncidences₂ : c + a₂ + t₂ ≤ r) : False := by
  omega

theorem order_bound (n r a₁ a₂ c t₁ t₂ : ℕ)
    (hPartition : n = r + a₁ + a₂ + c)
    (hGroups₁ : 2 * a₁ ≤ r + t₁) (hGroups₂ : 2 * a₂ ≤ r + t₂)
    (hIncidences₁ : c + a₁ + t₁ ≤ r)
    (hIncidences₂ : c + a₂ + t₂ ≤ r) : 2 * n ≤ 5 * r := by
  omega

theorem shores_intersect {V : Type} [DecidableEq V] (T S Z : Finset V)
    (hT : T.card = 4) (hS : S.card = 3) (hZ : Z.card = 5)
    (hTZ : T ⊆ Z) (hSZ : S ⊆ Z) : 2 ≤ (T ∩ S).card := by
  have hCard := Finset.card_union_add_card_inter T S
  have hBound := Finset.card_le_card (Finset.union_subset hTZ hSZ)
  omega

theorem schedule :
    5 * 23 - 2 * 5 - 4 * 3 = (93 : ℕ) ∧
    236 * 93 + 1319 * 11 > 1555 * 23 ∧
    236 * 83 + 1319 * 13 > 1555 * 23 ∧
    71 ≥ 23 + 38 ∧
    93 - 10 - 12 - 13 = (58 : ℕ) ∧
    58 ≥ 2 * 23 + 1 ∧
    5 + 3 + 3 + 4 = (15 : ℕ) := by decide

end DirectedPacking.FiveOrderTwentyThree

#print axioms DirectedPacking.FiveOrderTwentyThree.matching_loss
#print axioms DirectedPacking.FiveOrderTwentyThree.nonmatching_impossible
#print axioms DirectedPacking.FiveOrderTwentyThree.order_bound
#print axioms DirectedPacking.FiveOrderTwentyThree.shores_intersect
#print axioms DirectedPacking.FiveOrderTwentyThree.schedule
