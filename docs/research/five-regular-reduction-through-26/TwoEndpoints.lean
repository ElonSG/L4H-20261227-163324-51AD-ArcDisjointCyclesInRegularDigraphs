import Mathlib.Tactic

namespace DirectedPacking.FiveTwoEndpoints

theorem count (n r b a₁ a₂ c : ℕ)
    (hPartition : n = r+a₁+a₂+c) (hSupport : r ≤ 2*b)
    (hFirst : 3*a₁ ≤ 2*r)
    (hBackward : 2*c+2*a₂ ≤ 2*r) :
    3*n ≤ 16*b ∧ (b ≤ 5 → n ≤ 26) ∧ (b ≤ 4 → n ≤ 21) ∧ (b ≤ 3 → n ≤ 16) := by omega

theorem two_points_one_blocker {V : Type} [DecidableEq V]
    (outgoing T : Finset V) (v x y : V)
    (hCard : outgoing.card = 5) (hT : T.card = 3)
    (hx : x ∉ T) (hy : y ∉ T) (hv : v ∉ T)
    (hne : x ≠ y) (hxv : x ≠ v) (hyv : y ≠ v)
    (hSub : T ⊆ outgoing) (hv' : v ∈ outgoing) (hx' : x ∈ outgoing) (hy' : y ∈ outgoing) :
    False := by
  have h : insert x (insert y (insert v T)) ⊆ outgoing :=
    Finset.insert_subset hx' (Finset.insert_subset hy' (Finset.insert_subset hv' hSub))
  have hCard' := Finset.card_le_card h
  rw [Finset.card_insert_of_notMem (by simp [hne,hxv,hx]),
      Finset.card_insert_of_notMem (by simp [hyv,hy]),
      Finset.card_insert_of_notMem hv] at hCard'
  omega

end DirectedPacking.FiveTwoEndpoints

#print axioms DirectedPacking.FiveTwoEndpoints.count
#print axioms DirectedPacking.FiveTwoEndpoints.two_points_one_blocker
