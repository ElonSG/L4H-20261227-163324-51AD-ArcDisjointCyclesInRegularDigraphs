import Mathlib.Tactic

namespace DirectedPacking.SixFinite

theorem incidence_count (r groups ordinary c : ℕ)
    (hPartition : r = 3 * groups + ordinary)
    (hCount : c ≤ 3 * groups + 2 * ordinary) : c ≤ 2 * r := by
  omega

theorem order_count (n r b a₁ a₂ c₁ c₂ : ℕ)
    (hPartition : n = r + a₁ + a₂ + c₁ + c₂)
    (hSupport : r ≤ 2 * b)
    (hWitness₁ : 2 * a₁ ≤ r + a₁ + c₁)
    (hWitness₂ : 2 * a₂ ≤ r + a₂ + c₂)
    (hCenters₁ : c₁ ≤ 2 * r)
    (hCenters₂ : c₂ ≤ 2 * r) :
    n ≤ 11 * r ∧ n ≤ 22 * b ∧ (b ≤ 8 → n ≤ 176) := by
  omega

theorem four_centers_impossible (edges : ℕ)
    (hOrientation : edges ≤ 4 * 3 / 2) (hOut : 4 * 2 ≤ edges) : False := by
  omega

theorem same_witnesses {V : Type} [DecidableEq V]
    (incoming C S₁ S₂ : Finset V)
    (hDegree : incoming.card ≤ 6)
    (hC : C.card = 3) (hS₁ : S₁.card = 3) (hS₂ : S₂.card = 3)
    (hSubC : C ⊆ incoming) (hSub₁ : S₁ ⊆ incoming) (hSub₂ : S₂ ⊆ incoming)
    (hDis₁ : Disjoint C S₁) (hDis₂ : Disjoint C S₂) : S₁ = S₂ := by
  have hUnion₁ : C ∪ S₁ = incoming := Finset.eq_of_subset_of_card_le
    (Finset.union_subset hSubC hSub₁) (by rwa [Finset.card_union_of_disjoint hDis₁, hC, hS₁])
  have hUnion₂ : C ∪ S₂ = incoming := Finset.eq_of_subset_of_card_le
    (Finset.union_subset hSubC hSub₂) (by rwa [Finset.card_union_of_disjoint hDis₂, hC, hS₂])
  ext v
  constructor
  · intro hv
    have hn : v ∉ C := fun h => Finset.disjoint_left.mp hDis₁ h hv
    have hin : v ∈ C ∪ S₂ := hUnion₂ ▸ hSub₁ hv
    exact (Finset.mem_union.mp hin).resolve_left hn
  · intro hv
    have hn : v ∉ C := fun h => Finset.disjoint_left.mp hDis₂ h hv
    have hin : v ∈ C ∪ S₁ := hUnion₁ ▸ hSub₂ hv
    exact (Finset.mem_union.mp hin).resolve_left hn

end DirectedPacking.SixFinite

#print axioms DirectedPacking.SixFinite.incidence_count
#print axioms DirectedPacking.SixFinite.order_count
#print axioms DirectedPacking.SixFinite.four_centers_impossible
#print axioms DirectedPacking.SixFinite.same_witnesses
