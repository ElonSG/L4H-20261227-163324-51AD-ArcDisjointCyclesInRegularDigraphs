import Mathlib.Tactic

namespace DirectedPacking.MatchingDigons

theorem order_bounds (n r b a₁ a₂ c t₁ t₂ : ℕ)
    (hPartition : n = r + a₁ + a₂ + c)
    (hSupport : r = 2 * b)
    (hBudget₁ : c + a₁ + t₁ ≤ r) (hBudget₂ : c + a₂ + t₂ ≤ r)
    (hGroups₁ : 2 * a₁ ≤ r + t₁) (hGroups₂ : 2 * a₂ ≤ r + t₂) :
    n ≤ 5 * b ∧
      (n = 5 * b → a₁ = b ∧ a₂ = b ∧ c = b ∧ t₁ = 0 ∧ t₂ = 0) := by
  omega

theorem nonmatching_order_bounds (n r b : ℕ)
    (hSupport : r < 2 * b) (hOrder : 3 * n ≤ 8 * r) :
    (b ≤ 5 → n ≤ 24) ∧ (b ≤ 4 → n ≤ 18) ∧ (b ≤ 3 → n ≤ 13) := by
  omega

theorem six_predecessors {V : Type} [DecidableEq V]
    (incoming : Finset V) (source : Fin 6 → V)
    (hDegree : incoming.card = 5) (hDistinct : Function.Injective source)
    (hIncoming : ∀ i, source i ∈ incoming) : False := by
  have hSubset : Finset.univ.image source ⊆ incoming := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact hIncoming i
  have hBound := Finset.card_le_card hSubset
  simp [Finset.card_image_of_injective _ hDistinct, hDegree] at hBound

end DirectedPacking.MatchingDigons

#print axioms DirectedPacking.MatchingDigons.order_bounds
#print axioms DirectedPacking.MatchingDigons.nonmatching_order_bounds
#print axioms DirectedPacking.MatchingDigons.six_predecessors
