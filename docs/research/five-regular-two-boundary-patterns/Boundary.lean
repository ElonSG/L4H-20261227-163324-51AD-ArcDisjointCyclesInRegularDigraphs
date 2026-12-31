import Mathlib.Tactic

namespace DirectedPacking.FiveBoundary

set_option maxHeartbeats 1000000 in
theorem remaining_counts (r d a₁ a₂ c t₁ t₂ g₁ g₂ e₁ e₂ k₁ k₂ k₃ k₄ k₅ : ℕ)
    (hSupport : (r = 8 ∧ d = 3) ∨ (r = 9 ∧ d = 4) ∨ (r = 10 ∧ d = 5))
    (hPartition : 20 = r + a₁ + a₂ + c)
    (hTriples₁ : 2 * t₁ ≤ a₁) (hTriples₂ : 2 * t₂ ≤ a₂)
    (hg₁ : g₁ + 2 * a₁ = r + t₁) (hg₂ : g₂ + 2 * a₂ = r + t₂)
    (he₁ : e₁ + c + a₁ + t₁ = r) (he₂ : e₂ + c + a₂ + t₂ = r)
    (hA : d ≤ k₁ + g₁) (hB : d ≤ k₂ + g₂)
    (hC₁ : d ≤ k₃ + 3 * t₁ + 2 * e₁) (hC₂ : d ≤ k₃ + 3 * t₂ + 2 * e₂)
    (hAC : d ≤ k₄ + 2 * e₁) (hBC : d ≤ k₅ + 2 * e₂)
    (hPure : k₁ + k₂ + k₃ ≤ 1) (hMixed₁ : k₄ + k₂ ≤ 1) (hMixed₂ : k₅ + k₁ ≤ 1) :
    r = 10 ∧ d = 5 ∧ k₄ = 1 ∧ k₅ = 1 ∧
    ((a₁ = 2 ∧ a₂ = 2 ∧ c = 6 ∧ t₁ = 0 ∧ t₂ = 0) ∨
      (a₁ = 3 ∧ a₂ = 3 ∧ c = 4 ∧ t₁ = 1 ∧ t₂ = 1)) := by
  rcases hSupport with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

theorem schedule :
    5 * 20 - 2 * 5 - 4 * 2 = (82 : ℕ) ∧
    236 * 82 + 1319 * 9 > 1555 * 20 ∧
    236 * 74 + 1319 * 11 > 1555 * 20 ∧
    64 ≥ 20 + 33 ∧ 53 ≥ 20 + 33 ∧
    82 - 8 - 10 - 11 - 11 = (42 : ℕ) ∧
    42 ≥ 2 * 20 + 1 ∧ 5 + 2 + 4 + 4 = (15 : ℕ) := by decide

theorem first_length (g m p c h loss : ℕ)
    (hTotal : 20 = g + p) (hArcs : m = g + h + 2 * c)
    (hCrossing : 236 * c ≤ 375 * p)
    (hDeficit : 10 ≤ g + loss) (hExterior : h + c + loss ≤ 5 * p)
    (hDense : m ≥ 86) : g ≤ 7 := by omega

theorem second_length (g m p c h loss : ℕ)
    (hTotal : 20 = g + p) (hArcs : m = g + h + 2 * c)
    (hCrossing : 236 * c ≤ 375 * p)
    (hDeficit : 12 ≤ g + loss) (hExterior : h + c + loss ≤ 5 * p)
    (hDense : m ≥ 79) : g ≤ 8 := by omega

end DirectedPacking.FiveBoundary

#print axioms DirectedPacking.FiveBoundary.remaining_counts
#print axioms DirectedPacking.FiveBoundary.schedule
#print axioms DirectedPacking.FiveBoundary.first_length
#print axioms DirectedPacking.FiveBoundary.second_length
