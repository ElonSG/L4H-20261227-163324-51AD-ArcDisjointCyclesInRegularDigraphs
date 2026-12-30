import Mathlib.Tactic
import TargetCycles

namespace DirectedPacking.FiveNearEquality

/-- The number of endpoints missing a path in each of the three classes is
bounded by the loss on the left. Either orientation gives a usable bound
for the balanced paths, so it is enough for one orientation to have loss six. -/
theorem matching_loss (a₁ a₂ c t₁ t₂ g₁ g₂ e₁ e₂ : ℕ)
    (hPartition : 24 = 10 + a₁ + a₂ + c)
    (hg₁ : g₁ + 2 * a₁ = 10 + t₁) (hg₂ : g₂ + 2 * a₂ = 10 + t₂)
    (he₁ : e₁ + c + a₁ + t₁ = 10) (he₂ : e₂ + c + a₂ + t₂ = 10) :
    g₁ + g₂ + (g₁ + 3 * t₁ + 2 * e₁) ≤ 6 ∨
      g₁ + g₂ + (g₂ + 3 * t₂ + 2 * e₂) ≤ 6 := by
  omega

theorem nonmatching_counts (r a₁ a₂ c t₁ t₂ : ℕ)
    (hPartition : 24 = r + a₁ + a₂ + c)
    (hSupport : r ≤ 9) (hOldBound : 3 * 24 ≤ 8 * r)
    (hFirst : 3 * a₁ ≤ 2 * r) (hSecond : 3 * a₂ ≤ 2 * r)
    (hBudget₁ : c + a₁ ≤ r) (hBudget₂ : c + a₂ ≤ r)
    (hGroups₁ : 2 * a₁ ≤ r + t₁) (hGroups₂ : 2 * a₂ ≤ r + t₂)
    (hTriple₁ : 2 * t₁ ≤ a₁) (hTriple₂ : 2 * t₂ ≤ a₂) :
    r = 9 ∧ a₁ = 6 ∧ a₂ = 6 ∧ c = 3 ∧ t₁ = 3 ∧ t₂ = 3 := by
  omega

theorem residual (cycles : ℕ) (h : cycles = 9) : 2 * 5 + 4 * cycles < 5 * 24 := by
  omega

theorem surviving_slots (usable : Fin 5 → Bool → Fin 3 → Prop) [∀ d s i, Decidable (usable d s i)]
    (hLoss : (Finset.univ.filter (fun j : Fin 5 × Bool × Fin 3 =>
      ¬ usable j.1 j.2.1 j.2.2)).card ≤ 6) :
    9 ≤ (Finset.univ.filter (fun j : Fin 5 × Fin 3 =>
      usable j.1 false j.2 ∧ usable j.1 true j.2)).card := by
  classical
  let good (j : Fin 5 × Fin 3) := usable j.1 false j.2 ∧ usable j.1 true j.2
  let failed := Finset.univ.filter (fun j : Fin 5 × Bool × Fin 3 =>
    ¬ usable j.1 j.2.1 j.2.2)
  let project (j : Fin 5 × Bool × Fin 3) := (j.1, j.2.2)
  have hSubset : (Finset.univ.filter (fun j => ¬ good j)) ⊆ failed.image project := by
    intro j hj
    have hMissing := (Finset.mem_filter.mp hj).2
    by_cases hFirst : usable j.1 false j.2
    · exact Finset.mem_image.mpr ⟨(j.1, true, j.2),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hMissing ⟨hFirst, h⟩⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨(j.1, false, j.2),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFirst⟩, rfl⟩
  have hBad := (Finset.card_le_card hSubset).trans Finset.card_image_le
  have hTotal := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 5 × Fin 3))) good
  norm_num [Fintype.card_prod] at hTotal
  change failed.card ≤ 6 at hLoss
  change 9 ≤ (Finset.univ.filter good).card
  omega

end DirectedPacking.FiveNearEquality

#print axioms DirectedPacking.FiveNearEquality.matching_loss
#print axioms DirectedPacking.FiveNearEquality.nonmatching_counts
#print axioms DirectedPacking.FiveNearEquality.residual
#print axioms DirectedPacking.FiveNearEquality.surviving_slots
