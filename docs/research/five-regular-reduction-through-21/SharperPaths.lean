import Mathlib.Tactic

namespace DirectedPacking.FiveSharperPaths

/-- Compare the least possible count in each of the three classes.
The balanced class can use either orientation for its loss bound. -/
theorem enough_cycles (n r d a₁ a₂ c t₁ t₂ g₁ g₂ e₁ e₂ k₁ k₂ k₃ : ℕ)
    (hn : (n = 22 ∧ ((r = 9 ∧ d = 4) ∨ (r = 10 ∧ d = 5))) ∨
      ((n = 18 ∨ n = 19) ∧ r = 8 ∧ d = 4))
    (hPartition : n = r + a₁ + a₂ + c)
    (hg₁ : g₁ + 2 * a₁ = r + t₁) (hg₂ : g₂ + 2 * a₂ = r + t₂)
    (he₁ : e₁ + c + a₁ + t₁ = r) (he₂ : e₂ + c + a₂ + t₂ = r)
    (hA : d ≤ k₁ + g₁) (hB : d ≤ k₂ + g₂)
    (hC₁ : d ≤ k₃ + (3 * t₁ + 2 * e₁)) (hC₂ : d ≤ k₃ + (3 * t₂ + 2 * e₂)) :
    (n = 22 → 2 ≤ k₁ + k₂ + k₃) ∧
    (n = 18 → 3 ≤ k₁ + k₂ + k₃) ∧
    (n = 19 → 4 ≤ k₁ + k₂ + k₃) := by omega

theorem endpoint_path {V : Type} [DecidableEq V] (outgoing D S T : Finset V)
    (p' s t : V) (hCard : outgoing.card = 5)
    (hS : S.card = 3) (hT : T.card = 3)
    (hSubS : S ⊆ outgoing) (hSubT : T ⊆ outgoing)
    (hpD : p' ∈ D) (hp : p' ∈ outgoing)
    (hs : s ∈ outgoing) (ht : t ∈ outgoing)
    (hsD : s ∉ D) (htD : t ∉ D) (hDistinct : s ≠ t)
    (hsS : s ∉ S) (htT : t ∉ T) (hNoDigon : ¬ (t ∈ S ∧ s ∈ T)) :
    p' ∈ S ∨ p' ∈ T := by
  by_contra! h
  let R := outgoing.erase p'
  have hR : R.card = 4 := by simp [R, hp, hCard]
  have hRS : S ⊆ R := fun x hx =>
    Finset.mem_erase.mpr ⟨fun hh => h.1 (hh ▸ hx), hSubS hx⟩
  have hRT : T ⊆ R := fun x hx =>
    Finset.mem_erase.mpr ⟨fun hh => h.2 (hh ▸ hx), hSubT hx⟩
  have hsR : s ∈ R := Finset.mem_erase.mpr ⟨fun hh => hsD (hh ▸ hpD), hs⟩
  have htR : t ∈ R := Finset.mem_erase.mpr ⟨fun hh => htD (hh ▸ hpD), ht⟩
  have hSetS : S = R.erase s :=
    Finset.eq_of_subset_of_card_le
      (fun x hx => Finset.mem_erase.mpr ⟨fun hh => hsS (hh ▸ hx), hRS hx⟩) (by simp [hS, hR, hsR])
  have hSetT : T = R.erase t :=
    Finset.eq_of_subset_of_card_le
      (fun x hx => Finset.mem_erase.mpr ⟨fun hh => htT (hh ▸ hx), hRT hx⟩) (by simp [hT, hR, htR])
  exact hNoDigon ⟨hSetS ▸ Finset.mem_erase.mpr ⟨Ne.symm hDistinct, htR⟩,
    hSetT ▸ Finset.mem_erase.mpr ⟨hDistinct, hsR⟩⟩

theorem schedule_22 :
    5 * 22 - 2 * 5 - 4 * 2 = (92 : ℕ) ∧
    236 * 92 + 1319 * 10 > 1555 * 22 ∧
    236 * 83 + 1319 * 12 > 1555 * 22 ∧
    72 ≥ 22 + 38 ∧ 60 ≥ 22 + 38 ∧
    92 - 9 - 11 - 12 - 12 = (48 : ℕ) ∧
    48 ≥ 2 * 22 + 1 ∧ 5 + 2 + 4 + 4 = (15 : ℕ) := by decide

theorem schedule_19 :
    5 * 19 - 2 * 4 - 4 * 4 = (71 : ℕ) ∧
    71 ≥ 67 ∧ 65 ≥ 19 + 33 ∧ 55 ≥ 19 + 33 ∧
    71 - 6 - 10 - 10 = (45 : ℕ) ∧
    45 ≥ 2 * 19 + 1 ∧ 4 + 4 + 3 + 4 = (15 : ℕ) := by decide

theorem schedule_18 :
    5 * 18 - 2 * 4 - 4 * 3 = (70 : ℕ) ∧
    65 ≥ 56 ∧ 56 ≥ 56 ∧ 47 ≥ 47 ∧
    70 - 5 - 9 - 9 - 10 = (37 : ℕ) ∧
    37 ≥ 2 * 18 + 1 ∧ 4 + 3 + 4 + 4 = (15 : ℕ) := by decide

end DirectedPacking.FiveSharperPaths

#print axioms DirectedPacking.FiveSharperPaths.enough_cycles
#print axioms DirectedPacking.FiveSharperPaths.endpoint_path
#print axioms DirectedPacking.FiveSharperPaths.schedule_22
#print axioms DirectedPacking.FiveSharperPaths.schedule_19
#print axioms DirectedPacking.FiveSharperPaths.schedule_18
