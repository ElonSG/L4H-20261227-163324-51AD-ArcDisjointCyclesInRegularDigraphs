import NineCounts

namespace DirectedPacking
namespace DegreeNine

open Finset

/-- Hall's condition for a seven-by-seven matching with a sparse set
of forbidden pairs and two local degree constraints. -/
theorem complete_seven_minus_fourteen
    {X Y : Type} [Fintype X] [Fintype Y] (r : X → Y → Prop) [DecidableRel r]
    (hX : Fintype.card X = 7) (hY : Fintype.card Y = 7)
    (hFew : ((univ : Finset (X × Y)).filter (fun p => ¬ r p.1 p.2)).card ≤ 14)
    (hRow : ∀ a, ∃ b, r a b)
    (hPair : ∀ a a' b, a ≠ a' → ∃ b', b' ≠ b ∧ (r a b' ∨ r a' b'))
    (hColumn : ∀ b : Y, (univ.filter fun a : X => ¬ r a b).card < 6) :
    ∃ f : X ≃ Y, ∀ a, r a (f a) := by
  classical
  have hHall (S : Finset X) : S.card ≤ (univ.filter (fun b => ∃ a ∈ S, r a b)).card := by
    let T := univ.filter (fun b : Y => ∃ a ∈ S, r a b)
    change S.card ≤ T.card
    by_contra! h
    let D := univ \ T
    have hD : D.card = 7 - T.card := by rw [card_sdiff_of_subset (subset_univ _),card_univ,hY]
    have hSub : S ×ˢ D ⊆ (univ : Finset (X × Y)).filter (fun p => ¬ r p.1 p.2) := by
      intro p hp
      obtain ⟨ha,hb⟩ := mem_product.mp hp
      refine mem_filter.mpr ⟨mem_univ _,fun he => ?_⟩
      exact (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨mem_univ _,p.1,ha,he⟩)
    have hBound := (card_le_card hSub).trans hFew
    rw [card_product,hD] at hBound
    have hs := card_le_univ S
    rw [hX] at hs
    have hTpos : 0 < T.card := by
      obtain ⟨a,ha⟩ := card_pos.mp (show 0 < S.card by omega)
      obtain ⟨b,hb⟩ := hRow a
      exact card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,a,ha,hb⟩⟩
    have hSlt : S.card < 6 := by
      obtain ⟨b,hb⟩ := card_pos.mp (show 0 < D.card by omega)
      have hForbid : S ⊆ univ.filter (fun a : X => ¬ r a b) := by
        intro a ha
        have hp : (a,b) ∈ S ×ˢ D := mem_product.mpr ⟨ha,hb⟩
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (hSub hp)).2⟩
      exact (card_le_card hForbid).trans_lt (hColumn b)
    have hSge : 3 ≤ S.card := by
      by_contra! hSsmall
      have hTwo : S.card = 2 := by omega
      obtain ⟨a,ha⟩ := card_pos.mp (show 0 < S.card by omega)
      obtain ⟨a',ha'⟩ := card_pos.mp (show 0 < (S.erase a).card by rw [card_erase_of_mem ha,hTwo]; decide)
      obtain ⟨hNe,ha'⟩ := mem_erase.mp ha'
      have hOne : T.card = 1 := by omega
      obtain ⟨b,hb⟩ := card_eq_one.mp hOne
      obtain ⟨b',hb',hba | hba⟩ := hPair a a' b hNe.symm
      · exact hb' (mem_singleton.mp (hb ▸ (mem_filter.mpr ⟨mem_univ _,a,ha,hba⟩ : b' ∈ T)))
      · exact hb' (mem_singleton.mp (hb ▸ (mem_filter.mpr ⟨mem_univ _,a',ha',hba⟩ : b' ∈ T)))
    have impossible (s t : ℕ) (hlo : 3 ≤ s) (hhi : s < 6) (h : t < s)
        (hBound : s*(7-t) ≤ 14) : False := by
      interval_cases s <;> interval_cases t <;> omega
    exact impossible _ _ hSge hSlt h hBound
  obtain ⟨f,hf,hR⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp hHall
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hX.trans hY.symm⟩),hR⟩

end DegreeNine
end DirectedPacking

#print axioms DirectedPacking.DegreeNine.complete_seven_minus_fourteen
