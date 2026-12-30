import Mathlib.Tactic

namespace DirectedPacking

open Finset

theorem at_most_two_centers_for_ordered_endpoints
    {V : Type} [DecidableEq V] (arc : V → V → Prop)
    (A B centers : Finset V) (hA : A.card = 4) (hB : B.card = 4)
    (hCenters : centers ⊆ A ∩ B)
    (hNoLoop : ∀ v, ¬ arc v v)
    (hOriented : ∀ u ∈ centers, ∀ v ∈ centers, arc u v → ¬ arc v u)
    (hShore : ∀ c ∈ centers, ∃ S T : Finset V,
      S.card = 2 ∧ T.card = 2 ∧ S ⊆ B ∧ T ⊆ A ∧
      c ∉ S ∧ c ∉ T ∧ Disjoint S T ∧
      (∀ s ∈ S, arc s c) ∧ (∀ t ∈ T, arc c t) ∧
      (∀ s ∈ S, ∀ t ∈ T, arc s t)) :
    centers.card ≤ 2 := by
  by_contra! hLarge
  have hSize : (A ∩ B).card ≤ 4 := by
    calc
      _ ≤ A.card := card_le_card (inter_subset_left)
      _ = 4 := hA
  have hXLarge : 3 ≤ (A ∩ B).card := le_trans (by omega) (card_le_card hCenters)
  obtain ⟨c, hc⟩ := card_pos.mp (by omega : 0 < centers.card)
  obtain ⟨S, T, hS, hT, hSB, hTA, hcS, hcT, hST, hSc, hcT', hST'⟩ := hShore c hc
  have hXThree : (A ∩ B).card = 3 := by
    by_contra h
    have hFour : (A ∩ B).card = 4 := by omega
    have hXA : A ∩ B = A :=
      eq_of_subset_of_card_le inter_subset_left (by omega)
    have hXB : A ∩ B = B :=
      eq_of_subset_of_card_le inter_subset_right (by omega)
    have hInside : insert c (S ∪ T) ⊆ A ∩ B := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hCenters hc
      rcases mem_union.mp hx with hs | ht
      · rw [hXB]
        exact hSB hs
      · rw [hXA]
        exact hTA ht
    have hCard := card_le_card hInside
    rw [card_insert_of_notMem (by simpa only [mem_union, not_or] using And.intro hcS hcT),
      card_union_of_disjoint hST] at hCard
    omega
  have hEq : centers = A ∩ B := eq_of_subset_of_card_le hCenters (by omega)
  have choose_left (P : Finset V) (hP : P.card = 2) (hPB : P ⊆ B) : ∃ p ∈ P, p ∈ A ∩ B := by
    by_contra! hn
    have hD : Disjoint P (A ∩ B) := disjoint_left.mpr hn
    have hSub : P ∪ (A ∩ B) ⊆ B := union_subset hPB inter_subset_right
    have hCard := card_le_card hSub
    rw [card_union_of_disjoint hD] at hCard
    omega
  have choose_right (P : Finset V) (hP : P.card = 2) (hPA : P ⊆ A) : ∃ p ∈ P, p ∈ A ∩ B := by
    by_contra! hn
    have hD : Disjoint P (A ∩ B) := disjoint_left.mpr hn
    have hSub : P ∪ (A ∩ B) ⊆ A := union_subset hPA inter_subset_left
    have hCard := card_le_card hSub
    rw [card_union_of_disjoint hD] at hCard
    omega
  obtain ⟨s, hs, hsX⟩ := choose_left S hS hSB
  obtain ⟨t, ht, htX⟩ := choose_right T hT hTA
  have hcX := hCenters hc
  have hst : s ≠ t := fun h => disjoint_left.mp hST hs (h ▸ ht)
  have hcs : c ≠ s := fun h => hcS (h ▸ hs)
  have hct : c ≠ t := fun h => hcT (h ▸ ht)
  have hAll : ({s, c, t} : Finset V) = A ∩ B := by
    apply eq_of_subset_of_card_le
    · intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact hsX
      · exact hcX
      · exact htX
    · rw [card_insert_of_notMem (by simp [Ne.symm hcs, hst]),
          card_insert_of_notMem (by simp [hct]), card_singleton]
      omega
  have hsCenter : s ∈ centers := hEq ▸ hsX
  have htCenter : t ∈ centers := hEq ▸ htX
  obtain ⟨S', T', hS', _, hS'B, _, _, _, _, hS's, _, _⟩ := hShore s hsCenter
  obtain ⟨p, hp, hpX⟩ := choose_left S' hS' hS'B
  have hpArc := hS's p hp
  rw [← hAll] at hpX
  simp only [mem_insert, mem_singleton] at hpX
  rcases hpX with hps | hpc | hpt
  · rw [hps] at hpArc
    exact hNoLoop s hpArc
  · rw [hpc] at hpArc
    exact hOriented s hsCenter c hc (hSc s hs) hpArc
  · rw [hpt] at hpArc
    exact hOriented s hsCenter t htCenter (hST' s hs t ht) hpArc

end DirectedPacking

#print axioms DirectedPacking.at_most_two_centers_for_ordered_endpoints
