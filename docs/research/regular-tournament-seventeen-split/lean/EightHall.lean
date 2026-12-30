import HallWitness

namespace DirectedPacking
namespace DegreeEight

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
variable (A : V → V → Prop) [DecidableRel A]

/-- Hall failure for neighbor sets of equal size gives two complete
opposite-facing shores whose total exceeds the degree by one. -/
theorem shortage_blocks_regular (degree : ℕ) (v : V)
    (hIn : (inNeighbors A v).card = degree)
    (hOut : (outNeighbors A v).card = degree)
    (hs : ¬ CanSplit A v) :
    ∃ S T : Finset V, S ⊆ inNeighbors A v ∧ T ⊆ outNeighbors A v ∧
      S.card + T.card = degree + 1 ∧ (∀ a ∈ S, ∀ b ∈ T, A a b) := by
  classical
  let I := inNeighbors A v
  let O := outNeighbors A v
  let r (a : I) (b : O) := ¬ A a.val b.val
  have hFail : ¬ ∀ S : Finset I, S.card ≤ (univ.filter (fun b : O => ∃ a ∈ S, r a b)).card := by
    intro h
    obtain ⟨f, hf, hr⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp h
    have heq : Fintype.card I = Fintype.card O := by
      rw [Fintype.card_coe, Fintype.card_coe]
      exact hIn.trans hOut.symm
    let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, heq⟩)
    exact hs ⟨e, hr⟩
  push Not at hFail
  obtain ⟨S, hS⟩ := hFail
  let T := univ.filter (fun b : O => ∃ a ∈ S, r a b)
  have hO : Fintype.card O = degree := (Fintype.card_coe _).trans hOut
  have hST : degree+1-S.card ≤ (univ \ T).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hO]
    change T.card < S.card at hS
    omega
  obtain ⟨U, hU, hUc⟩ := Finset.exists_subset_card_eq hST
  let X := S.image (fun a : I => a.val)
  let Y := U.image (fun b : O => b.val)
  have hX : X.card = S.card := card_image_of_injective _ Subtype.val_injective
  have hY : Y.card = U.card := card_image_of_injective _ Subtype.val_injective
  have hSc := card_le_univ S
  rw [Fintype.card_coe, show I.card = degree from hIn] at hSc
  refine ⟨X, Y, ?_, ?_, by omega, ?_⟩
  · intro a ha
    obtain ⟨x, _, rfl⟩ := mem_image.mp ha
    exact x.property
  · intro b hb
    obtain ⟨y, _, rfl⟩ := mem_image.mp hb
    exact y.property
  · intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    by_contra h
    exact (mem_sdiff.mp (hU hy)).2 (mem_filter.mpr ⟨mem_univ _, x, hx, h⟩)

/-- The six-by-six leftover pairing survives at most nine forbidden
pairs if neither side has a vertex with no allowed partner. -/
theorem complete_six_minus_nine
    {X Y : Type} [Fintype X] [Fintype Y] (r : X → Y → Prop) [DecidableRel r]
    (hX : Fintype.card X = 6) (hY : Fintype.card Y = 6)
    (hFew : ((univ : Finset (X × Y)).filter (fun p => ¬ r p.1 p.2)).card ≤ 9)
    (hRow : ∀ a, ∃ b, r a b) (hColumn : ∀ b, ∃ a, r a b) :
    ∃ f : X ≃ Y, ∀ a, r a (f a) := by
  classical
  have hHall (S : Finset X) : S.card ≤ (univ.filter (fun b => ∃ a ∈ S, r a b)).card := by
    let T := univ.filter (fun b : Y => ∃ a ∈ S, r a b)
    change S.card ≤ T.card
    by_contra! h
    let D := univ \ T
    have hD : D.card = 6-T.card := by rw [card_sdiff_of_subset (subset_univ _),card_univ,hY]
    have hSub : S ×ˢ D ⊆ (univ : Finset (X × Y)).filter (fun p => ¬ r p.1 p.2) := by
      intro p hp
      obtain ⟨ha,hb⟩ := mem_product.mp hp
      refine mem_filter.mpr ⟨mem_univ p,fun he => ?_⟩
      exact (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨mem_univ _,p.1,ha,he⟩)
    have hBound := (card_le_card hSub).trans hFew
    rw [card_product,hD] at hBound
    have hs := card_le_univ S
    rw [hX] at hs
    have ht := card_le_univ T
    rw [hY] at ht
    have hTpos : 0 < T.card := by
      obtain ⟨a,ha⟩ := card_pos.mp (show 0 < S.card by omega)
      obtain ⟨b,hb⟩ := hRow a
      exact card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,a,ha,hb⟩⟩
    have hSlt : S.card < 6 := by
      by_contra! hEq
      have he : S = univ := eq_of_subset_of_card_le (subset_univ _) (by simpa only [card_univ,hX])
      have hn : T = univ := by
        apply eq_univ_of_forall
        intro b
        obtain ⟨a,ha⟩ := hColumn b
        exact mem_filter.mpr ⟨mem_univ _,a,he.symm ▸ mem_univ a,ha⟩
      rw [hn,card_univ,hY] at h
      omega
    have impossible (s t : ℕ) (hs : s < 6) (ht : t ≤ 6) (hp : 0 < t) (h : t < s)
        (hBound : s*(6-t) ≤ 9) : False := by
      interval_cases s <;> interval_cases t <;> omega
    exact impossible _ _ hSlt ht hTpos h hBound
  obtain ⟨f,hf,hR⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp hHall
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hX.trans hY.symm⟩),hR⟩

end DegreeEight
end DirectedPacking

#print axioms DirectedPacking.DegreeEight.complete_six_minus_nine
#print axioms DirectedPacking.DegreeEight.shortage_blocks_regular
