import HallWitness

namespace DirectedPacking
namespace DegreeSix

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
variable (A : V → V → Prop) [DecidableRel A]

/-- Hall failure for neighbor sets of size six gives two complete
opposite-facing shores of total size seven. -/
theorem shortage_blocks_six (v : V)
    (hIn : (inNeighbors A v).card = 6)
    (hOut : (outNeighbors A v).card = 6)
    (hs : ¬ CanSplit A v) :
    ∃ S T : Finset V, S ⊆ inNeighbors A v ∧ T ⊆ outNeighbors A v ∧
      S.card + T.card = 7 ∧ (∀ a ∈ S, ∀ b ∈ T, A a b) := by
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
  have hO : Fintype.card O = 6 := (Fintype.card_coe _).trans hOut
  have hST : 7-S.card ≤ (univ \ T).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hO]
    change T.card < S.card at hS
    omega
  obtain ⟨U, hU, hUc⟩ := Finset.exists_subset_card_eq hST
  let X := S.image (fun a : I => a.val)
  let Y := U.image (fun b : O => b.val)
  have hX : X.card = S.card := card_image_of_injective _ Subtype.val_injective
  have hY : Y.card = U.card := card_image_of_injective _ Subtype.val_injective
  have hSc := card_le_univ S
  rw [Fintype.card_coe, show I.card = 6 from hIn] at hSc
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

/-- With four vertices per shore, any set of at most two missing
pairings leaves Hall's condition valid. -/
theorem complete_four_minus_two {X Y : Type} [Fintype X] [Fintype Y]
    (r : X → Y → Prop) [DecidableRel r]
    (hX : Fintype.card X = 4) (hY : Fintype.card Y = 4)
    (hFew : ((univ : Finset (X × Y)).filter (fun p => ¬ r p.1 p.2)).card ≤ 2) :
    ∃ f : X ≃ Y, ∀ a, r a (f a) := by
  classical
  have hHall (S : Finset X) : S.card ≤ (univ.filter (fun b => ∃ a ∈ S, r a b)).card := by
    let T := univ.filter (fun b : Y => ∃ a ∈ S, r a b)
    change S.card ≤ T.card
    by_contra! h
    let D := univ \ T
    have hD : D.card = 4-T.card := by rw [card_sdiff_of_subset (subset_univ _),card_univ,hY]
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
    have impossible (s t : ℕ) (hs : s ≤ 4) (ht : t ≤ 4) (h : t < s)
        (hBound : s*(4-t) ≤ 2) : False := by
      interval_cases s <;> interval_cases t <;> omega
    exact impossible _ _ hs ht h hBound
  obtain ⟨f,hf,hR⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp hHall
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hX.trans hY.symm⟩),hR⟩

end DegreeSix
end DirectedPacking

#print axioms DirectedPacking.DegreeSix.shortage_blocks_six
#print axioms DirectedPacking.DegreeSix.complete_four_minus_two
