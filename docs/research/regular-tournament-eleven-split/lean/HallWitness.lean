import SplitTournamentCounts

namespace DirectedPacking

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
variable (A : V → V → Prop) [DecidableRel A]

def CanSplit (v : V) : Prop :=
  ∃ f : (inNeighbors A v) ≃ (outNeighbors A v), ∀ a, ¬ A a.val (f a).val

/-- Hall failure gives two shores with all cross arcs pointing the
wrong way for a split. We may trim their total size to six. -/
theorem shortage_blocks (v : V)
    (hIn : (inNeighbors A v).card = 5)
    (hOut : (outNeighbors A v).card = 5)
    (hs : ¬ CanSplit A v) :
    ∃ S T : Finset V, S ⊆ inNeighbors A v ∧ T ⊆ outNeighbors A v ∧
      S.card + T.card = 6 ∧ (∀ a ∈ S, ∀ b ∈ T, A a b) := by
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
  have hO : Fintype.card O = 5 := (Fintype.card_coe _).trans hOut
  have hST : 6-S.card ≤ (univ \ T).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hO]
    change T.card < S.card at hS
    omega
  obtain ⟨U, hU, hUc⟩ := Finset.exists_subset_card_eq hST
  let X := S.image (fun a : I => a.val)
  let Y := U.image (fun b : O => b.val)
  have hX : X.card = S.card := card_image_of_injective _ Subtype.val_injective
  have hY : Y.card = U.card := card_image_of_injective _ Subtype.val_injective
  have hSc := card_le_univ S
  rw [Fintype.card_coe, show I.card = 5 from hIn] at hSc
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

end DirectedPacking

#print axioms DirectedPacking.shortage_blocks
