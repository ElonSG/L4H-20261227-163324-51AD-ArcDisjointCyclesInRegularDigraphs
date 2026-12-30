import DegreeSixReduction

namespace DirectedPacking.DegreeSix

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
variable (A : V → V → Prop) [DecidableRel A]

/-- A split uses missing nonloop arcs, even when its two shores overlap. -/
def CanSplitWithoutLoops (v : V) : Prop :=
  ∃ f : inNeighbors A v ≃ outNeighbors A v, ∀ a,
    a.val ≠ (f a).val ∧ ¬ A a.val (f a).val

/-- A failed split has Hall shores of total size seven. A diagonal
entry is forbidden because it would give a loop after the split. -/
theorem shortage_blocks_with_digons (v : V)
    (hIn : (inNeighbors A v).card = 6)
    (hOut : (outNeighbors A v).card = 6)
    (hs : ¬ CanSplitWithoutLoops A v) :
    ∃ S T : Finset V, S ⊆ inNeighbors A v ∧ T ⊆ outNeighbors A v ∧
      S.card + T.card = 7 ∧ (∀ a ∈ S, ∀ b ∈ T, a = b ∨ A a b) := by
  classical
  let I := inNeighbors A v
  let O := outNeighbors A v
  let r (a : I) (b : O) := a.val ≠ b.val ∧ ¬ A a.val b.val
  have hFail : ¬ ∀ S : Finset I, S.card ≤ (univ.filter (fun b : O => ∃ a ∈ S, r a b)).card := by
    intro h
    obtain ⟨f, hf, hr⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp h
    have hEq : Fintype.card I = Fintype.card O := by
      rw [Fintype.card_coe, Fintype.card_coe]
      exact hIn.trans hOut.symm
    let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hEq⟩)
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
    by_cases he : x.val = y.val
    · exact Or.inl he
    · right
      by_contra ha
      exact (mem_sdiff.mp (hU hy)).2 (mem_filter.mpr ⟨mem_univ _, x, hx, he, ha⟩)

/-- A missing nonloop matching suffices for the known twelve-vertex
packing bound to lift through a split of a six-regular digraph. -/
theorem thirteen_regular_of_split
    (hTwelve : TwelveVertexSixRegularBound)
    (hCard : Fintype.card V = 13)
    (hLoop : ∀ v, ¬ A v v)
    (hOut : ∀ v, (univ.filter (A v)).card = 6)
    (hIn : ∀ v, (univ.filter (fun u => A u v)).card = 6)
    (hSplit : ∃ x, CanSplitWithoutLoops A x) :
    PacksDirectedCycles A ((6+1).choose 2) := by
  classical
  obtain ⟨x, f, hf⟩ := hSplit
  let W := {z : V // z ≠ x}
  have hWC : Fintype.card W = 12 := by
    rw [show Fintype.card W = Fintype.card {z : V // z ≠ x} from rfl,
      Fintype.card_subtype_compl (fun z => z=x), Fintype.card_subtype_eq, hCard]
  apply packing_lifts_of_split A x f
  apply hTwelve W (splitAdj A x f) hWC
  · rintro a (h | ⟨u, hu, hv⟩)
    · exact hLoop a.val h
    · exact (hf u).1 (hu.trans hv.symm)
  · exact fun a => (split_out_degree A x (hLoop x) f (fun u => (hf u).2) a).trans (hOut a.val)
  · exact fun a => (split_in_degree A x (hLoop x) f (fun u => (hf u).2) a).trans (hIn a.val)

end DirectedPacking.DegreeSix

#print axioms DirectedPacking.DegreeSix.shortage_blocks_with_digons
#print axioms DirectedPacking.DegreeSix.thirteen_regular_of_split
