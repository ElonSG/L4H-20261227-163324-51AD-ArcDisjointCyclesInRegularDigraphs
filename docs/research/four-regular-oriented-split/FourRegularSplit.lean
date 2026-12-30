import SplitLiftsPacking

namespace DirectedPacking
namespace Four

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
variable (A : V → V → Prop) [DecidableRel A]

/-- Hall failure for neighbor sets of size four gives two complete
opposite-facing shores of total size five. -/
theorem shortage_blocks_four (v : V)
    (hIn : (inNeighbors A v).card = 4)
    (hOut : (outNeighbors A v).card = 4)
    (hs : ¬ CanSplit A v) :
    ∃ S T : Finset V, S ⊆ inNeighbors A v ∧ T ⊆ outNeighbors A v ∧
      S.card + T.card = 5 ∧ (∀ a ∈ S, ∀ b ∈ T, A a b) := by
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
  have hO : Fintype.card O = 4 := (Fintype.card_coe _).trans hOut
  have hST : 5-S.card ≤ (univ \ T).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hO]
    change T.card < S.card at hS
    omega
  obtain ⟨U, hU, hUc⟩ := Finset.exists_subset_card_eq hST
  let X := S.image (fun a : I => a.val)
  let Y := U.image (fun b : O => b.val)
  have hX : X.card = S.card := card_image_of_injective _ Subtype.val_injective
  have hY : Y.card = U.card := card_image_of_injective _ Subtype.val_injective
  have hSc := card_le_univ S
  rw [Fintype.card_coe, show I.card = 4 from hIn] at hSc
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

/-- Two distinct predecessors have the center and three of its successors
as their common set of out-neighbors. -/
def LeftBlock (v : V) : Prop :=
  ∃ a b : V, a ≠ b ∧ outNeighbors A a = outNeighbors A b ∧
    v ∈ outNeighbors A a ∧ (outNeighbors A a).erase v ⊆ outNeighbors A v

private theorem reduce_shore (v : V)
    (hLoop : ∀ x, ¬ A x x)
    (hOut : ∀ a, (outNeighbors A a).card = 4)
    (S T : Finset V) (hS : S ⊆ inNeighbors A v) (hT : T ⊆ outNeighbors A v)
    (hFive : S.card + T.card = 5)
    (hST : ∀ a ∈ S, ∀ b ∈ T, A a b)
    (hSmall : S.card ≤ T.card) : LeftBlock A v := by
  have hSpos : 0 < S.card := by have := (card_le_card hT).trans_eq (hOut v); omega
  obtain ⟨a, ha⟩ := card_pos.mp hSpos
  have hTv : v ∉ T := fun h => hLoop v (mem_filter.mp (hT h)).2
  have hInside (x : V) (hx : x ∈ S) : insert v T ⊆ outNeighbors A x := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hty
    · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (hS hx)).2⟩
    · exact mem_filter.mpr ⟨mem_univ _, hST x hx y hty⟩
  have hBound := card_le_card (hInside a ha)
  rw [hOut, card_insert_of_notMem hTv] at hBound
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
  have hEq (u : V) (hu : u ∈ S) : outNeighbors A u = insert v T := by
    apply (eq_of_subset_of_card_le (hInside u hu) ?_).symm
    rw [hOut, card_insert_of_notMem hTv]
    omega
  refine ⟨x,y,hxy,(hEq x hx).trans (hEq y hy).symm, ?_, ?_⟩
  · rw [hEq x hx]
    exact mem_insert_self _ _
  · rw [hEq x hx, erase_insert hTv]
    exact hT

theorem blocked_alternatives
    (hLoop : ∀ x, ¬ A x x)
    (hOut : ∀ a, (outNeighbors A a).card = 4)
    (hIn : ∀ a, (inNeighbors A a).card = 4)
    (v : V) (hs : ¬ CanSplit A v) :
    LeftBlock A v ∨ LeftBlock (fun x y => A y x) v := by
  obtain ⟨S,T,hS,hT,hFive,hST⟩ := shortage_blocks_four A v (hIn v) (hOut v) hs
  rcases le_total S.card T.card with h | h
  · exact Or.inl (reduce_shore A v hLoop hOut S T hS hT hFive hST h)
  · exact Or.inr (reduce_shore (fun x y => A y x) v hLoop hIn T S hT hS
      (by omega) (fun b hb a ha => hST a ha b hb) h)

theorem twin_blocks_reverse (hLoop : ∀ v, ¬ A v v)
    {x y : V} (hd : x ≠ y) (ht : outNeighbors A x = outNeighbors A y)
    (h : LeftBlock (fun a b => A b a) x) : False := by
  obtain ⟨a, _, _, _, hx, hs⟩ := h
  change x ∈ inNeighbors A a at hx
  change (inNeighbors A a).erase x ⊆ inNeighbors A x at hs
  have hxa := (mem_filter.mp hx).2
  have hya : A y a := (mem_filter.mp
    (show a ∈ outNeighbors A y from ht ▸ mem_filter.mpr ⟨mem_univ _, hxa⟩)).2
  have hyx : A y x := (mem_filter.mp
    (hs (mem_erase.mpr ⟨hd.symm, mem_filter.mpr ⟨mem_univ _,hya⟩⟩))).2
  have hxx : A x x := (mem_filter.mp
    (show x ∈ outNeighbors A x from ht.symm ▸ mem_filter.mpr ⟨mem_univ _,hyx⟩)).2
  exact hLoop x hxx

private theorem no_left_blocks_if_all_blocked
    (hAsym : ∀ a b, A a b → ¬ A b a)
    (hBoth : ∀ v, LeftBlock A v ∨ LeftBlock (fun a b => A b a) v) :
    ¬ ∃ v, LeftBlock A v := by
  classical
  rintro ⟨w, hw⟩
  let B := {v : V // LeftBlock A v}
  have hChoice (v : B) : ∃ a b : V, a ≠ b ∧ outNeighbors A a = outNeighbors A b ∧
      v.val ∈ outNeighbors A a ∧ (outNeighbors A a).erase v.val ⊆ outNeighbors A v.val :=
    v.property
  choose a b hab heq hv hrest using hChoice
  have hA (v : B) : LeftBlock A (a v) :=
    (hBoth (a v)).resolve_right (twin_blocks_reverse A (fun v h => hAsym v v h h) (hab v) (heq v))
  have hB (v : B) : LeftBlock A (b v) :=
    (hBoth (b v)).resolve_right (twin_blocks_reverse A (fun v h => hAsym v v h h) (hab v).symm (heq v).symm)
  let f : B → B := fun v => ⟨a v, hA v⟩
  have hUnique (v u : B) (he : outNeighbors A (a v) = outNeighbors A (a u)) : v = u := by
    apply Subtype.ext
    by_contra hn
    have hUv := hrest v (mem_erase.mpr ⟨fun h => hn h.symm, he.symm ▸ hv u⟩)
    have hVu := hrest u (mem_erase.mpr ⟨hn, he ▸ hv v⟩)
    exact hAsym _ _ (mem_filter.mp hUv).2 (mem_filter.mp hVu).2
  have hInjective : Function.Injective f := by
    intro v u hu
    exact hUnique v u (congrArg (outNeighbors A) (congrArg Subtype.val hu))
  let x : B := ⟨w, hw⟩
  obtain ⟨y, hy⟩ := Finite.surjective_of_injective hInjective (⟨b x,hB x⟩ : B)
  have hay : a y = b x := congrArg Subtype.val hy
  have hyx : y = x := hUnique y x ((congrArg (outNeighbors A) hay).trans (heq x).symm)
  exact hab x (hyx ▸ hay)

theorem exists_split_vertex_four [Nonempty V]
    (hAsym : ∀ a b, A a b → ¬ A b a)
    (hOut : ∀ a, (outNeighbors A a).card = 4)
    (hIn : ∀ a, (inNeighbors A a).card = 4) :
    ∃ v, CanSplit A v := by
  by_contra! h
  have hLoop (x : V) : ¬ A x x := fun hx => hAsym x x hx hx
  have hBoth := fun v => blocked_alternatives A hLoop hOut hIn v (h v)
  have hNone := no_left_blocks_if_all_blocked A hAsym hBoth
  have hReverse := no_left_blocks_if_all_blocked (fun x y => A y x)
    (fun a b => hAsym b a) (fun v => (hBoth v).symm)
  let v := Classical.arbitrary V
  exact (hBoth v).elim (fun h => hNone ⟨v,h⟩) (fun h => hReverse ⟨v,h⟩)

open Classical in
/-- The split preserves the two degrees, creates no loops, and lifts
every arc-disjoint simple-cycle packing. -/
theorem split_preserves_four [Nonempty V]
    (hAsym : ∀ a b, A a b → ¬ A b a)
    (hOut : ∀ a, (outNeighbors A a).card = 4)
    (hIn : ∀ a, (inNeighbors A a).card = 4) :
    ∃ x : V, ∃ f : inNeighbors A x ≃ outNeighbors A x,
      (∀ a, ¬ splitAdj A x f a a) ∧
      (∀ a, (univ.filter (splitAdj A x f a)).card = 4) ∧
      (∀ a, (univ.filter (fun b => splitAdj A x f b a)).card = 4) ∧
      (∀ r, PacksDirectedCycles (splitAdj A x f) r → PacksDirectedCycles A r) := by
  classical
  obtain ⟨x, f, hf⟩ := exists_split_vertex_four A hAsym hOut hIn
  have hLoop (a : V) : ¬ A a a := fun ha => hAsym a a ha ha
  refine ⟨x, f, ?_, ?_, ?_, packing_lifts_of_split A x f⟩
  · rintro a (h | ⟨u, ha, hb⟩)
    · exact hLoop a.val h
    · have hin := (mem_filter.mp u.property).2
      have hout := (mem_filter.mp (f u).property).2
      rw [ha] at hin
      rw [hb] at hout
      exact hAsym _ _ hin hout
  · exact fun a => (split_out_degree A x (hLoop x) f hf a).trans (hOut a.val)
  · exact fun a => (split_in_degree A x (hLoop x) f hf a).trans (hIn a.val)

end Four
end DirectedPacking

#print axioms DirectedPacking.Four.exists_split_vertex_four
#print axioms DirectedPacking.Four.split_preserves_four
