import SplitExists

namespace DirectedPacking

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
variable (A : V → V → Prop) [DecidableRel A]

def splitAdj (x : V) (f : (inNeighbors A x) ≃ (outNeighbors A x)) (a b : {z : V // z ≠ x}) : Prop :=
  A a.val b.val ∨ ∃ u : inNeighbors A x, u.val = a.val ∧ (f u).val = b.val

private theorem deleted_mem (P : Finset V) (x : V) :
    ((P.erase x).attach.image fun y : P.erase x => (⟨y.val, (mem_erase.mp y.property).1⟩ :
      {z : V // z ≠ x})) = univ.filter (fun y => y.val ∈ P) := by
  ext y
  simp only [mem_image,mem_attach,true_and,mem_filter,mem_univ]
  constructor
  · rintro ⟨p,h⟩
    have hp : p.val = y.val := congrArg Subtype.val h
    exact hp ▸ (mem_erase.mp p.property).2
  · intro h
    exact ⟨⟨y.val,mem_erase.mpr ⟨y.property,h⟩⟩,Subtype.ext rfl⟩

private theorem old_neighbors_card (P : Finset V) (x : V) :
    (univ.filter (fun y : {z : V // z ≠ x} => y.val ∈ P)).card = (P.erase x).card := by
  rw [← deleted_mem P x, card_image_of_injective,
    card_attach]
  intro p q h
  exact Subtype.ext (congrArg (fun y : {z : V // z ≠ x} => y.val) h)

omit [DecidableEq V] in
private theorem split_outNew (x : V) (hNoLoop : ¬ A x x)
    (f : (inNeighbors A x) ≃ (outNeighbors A x))
    (a : {z : V // z ≠ x}) : ∃ P : Finset {z : V // z ≠ x},
      (∀ b, b ∈ P ↔ ∃ u : inNeighbors A x, u.val = a.val ∧ (f u).val = b.val) ∧
      P.card = if A a.val x then 1 else 0 := by
  classical
  by_cases h : A a.val x
  · let u : inNeighbors A x := ⟨a.val, mem_filter.mpr ⟨mem_univ _,h⟩⟩
    have hNe : (f u).val ≠ x := by
      intro he
      have hh := (mem_filter.mp (f u).property).2
      change A x (f u).val at hh
      rw [he] at hh
      exact hNoLoop hh
    let b : {z : V // z ≠ x} := ⟨(f u).val,hNe⟩
    refine ⟨{b},?_,by simp [h]⟩
    intro q
    rw [mem_singleton]
    refine ⟨fun he => ⟨u,rfl,(congrArg Subtype.val he).symm⟩,?_⟩
    rintro ⟨v,hv,hq⟩
    have he : v = u := Subtype.ext hv
    exact Subtype.ext ((he ▸ hq).symm)
  · refine ⟨∅,?_,by simp [h]⟩
    intro b
    simp only [notMem_empty, false_iff]
    rintro ⟨u,hu,_⟩
    exact h (hu ▸ (mem_filter.mp u.property).2)

/-- Each outgoing arc lost at the split is replaced by exactly one missing arc. -/
theorem split_out_degree (x : V) (hNoLoop : ¬ A x x)
    (f : (inNeighbors A x) ≃ (outNeighbors A x)) (hf : ∀ u, ¬ A u.val (f u).val)
    (a : {z : V // z ≠ x}) [DecidableRel (splitAdj A x f)] :
    (univ.filter (splitAdj A x f a)).card = (outNeighbors A a.val).card := by
  classical
  obtain ⟨P,hMem,hCard⟩ := split_outNew A x hNoLoop f a
  let Q := univ.filter fun b : {z : V // z ≠ x} => b.val ∈ outNeighbors A a.val
  have hEq : univ.filter (splitAdj A x f a) = Q ∪ P := by
    ext b
    simp only [mem_filter,mem_univ,true_and,mem_union,Q,outNeighbors,hMem,splitAdj]
  have hDis : Disjoint Q P := by
    rw [disjoint_left]
    intro b hb hp
    obtain ⟨u,hu,hv⟩ := (hMem b).mp hp
    have he : A a.val b.val := (mem_filter.mp (mem_filter.mp hb).2).2
    rw [← hu, ← hv] at he
    exact hf u he
  rw [hEq,card_union_of_disjoint hDis,old_neighbors_card, hCard]
  by_cases hx : A a.val x
  · have hm : x ∈ outNeighbors A a.val := mem_filter.mpr ⟨mem_univ _,hx⟩
    rw [ite_eq_left hx, card_erase_of_mem hm]
    have hn := card_pos.mpr ⟨x,hm⟩
    omega
  · have hm : x ∉ outNeighbors A a.val := fun h => hx (mem_filter.mp h).2
    rw [ite_eq_right hx, erase_eq_of_notMem hm,add_zero]

theorem split_in_degree (x : V) (hNoLoop : ¬ A x x)
    (f : (inNeighbors A x) ≃ (outNeighbors A x)) (hf : ∀ u, ¬ A u.val (f u).val)
    (a : {z : V // z ≠ x}) [DecidableRel (splitAdj A x f)] :
    (univ.filter (fun b => splitAdj A x f b a)).card = (inNeighbors A a.val).card := by
  classical
  let rev (a b : V) := A b a
  let fr : (inNeighbors rev x) ≃ (outNeighbors rev x) := f.symm
  have hr : ∀ u, ¬ rev u.val (fr u).val := by
    intro u he
    let u' : outNeighbors A x := u
    apply hf (f.symm u')
    change A (f.symm u').val u'.val at he
    rw [f.apply_symm_apply u']
    exact he
  have hEq : univ.filter (fun b => splitAdj A x f b a) =
      univ.filter (splitAdj rev x fr a) := by
    ext b
    simp only [mem_filter,mem_univ,true_and]
    change (A b.val a.val ∨ (∃ u : inNeighbors A x, u.val = b.val ∧ (f u).val = a.val)) ↔
      (A b.val a.val ∨ (∃ u : outNeighbors A x, u.val = a.val ∧ (f.symm u).val = b.val))
    constructor
    · rintro (h | ⟨u,hu,hv⟩)
      · exact Or.inl h
      · exact Or.inr ⟨f u,hv,by simpa only [Equiv.symm_apply_apply] using hu⟩
    · rintro (h | ⟨u,hu,hv⟩)
      · exact Or.inl h
      · exact Or.inr ⟨f.symm u,hv,by simpa only [Equiv.apply_symm_apply] using hu⟩
  rw [hEq]
  exact split_out_degree rev x hNoLoop fr hr a

omit [DecidableEq V] in
theorem split_loopless (x : V) (hA : IsTournament A)
    (f : (inNeighbors A x) ≃ (outNeighbors A x)) (a : {z : V // z ≠ x}) :
    ¬ splitAdj A x f a a := by
  rintro (h | ⟨u,hu,hv⟩)
  · exact hA.irrefl a.val h
  · exact disjoint_left.mp (split_disjoint_neighbors A hA x) (hu ▸ u.property) (hv ▸ (f u).property)

end DirectedPacking

#print axioms DirectedPacking.split_out_degree
#print axioms DirectedPacking.split_in_degree
