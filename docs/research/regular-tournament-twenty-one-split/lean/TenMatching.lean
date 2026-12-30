import TenCounts

namespace DirectedPacking
namespace DegreeTen

open Finset

/-- Every complete rectangle occupying too many forbidden positions
gives a direct obstruction to the missing-arc matching. -/
theorem matching_or_rectangle
    {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (r : X → Y → Prop) [DecidableRel r] (n : ℕ)
    (hX : Fintype.card X = n) (hY : Fintype.card Y = n) :
    (∃ e : X ≃ Y, ∀ x, r x (e x)) ∨
      ∃ P : Finset X, ∃ Q : Finset Y, P.card + Q.card = n+1 ∧
      ∀ x ∈ P, ∀ y ∈ Q, ¬ r x y := by
  classical
  let condition := ∀ P : Finset X, P.card ≤ (univ.filter fun y : Y => ∃ x ∈ P, r x y).card
  by_cases h : condition
  · obtain ⟨f,hf,hr⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp h
    exact Or.inl ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf,hX.trans hY.symm⟩),hr⟩
  · right
    unfold condition at h
    push Not at h
    obtain ⟨P,hP⟩ := h
    let allowed := univ.filter fun y : Y => ∃ x ∈ P, r x y
    have hEnough : n+1-P.card ≤ (univ \ allowed).card := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,hY]
      change allowed.card < P.card at hP
      omega
    obtain ⟨Q,hQ,hQC⟩ := exists_subset_card_eq hEnough
    have hp := card_le_univ P
    rw [hX] at hp
    refine ⟨P,Q,by omega,?_⟩
    intro x hx y hy hxy
    exact (mem_sdiff.mp (hQ hy)).2 (mem_filter.mpr ⟨mem_univ _,x,hx,hxy⟩)

/-- A size-controlled obstruction can be chosen directly in physical
vertex labels. -/
theorem matching_or_arc_rectangle
    {V : Type} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) [DecidableRel A] (S T : Finset V)
    (n : ℕ) (hS : S.card = n) (hT : T.card = n) :
    (∃ e : S ≃ T, ∀ x, ¬ A x.val (e x).val) ∨
      ∃ P Q : Finset V, P ⊆ S ∧ Q ⊆ T ∧ P.card+Q.card=n+1 ∧
        ∀ a ∈ P, ∀ b ∈ Q, A a b := by
  classical
  rcases matching_or_rectangle (fun a : S => fun b : T => ¬ A a.val b.val) n
      ((Fintype.card_coe _).trans hS) ((Fintype.card_coe _).trans hT) with h | ⟨P,Q,hC,h⟩
  · exact Or.inl h
  · refine Or.inr ⟨P.image Subtype.val,Q.image Subtype.val,?_,?_,?_,?_⟩
    · intro a ha
      obtain ⟨p,_,rfl⟩ := mem_image.mp ha
      exact p.property
    · intro a ha
      obtain ⟨q,_,rfl⟩ := mem_image.mp ha
      exact q.property
    · rw [card_image_of_injective _ Subtype.val_injective,card_image_of_injective _ Subtype.val_injective,hC]
    · intro a ha b hb
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
      exact not_not.mp (h p hp q hq)

/-- A bound on all forbidden arcs from J to T also bounds every
complete rectangle contained in them. -/
theorem rectangle_card_bound
    {V : Type} [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
    (J T P Q : Finset V) (hP : P ⊆ J) (hQ : Q ⊆ T)
    (h : ∀ a ∈ P, ∀ b ∈ Q, A a b) :
    P.card*Q.card ≤ ((univ : Finset (J × T)).filter (fun p => A p.1.val p.2.val)).card := by
  let e : P × Q ↪ J × T := ⟨fun p => (⟨p.1.val,hP p.1.property⟩,⟨p.2.val,hQ p.2.property⟩),by
    intro a b he
    apply Prod.ext
    · exact Subtype.ext (congrArg (fun p : J × T => p.1.val) he)
    · exact Subtype.ext (congrArg (fun p : J × T => p.2.val) he)⟩
  have hSub : univ.map e ⊆ (univ : Finset (J × T)).filter (fun p => A p.1.val p.2.val) := by
    intro a ha
    obtain ⟨p,_,rfl⟩ := mem_map.mp ha
    exact mem_filter.mpr ⟨mem_univ _,h p.1.val p.1.property p.2.val p.2.property⟩
  have hc := card_le_card hSub
  rw [card_map,card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_coe] at hc
  exact hc

theorem physical_forbidden_count
    {V : Type} [DecidableEq V] (A : V → V → Prop) [DecidableRel A] (J T : Finset V) :
    ((J ×ˢ T).filter (fun p => A p.1 p.2)).card =
      ((univ : Finset (J × T)).filter (fun p => A p.1.val p.2.val)).card := by
  let e : J × T ↪ V × V := ⟨fun p => (p.1.val,p.2.val),by
    intro a b he
    apply Prod.ext
    · exact Subtype.ext (congrArg (fun p : V × V => p.1) he)
    · exact Subtype.ext (congrArg (fun p : V × V => p.2) he)⟩
  have hMap : ((univ : Finset (J × T)).filter (fun p => A p.1.val p.2.val)).map e =
      (J ×ˢ T).filter (fun p => A p.1 p.2) := by
    ext p
    constructor
    · intro hp
      obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨q.1.property,q.2.property⟩,(mem_filter.mp hq).2⟩
    · intro hp
      obtain ⟨hJ,hT⟩ := mem_product.mp (mem_filter.mp hp).1
      exact mem_map.mpr ⟨(⟨p.1,hJ⟩,⟨p.2,hT⟩),mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩,rfl⟩
  rw [← hMap,card_map]

theorem forbidden_rectangle_subset
    {V : Type} [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
    (J T P Q : Finset V) (hP : P ⊆ J) (hQ : Q ⊆ T)
    (h : ∀ a ∈ P, ∀ b ∈ Q, A a b) :
    P ×ˢ Q ⊆ (J ×ˢ T).filter (fun p => A p.1 p.2) := by
  intro p hp
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hP ha,hQ hb⟩,h p.1 ha p.2 hb⟩

theorem rectangle_intersection_card {V : Type} [DecidableEq V] (P Q R S : Finset V) :
    ((P ×ˢ Q) ∩ (R ×ˢ S)).card = (P ∩ R).card*(Q ∩ S).card := by
  rw [show (P ×ˢ Q) ∩ (R ×ˢ S) = (P ∩ R) ×ˢ (Q ∩ S) by
    ext p
    simp only [mem_inter,mem_product]
    tauto,card_product]

end DegreeTen
end DirectedPacking

#print axioms DirectedPacking.DegreeTen.matching_or_arc_rectangle
