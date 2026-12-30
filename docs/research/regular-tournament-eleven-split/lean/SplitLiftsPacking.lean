import SplitDegrees
import ClosedEdgeCycle

namespace DirectedPacking

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
variable (A : V → V → Prop) [DecidableRel A]

private def expandedEdges (x : V) (f : inNeighbors A x ≃ outNeighbors A x)
    (E : {z : V // z ≠ x} → {z : V // z ≠ x} → Prop) (a b : V) : Prop :=
  (∃ u v, E u v ∧ A u.val v.val ∧ a = u.val ∧ b = v.val) ∨
  (∃ u : inNeighbors A x, ∃ (hu : u.val ≠ x) (hv : (f u).val ≠ x),
    E ⟨u.val,hu⟩ ⟨(f u).val,hv⟩ ∧
      ((a = u.val ∧ b = x) ∨ (a = x ∧ b = (f u).val)))

omit [DecidableEq V] in
private theorem expansion_keeps_arc (x : V) (f : inNeighbors A x ≃ outNeighbors A x)
    (E : {z : V // z ≠ x} → {z : V // z ≠ x} → Prop) (a b : V)
    (hE : expandedEdges A x f E a b) : A a b := by
  rcases hE with ⟨u,v,_,h,rfl,rfl⟩ | ⟨u,_,_,_,h|h⟩
  · exact h
  · rw [h.1,h.2]
    exact (mem_filter.mp u.property).2
  · rw [h.1,h.2]
    exact (mem_filter.mp (f u).property).2

omit [DecidableEq V] in
private theorem expanded_starts_at {x : V} (f : inNeighbors A x ≃ outNeighbors A x)
    (E : {z : V // z ≠ x} → {z : V // z ≠ x} → Prop)
    (hSplit : ∀ a b, E a b → splitAdj A x f a b)
    (a b : {z : V // z ≠ x}) (hE : E a b) : ∃ q, expandedEdges A x f E a.val q := by
  rcases hSplit a b hE with h | ⟨u,hu,hv⟩
  · exact ⟨b.val, Or.inl ⟨a,b,hE,h,rfl,rfl⟩⟩
  · have hu' : u.val ≠ x := hu.symm ▸ a.property
    have hv' : (f u).val ≠ x := hv.symm ▸ b.property
    have ha : (⟨u.val,hu'⟩ : {z : V // z ≠ x}) = a := Subtype.ext hu
    have hb : (⟨(f u).val,hv'⟩ : {z : V // z ≠ x}) = b := Subtype.ext hv
    refine ⟨x,Or.inr ⟨u,hu',hv',?_,Or.inl ⟨hu.symm,rfl⟩⟩⟩
    simpa only [ha,hb] using hE

omit [DecidableEq V] in
private theorem expanded_has_continuation {x : V} (f : inNeighbors A x ≃ outNeighbors A x)
    (E : {z : V // z ≠ x} → {z : V // z ≠ x} → Prop)
    (hSplit : ∀ a b, E a b → splitAdj A x f a b)
    (hMore : ∀ a b, E a b → ∃ c, E b c) :
    ∀ a b, expandedEdges A x f E a b → ∃ c, expandedEdges A x f E b c := by
  intro a b h
  rcases h with ⟨u,v,he,_,_,hb⟩ | ⟨u,hu,hv,he,h | h⟩
  · subst b
    obtain ⟨w,hw⟩ := hMore u v he
    exact expanded_starts_at A f E hSplit v w hw
  · exact ⟨(f u).val,Or.inr ⟨u,hu,hv,he,Or.inr ⟨h.2,rfl⟩⟩⟩
  · rw [h.2]
    obtain ⟨w,hw⟩ := hMore _ _ he
    exact expanded_starts_at A f E hSplit _ w hw

omit [DecidableEq V] in
private theorem expanded_disjoint {x : V} (f : inNeighbors A x ≃ outNeighbors A x)
    (E F : {z : V // z ≠ x} → {z : V // z ≠ x} → Prop)
    (hDis : ∀ a b, E a b → ¬ F a b) :
    ∀ a b, expandedEdges A x f E a b → ¬ expandedEdges A x f F a b := by
  intro a b he hf
  rcases he with ⟨u,v,hE,_,ha,hb⟩ | ⟨u,hu,hv,hE,h | h⟩
  · rcases hf with ⟨p,q,hF,_,hpa,hqb⟩ | ⟨p,hp,hq,_,h | h⟩
    · have h1 : u = p := Subtype.ext (ha.symm.trans hpa)
      have h2 : v = q := Subtype.ext (hb.symm.trans hqb)
      exact hDis u v hE (h1.symm ▸ h2.symm ▸ hF)
    · exact v.property (hb.symm.trans h.2)
    · exact u.property (ha.symm.trans h.1)
  · rcases hf with ⟨p,q,_,_,hpa,hqb⟩ | ⟨p,hp,hq,hF,hh | hh⟩
    · exact q.property (hqb.symm.trans h.2)
    · have he : u = p := Subtype.ext (h.1.symm.trans hh.1)
      subst p
      exact hDis _ _ hE hF
    · exact hu (h.1.symm.trans hh.1)
  · rcases hf with ⟨p,q,_,_,hpa,hqb⟩ | ⟨p,hp,hq,hF,hh | hh⟩
    · exact p.property (hpa.symm.trans h.1)
    · exact hv (h.2.symm.trans hh.2)
    · have he : u = p := f.injective (Subtype.ext (h.2.symm.trans hh.2))
      subst p
      exact hDis _ _ hE hF

omit [DecidableEq V] in
/-- Arc-disjoint cycles in the split graph lift to arc-disjoint simple cycles
in the original graph. Multiple passages through the split vertex are allowed
in the intermediate support. -/
theorem packing_lifts_of_split (x : V) (f : inNeighbors A x ≃ outNeighbors A x)
    (r : ℕ) (hPack : PacksDirectedCycles (splitAdj A x f) r) :
    PacksDirectedCycles A r := by
  classical
  obtain ⟨m,c,hc,hDis⟩ := hPack
  let E (i : Fin r) (a b : {z : V // z ≠ x}) : Prop :=
    (a,b) ∈ Set.range (fun j => (c i j,c i (finRotate (m i) j)))
  have hSplit (i : Fin r) (a b : {z : V // z ≠ x}) (h : E i a b) : splitAdj A x f a b := by
    obtain ⟨j,hj⟩ := h
    rcases Prod.mk.inj hj with ⟨ha,hb⟩
    exact ha ▸ hb ▸ (hc i).2.2 j
  have hMore (i : Fin r) (a b : {z : V // z ≠ x}) (h : E i a b) : ∃ q, E i b q := by
    obtain ⟨j,hj⟩ := h
    have hb := (Prod.mk.inj hj).2
    exact ⟨c i (finRotate (m i) (finRotate (m i) j)), finRotate (m i) j, Prod.ext hb rfl⟩
  have hSome (i : Fin r) : ∃ a b, expandedEdges A x f (E i) a b := by
    let j : Fin (m i) := ⟨0,(hc i).1⟩
    exact ⟨(c i j).val,expanded_starts_at A f (E i) (hSplit i) _ _ ⟨j,rfl⟩⟩
  have hCycle (i : Fin r) :=
    cycle_of_out_on_targets (expandedEdges A x f (E i)) (hSome i)
      (expanded_has_continuation A f (E i) (hSplit i) (hMore i))
  choose n d hd using hCycle
  refine ⟨n,d,fun i => ⟨(hd i).1,(hd i).2.1,fun j =>
    expansion_keeps_arc A x f (E i) _ _ ((hd i).2.2 j)⟩,?_⟩
  intro i j hij
  rw [Set.disjoint_left]
  intro e hi hj
  obtain ⟨a,ha⟩ := hi
  obtain ⟨b,hb⟩ := hj
  have hEF (u v : {z : V // z ≠ x}) (hu : E i u v) : ¬ E j u v :=
    fun hv => Set.disjoint_left.mp (hDis i j hij) hu hv
  apply expanded_disjoint A f (E i) (E j) hEF e.1 e.2
  · have eq := Prod.mk.inj ha
    exact eq.1 ▸ eq.2 ▸ (hd i).2.2 a
  · have eq := Prod.mk.inj hb
    exact eq.1 ▸ eq.2 ▸ (hd j).2.2 b

end DirectedPacking

#print axioms DirectedPacking.packing_lifts_of_split
