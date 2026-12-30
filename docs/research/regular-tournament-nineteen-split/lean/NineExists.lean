import SquareNine
import UnbalancedNine
import FourSixRepair

namespace DirectedPacking
namespace DegreeNine

open Finset DegreeEight

variable {V : Type} [Fintype V] [DecidableEq V]
variable (A : V → V → Prop) [DecidableRel A]

omit [DecidableEq V] in
private theorem reverse_split (v : V) (h : CanSplit (fun a b => A b a) v) : CanSplit A v := by
  obtain ⟨f,hf⟩ := h
  refine ⟨f.symm,?_⟩
  intro a
  let a' : outNeighbors (fun a b => A b a) v := a
  have h := hf (f.symm a')
  change ¬ A (f (f.symm a')).val (f.symm a').val at h
  rw [f.apply_symm_apply a'] at h
  exact h

omit [Fintype V] [DecidableEq V] [DecidableRel A] in
private theorem reversed_tournament (hA : IsTournament A) :
    IsTournament (fun a b => A b a) :=
  ⟨hA.irrefl,fun a b h => hA.opposite b a h.symm⟩

private def SquareHall (v : V) : Prop :=
  ∃ S T : Finset V, S ⊆ inNeighbors A v ∧ T ⊆ outNeighbors A v ∧
    S.card = 5 ∧ T.card = 5 ∧ ∀ a ∈ S, ∀ b ∈ T, A a b

private theorem split_or_square (hA : IsTournament A)
    (hOut : ∀ a, (outNeighbors A a).card = 9)
    (hIn : ∀ a, (inNeighbors A a).card = 9) (v : V) :
    (∃ x, CanSplit A x) ∨ SquareHall A v := by
  by_cases h : CanSplit A v
  · exact Or.inl ⟨v,h⟩
  obtain ⟨S,T,hS,hT,hTen,hST⟩ := shortage_blocks_regular A 9 v (hIn v) (hOut v) h
  rcases hall_shortage_shapes_nine A hA hOut hIn v S T hS hT hTen hST with
    ⟨hSC,hTC,hSE⟩ | ⟨hSC,hTC⟩ | ⟨hSC,hTC⟩ | ⟨hSC,hTC⟩ | ⟨hSC,hTC⟩
  · exact Or.inl (unbalanced_nine_repair A hA hOut hIn v S T hS hT hSC hTC hSE hST)
  · exact Or.inl (balanced_nine_repair A hA hOut hIn v S T hS hT hSC hTC hST)
  · exact Or.inr ⟨S,T,hS,hT,hSC,hTC,hST⟩
  all_goals
    let rev (a b : V) := A b a
    have hRev : IsTournament rev := reversed_tournament A hA
    have hR (b : V) (hb : b ∈ T) (a : V) (ha : a ∈ S) : rev b a := hST a ha b hb
    have hRTen : T.card + S.card = 10 := by omega
    rcases hall_shortage_shapes_nine rev hRev hIn hOut v T S hT hS hRTen hR with
      ⟨ht,hs,hSE⟩ | ⟨ht,hs⟩ | ⟨ht,hs⟩ | ⟨ht,hs⟩ | ⟨ht,hs⟩
    · obtain ⟨x,h⟩ := unbalanced_nine_repair rev hRev hIn hOut v T S hT hS ht hs hSE hR
      exact Or.inl ⟨x,reverse_split A x h⟩
    · obtain ⟨x,h⟩ := balanced_nine_repair rev hRev hIn hOut v T S hT hS ht hs hR
      exact Or.inl ⟨x,reverse_split A x h⟩
    · omega
    · omega
    · omega

/-- A nine-regular tournament admits a missing-arc split at some vertex. -/
theorem exists_split_vertex_nine [Nonempty V] (hA : IsTournament A)
    (hOut : ∀ a, (outNeighbors A a).card = 9)
    (hIn : ∀ a, (inNeighbors A a).card = 9) :
    ∃ x, CanSplit A x := by
  let v : V := Classical.choice inferInstance
  rcases split_or_square A hA hOut hIn v with h | ⟨S,T,hS,hT,hSC,hTC,hST⟩
  · exact h
  obtain ⟨x,hx,hxDeg⟩ := five_vertex_has_degree_two A hA S hSC
  rcases split_or_square A hA hOut hIn x with h | ⟨P,Q,hP,hQ,hPC,hQC,hPQ⟩
  · exact h
  obtain ⟨_,b,hb,hbZero⟩ := square_at_inside_vertex A hA hOut hIn v S T hS hT hSC hTC
    hST x hx hxDeg P Q hP hQ hPC hQC hPQ
  let rev (a b : V) := A b a
  have hRev : IsTournament rev := reversed_tournament A hA
  have hR (b : V) (hb : b ∈ T) (a : V) (ha : a ∈ S) : rev b a := hST a ha b hb
  obtain ⟨y,hy,hyDeg⟩ := five_vertex_zero_forces_degree_three rev hRev T hTC b hb hbZero
  rcases split_or_square rev hRev hIn hOut y with ⟨z,hz⟩ | ⟨P',Q',hP',hQ',hPC',hQC',hPQ'⟩
  · exact ⟨z,reverse_split A z hz⟩
  · have hImpossible := square_at_inside_vertex rev hRev hIn hOut v T S hT hS hTC hSC
      hR y hy (le_trans (by decide : 2 ≤ 3) hyDeg) P' Q' hP' hQ' hPC' hQC' hPQ'
    omega

end DegreeNine
end DirectedPacking

#print axioms DirectedPacking.DegreeNine.exists_split_vertex_nine
