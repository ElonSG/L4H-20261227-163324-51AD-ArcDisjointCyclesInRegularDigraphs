import UnbalancedEight
import BalancedEight

namespace DirectedPacking
namespace DegreeEight

open Finset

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

/-- Every finite eight-regular tournament has a vertex that permits a
missing-arc split. -/
theorem exists_split_vertex_eight [Nonempty V] (hA : IsTournament A)
    (hOut : ∀ a, (outNeighbors A a).card = 8)
    (hIn : ∀ a, (inNeighbors A a).card = 8) :
    ∃ x, CanSplit A x := by
  let v : V := Classical.choice inferInstance
  by_cases h : CanSplit A v
  · exact ⟨v,h⟩
  obtain ⟨S,T,hS,hT,hNine,hST⟩ := shortage_blocks_regular A 8 v (hIn v) (hOut v) h
  rcases hall_shortage_shapes_eight A hA hOut hIn v S T hS hT hNine hST with
    ⟨hSC,hTC,hSE⟩ | ⟨hSC,hTC⟩ | ⟨hSC,hTC⟩ | ⟨hSC,hTC⟩
  · exact unbalanced_eight_repair A hA hOut hIn v S T hS hT hSC hTC hSE hST
  · exact balanced_eight_repair A hA hOut hIn v S T hS hT hSC hTC hST
  all_goals
    let rev (a b : V) := A b a
    have hRev : IsTournament rev := ⟨hA.irrefl,fun a b h => hA.opposite b a h.symm⟩
    have hR (b : V) (hb : b ∈ T) (a : V) (ha : a ∈ S) : rev b a := hST a ha b hb
    have hRevNine : T.card + S.card = 9 := by omega
    rcases hall_shortage_shapes_eight rev hRev hIn hOut v T S hT hS hRevNine hR with
      ⟨ht,hs,hSE⟩ | ⟨ht,hs⟩ | ⟨ht,hs⟩ | ⟨ht,hs⟩
    · obtain ⟨x,h⟩ := unbalanced_eight_repair rev hRev hIn hOut v T S hT hS ht hs hSE hR
      exact ⟨x,reverse_split A x h⟩
    · obtain ⟨x,h⟩ := balanced_eight_repair rev hRev hIn hOut v T S hT hS ht hs hR
      exact ⟨x,reverse_split A x h⟩
    · omega
    · omega

end DegreeEight
end DirectedPacking

#print axioms DirectedPacking.DegreeEight.exists_split_vertex_eight
