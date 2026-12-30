import UnbalancedSeven
import BalancedSeven

namespace DirectedPacking
namespace DegreeSeven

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

/-- Every finite seven-regular tournament has a vertex that permits a
missing-arc split. -/
theorem exists_split_vertex_seven [Nonempty V] (hA : IsTournament A)
    (hOut : ∀ a, (outNeighbors A a).card = 7)
    (hIn : ∀ a, (inNeighbors A a).card = 7) :
    ∃ x, CanSplit A x := by
  let v : V := Classical.choice inferInstance
  by_cases h : CanSplit A v
  · exact ⟨v,h⟩
  obtain ⟨S,T,hS,hT,hEight,hST⟩ := shortage_blocks_seven A v (hIn v) (hOut v) h
  rcases hall_shortage_shapes_seven A hA hOut hIn v S T hS hT hEight hST with
    ⟨hSC,hTC,hSE⟩ | ⟨hSC,hTC⟩ | ⟨hSC,hTC⟩
  · exact unbalanced_seven_repair A hA hOut hIn v S T hS hT hSC hTC hSE hST
  · exact balanced_seven_repair A hA hOut hIn v S T hS hT hSC hTC hST
  · let rev (a b : V) := A b a
    have hRev : IsTournament rev := ⟨hA.irrefl,fun a b h => hA.opposite b a h.symm⟩
    have hR (b : V) (hb : b ∈ T) (a : V) (ha : a ∈ S) : rev b a := hST a ha b hb
    have hRevEight : T.card + S.card = 8 := by omega
    rcases hall_shortage_shapes_seven rev hRev hIn hOut v T S hT hS hRevEight hR with
      ⟨ht,hs,hSE⟩ | ⟨ht,hs⟩ | ⟨ht,hs⟩
    · obtain ⟨x,h⟩ := unbalanced_seven_repair rev hRev hIn hOut v T S hT hS ht hs hSE hR
      exact ⟨x,reverse_split A x h⟩
    · omega
    · omega

end DegreeSeven
end DirectedPacking

#print axioms DirectedPacking.DegreeSeven.exists_split_vertex_seven
