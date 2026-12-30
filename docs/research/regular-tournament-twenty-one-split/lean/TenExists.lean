import UnbalancedTen
import FourSevenRepair
import FiveSixTen

namespace DirectedPacking
namespace DegreeTen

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

private def MiddleHall (v : V) : Prop :=
  ∃ S T : Finset V, S ⊆ inNeighbors A v ∧ T ⊆ outNeighbors A v ∧
    (S.card = 5 ∧ T.card = 6 ∨ S.card = 6 ∧ T.card = 5) ∧
    ∀ a ∈ S, ∀ b ∈ T, A a b

private theorem split_or_middle (hA : IsTournament A)
    (hOut : ∀ a, (outNeighbors A a).card = 10)
    (hIn : ∀ a, (inNeighbors A a).card = 10) (v : V) :
    (∃ x, CanSplit A x) ∨ MiddleHall A v := by
  by_cases h : CanSplit A v
  · exact Or.inl ⟨v,h⟩
  obtain ⟨S,T,hS,hT,hEleven,hST⟩ := shortage_blocks_regular A 10 v (hIn v) (hOut v) h
  rcases hall_shortage_shapes_ten A hA hOut hIn v S T hS hT hEleven hST with
    ⟨hSC,hTC,hSE⟩ | ⟨hSC,hTC⟩ | ⟨hSC,hTC⟩ | ⟨hSC,hTC⟩ |
    ⟨hSC,hTC⟩ | ⟨hSC,hTC⟩
  · exact Or.inl (unbalanced_ten_repair A hA hOut hIn v S T hS hT hSC hTC hSE hST)
  · exact Or.inl (balanced_ten_repair A hA hOut hIn v S T hS hT hSC hTC hST)
  · exact Or.inr ⟨S,T,hS,hT,Or.inl ⟨hSC,hTC⟩,hST⟩
  · exact Or.inr ⟨S,T,hS,hT,Or.inr ⟨hSC,hTC⟩,hST⟩
  all_goals
    let rev (a b : V) := A b a
    have hRev : IsTournament rev := reversed_tournament A hA
    have hR (b : V) (hb : b ∈ T) (a : V) (ha : a ∈ S) : rev b a := hST a ha b hb
    have hREleven : T.card + S.card = 11 := by omega
    rcases hall_shortage_shapes_ten rev hRev hIn hOut v T S hT hS hREleven hR with
      ⟨ht,hs,hSE⟩ | ⟨ht,hs⟩ | ⟨ht,hs⟩ | ⟨ht,hs⟩ | ⟨ht,hs⟩ | ⟨ht,hs⟩
    · obtain ⟨x,h⟩ := unbalanced_ten_repair rev hRev hIn hOut v T S hT hS ht hs hSE hR
      exact Or.inl ⟨x,reverse_split A x h⟩
    · obtain ⟨x,h⟩ := balanced_ten_repair rev hRev hIn hOut v T S hT hS ht hs hR
      exact Or.inl ⟨x,reverse_split A x h⟩
    · omega
    · omega
    · omega
    · omega

private theorem middle_repair (hA : IsTournament A)
    (hOut : ∀ a, (outNeighbors A a).card = 10)
    (hIn : ∀ a, (inNeighbors A a).card = 10)
    (v : V) (S T : Finset V) (hS : S ⊆ inNeighbors A v) (hT : T ⊆ outNeighbors A v)
    (hSC : S.card=5) (hTC : T.card=6) (hST : ∀ a ∈ S, ∀ b ∈ T, A a b) :
    ∃ x, CanSplit A x := by
  by_cases hEx : ∃ x ∈ S, 3 ≤ (S.filter (A x)).card
  · obtain ⟨x,hx,hxD⟩ := hEx
    rcases split_or_middle A hA hOut hIn x with h | ⟨P,Q,hP,hQ,hShape,hPQ⟩
    · exact h
    have hpc : 5 ≤ P.card := by rcases hShape with h | h <;> omega
    have hqc : 5 ≤ Q.card := by rcases hShape with h | h <;> omega
    have hsum : P.card+Q.card=11 := by rcases hShape with h | h <;> omega
    obtain ⟨hP5,hInter,_,hZeros⟩ := middle_at_inside_vertex A hA hOut hIn v S T hS hT
      (by omega) (by omega) hST x hx hxD P Q hP hQ hpc hsum hPQ hqc
    have hUpper := no_two_internal_sources A hA T (Q ∩ T) inter_subset_right hZeros
    omega
  · have hBound (x : V) (hx : x ∈ S) : (S.filter (A x)).card < 3 := by
      by_contra! h
      exact hEx ⟨x,hx,h⟩
    have hTwo := all_internal_two A hA S hSC hBound
    let rev (a b : V) := A b a
    have hRev : IsTournament rev := reversed_tournament A hA
    have hR (b : V) (hb : b ∈ T) (a : V) (ha : a ∈ S) : rev b a := hST a ha b hb
    obtain ⟨y,hy,hyD⟩ := internal_at_least_three rev hRev T hTC
    rcases split_or_middle rev hRev hIn hOut y with ⟨z,hz⟩ | ⟨P,Q,hP,hQ,hShape,hPQ⟩
    · exact ⟨z,reverse_split A z hz⟩
    have hpc : 5 ≤ P.card := by rcases hShape with h | h <;> omega
    have hqc : 5 ≤ Q.card := by rcases hShape with h | h <;> omega
    have hsum : P.card+Q.card=11 := by rcases hShape with h | h <;> omega
    obtain ⟨_,_,⟨b,hb⟩,hZeros⟩ := middle_at_inside_vertex rev hRev hIn hOut v T S hT hS
      (by omega) (by omega) hR y hy hyD P Q hP hQ hpc hsum hPQ hqc
    have h0 : (S.filter (A b)).card = 0 := hZeros b hb
    have h2 := hTwo b (mem_inter.mp hb).2
    omega

/-- Every nonempty ten-regular tournament admits a missing-arc split. -/
theorem exists_split_vertex_ten [Nonempty V] (hA : IsTournament A)
    (hOut : ∀ a, (outNeighbors A a).card = 10)
    (hIn : ∀ a, (inNeighbors A a).card = 10) :
    ∃ x, CanSplit A x := by
  let v : V := Classical.choice inferInstance
  rcases split_or_middle A hA hOut hIn v with h | ⟨S,T,hS,hT,hShape,hST⟩
  · exact h
  rcases hShape with ⟨hSC,hTC⟩ | ⟨hSC,hTC⟩
  · exact middle_repair A hA hOut hIn v S T hS hT hSC hTC hST
  · let rev (a b : V) := A b a
    have hRev : IsTournament rev := reversed_tournament A hA
    have hR (b : V) (hb : b ∈ T) (a : V) (ha : a ∈ S) : rev b a := hST a ha b hb
    obtain ⟨x,hx⟩ := middle_repair rev hRev hIn hOut v T S hT hS hTC hSC hR
    exact ⟨x,reverse_split A x hx⟩

end DegreeTen
end DirectedPacking

#print axioms DirectedPacking.DegreeTen.exists_split_vertex_ten
