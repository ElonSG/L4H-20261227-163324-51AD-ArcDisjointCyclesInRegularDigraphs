import ResidualMatching
import EightHall

namespace DirectedPacking
namespace DegreeEight

open Finset DegreeSeven

variable {V : Type} [Fintype V] [DecidableEq V]
variable (A : V → V → Prop) [DecidableRel A]

theorem six_residual_match (hA : IsTournament A)
    (hOut : ∀ a, (outNeighbors A a).card = 8)
    (hIn : ∀ a, (inNeighbors A a).card = 8)
    (v : V) (S T J : Finset V) (hS : S ⊆ inNeighbors A v) (hT : T ⊆ outNeighbors A v)
    (hSC : S.card = 3) (hTC : T.card = 6) (hJC : J.card = 6)
    (hST : ∀ a ∈ S, ∀ b ∈ T, A a b)
    (hJ : ∀ a ∈ J, a ∉ S ∧ a ∉ T ∧ a ≠ v)
    (hSE : ∀ a ∈ S, outNeighbors A a = S.filter (A a) ∪ insert v T) :
    ∃ e : J ≃ T, ∀ a, ¬ A a.val (e a).val := by
  classical
  let r (a : J) (b : T) := ¬ A a.val b.val
  have hFew : ((univ : Finset (J × T)).filter (fun p => ¬ r p.1 p.2)).card ≤ 9 := by
    have hBudget : 2*(8*T.card) ≤ T.card*(T.card-1)+2*(T.card*(S.card+1))+2*9 := by
      rw [hSC,hTC]
    simpa only [r,not_not] using forbidden_pairs_bound A 8 9 hA hIn v S T J hS hT hBudget hST hJ
  have hDis : Disjoint S T := disjoint_of_subset_left hS
    (disjoint_of_subset_right hT (split_disjoint_neighbors A hA v))
  have hRow (a : J) : ∃ b : T, r a b := by
    by_contra! hn
    have hAS : S ⊆ outNeighbors A a.val := by
      intro b hb
      have hNo : ¬ A b a.val := by
        intro he
        have hmem : a.val ∈ outNeighbors A b := mem_filter.mpr ⟨mem_univ _,he⟩
        rw [hSE b hb] at hmem
        simp only [mem_union,mem_filter,mem_insert] at hmem
        exact hmem.elim (fun he => (hJ _ a.property).1 he.1)
          (fun he => he.elim (hJ _ a.property).2.2 (hJ _ a.property).2.1)
      exact mem_filter.mpr ⟨mem_univ _,(hA.opposite b a.val
        (fun he => (hJ _ a.property).1 (he ▸ hb))).mp hNo⟩
    have hAT : T ⊆ outNeighbors A a.val := fun b hb => mem_filter.mpr ⟨mem_univ _,by
      have he := hn ⟨b,hb⟩
      exact not_not.mp he⟩
    have hb := subset_complement_filtered hAS hAT hDis
    rw [hSC,hTC,hOut a.val] at hb
    omega
  have hColumn (b : T) : ∃ a : J, r a b := by
    by_contra! hn
    have hVB : v ∉ S := fun h => hA.irrefl v (mem_filter.mp (hS h)).2
    have hA1 : insert v S ⊆ inNeighbors A b.val := by
      intro a ha
      rcases mem_insert.mp ha with rfl | h
      · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (hT b.property)).2⟩
      · exact mem_filter.mpr ⟨mem_univ _,hST _ h _ b.property⟩
    have hA2 : J ⊆ inNeighbors A b.val := fun a ha => mem_filter.mpr ⟨mem_univ _,not_not.mp (hn ⟨a,ha⟩)⟩
    have hDJ : Disjoint (insert v S) J := by
      rw [disjoint_left]
      intro a ha hj
      exact (mem_insert.mp ha).elim (hJ _ hj).2.2 (hJ _ hj).1
    have hb := subset_complement_filtered hA1 hA2 hDJ
    rw [card_insert_of_notMem hVB,hSC,hJC,hIn b.val] at hb
    omega
  exact complete_six_minus_nine r ((Fintype.card_coe J).trans hJC)
    ((Fintype.card_coe T).trans hTC) hFew hRow hColumn

end DegreeEight
end DirectedPacking

#print axioms DirectedPacking.DegreeEight.six_residual_match
