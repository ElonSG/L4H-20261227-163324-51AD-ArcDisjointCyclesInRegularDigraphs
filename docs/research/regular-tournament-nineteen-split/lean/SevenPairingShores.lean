import ResidualMatching
import NineMatching

namespace DirectedPacking
namespace DegreeNine

open Finset DegreeSeven

variable {V : Type} [Fintype V] [DecidableEq V]
variable (A : V → V → Prop) [DecidableRel A]

theorem seven_residual_match (hA : IsTournament A)
    (hOut : ∀ a, (outNeighbors A a).card = 9)
    (hIn : ∀ a, (inNeighbors A a).card = 9)
    (v : V) (S T J : Finset V) (hS : S ⊆ inNeighbors A v) (hT : T ⊆ outNeighbors A v)
    (hSC : S.card = 3) (hTC : T.card = 7) (hJC : J.card = 7)
    (hST : ∀ a ∈ S, ∀ b ∈ T, A a b)
    (hJ : ∀ a ∈ J, a ∉ S ∧ a ∉ T ∧ a ≠ v)
    (hSE : ∀ a ∈ S, outNeighbors A a = S.filter (A a) ∪ insert v T) :
    ∃ e : J ≃ T, ∀ a, ¬ A a.val (e a).val := by
  classical
  let r (a : J) (b : T) := ¬ A a.val b.val
  have hFew : ((univ : Finset (J × T)).filter (fun p => ¬ r p.1 p.2)).card ≤ 14 := by
    have hBudget : 2*(9*T.card) ≤ T.card*(T.card-1)+2*(T.card*(S.card+1))+2*14 := by
      rw [hSC,hTC]
    simpa only [r,not_not] using forbidden_pairs_bound A 9 14 hA hIn v S T J hS hT hBudget hST hJ
  have hDis : Disjoint S T := disjoint_of_subset_left hS
    (disjoint_of_subset_right hT (split_disjoint_neighbors A hA v))
  have hAS (a : J) : S ⊆ outNeighbors A a.val := by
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
  have hRow (a : J) : ∃ b : T, r a b := by
    by_contra! hn
    have hAT : T ⊆ outNeighbors A a.val := fun b hb => mem_filter.mpr ⟨mem_univ _,by
      have he := hn ⟨b,hb⟩
      exact not_not.mp he⟩
    have hb := subset_complement_filtered (hAS a) hAT hDis
    rw [hSC,hTC,hOut a.val] at hb
    omega
  have hPair (a a' : J) (b : T) (hne : a ≠ a') : ∃ b', b' ≠ b ∧ (r a b' ∨ r a' b') := by
    by_contra! h
    have hNo (p : V) (hp : p ∈ T.erase b.val) : A a.val p ∧ A a'.val p := by
      obtain ⟨hpne,hpT⟩ := mem_erase.mp hp
      obtain ⟨h1,h2⟩ := h ⟨p,hpT⟩ (fun he => hpne (congrArg Subtype.val he))
      exact ⟨not_not.mp h1,not_not.mp h2⟩
    have hFilled (c : J) (hc : ∀ p ∈ T.erase b.val, A c.val p) :
        outNeighbors A c.val = S ∪ T.erase b.val := by
      have hDis' : Disjoint S (T.erase b.val) := disjoint_of_subset_right (erase_subset _ _) hDis
      have hSub : S ∪ T.erase b.val ⊆ outNeighbors A c.val :=
        union_subset (hAS c) (fun p hp => mem_filter.mpr ⟨mem_univ _,hc p hp⟩)
      apply (eq_of_subset_of_card_le hSub ?_).symm
      rw [hOut c.val,card_union_of_disjoint hDis',card_erase_of_mem b.property,hSC,hTC]
    have hNoArc (c c' : J) (hc : outNeighbors A c.val = S ∪ T.erase b.val) :
        ¬ A c.val c'.val := by
      intro he
      have hm : c'.val ∈ outNeighbors A c.val := mem_filter.mpr ⟨mem_univ _,he⟩
      rw [hc] at hm
      obtain ⟨hnS,hnT,_⟩ := hJ _ c'.property
      exact (mem_union.mp hm).elim hnS (fun hp => hnT (mem_erase.mp hp).2)
    have h1 := hNoArc a a' (hFilled a (fun p hp => (hNo p hp).1))
    have h2 := hNoArc a' a (hFilled a' (fun p hp => (hNo p hp).2))
    exact h2 ((hA.opposite a.val a'.val (fun he => hne (Subtype.ext he))).mp h1)
  have hColumn (b : T) : (univ.filter fun a : J => ¬ r a b).card < 6 := by
    have hVB : v ∉ S := fun h => hA.irrefl v (mem_filter.mp (hS h)).2
    have hA1 : insert v S ⊆ inNeighbors A b.val := by
      intro a ha
      rcases mem_insert.mp ha with rfl | h
      · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (hT b.property)).2⟩
      · exact mem_filter.mpr ⟨mem_univ _,hST _ h _ b.property⟩
    let Q := (univ.filter fun a : J => ¬ r a b).image (fun a => a.val)
    have hA2 : Q ⊆ inNeighbors A b.val := by
      intro a ha
      obtain ⟨c,hc,rfl⟩ := mem_image.mp ha
      exact mem_filter.mpr ⟨mem_univ _,not_not.mp (mem_filter.mp hc).2⟩
    have hDJ : Disjoint (insert v S) Q := by
      rw [disjoint_left]
      intro a ha hj
      obtain ⟨c,_,rfl⟩ := mem_image.mp hj
      exact (mem_insert.mp ha).elim (hJ _ c.property).2.2 (hJ _ c.property).1
    have hb := subset_complement_filtered hA1 hA2 hDJ
    change (insert v S).card + Q.card ≤ (inNeighbors A b.val).card at hb
    rw [card_insert_of_notMem hVB,hSC,hIn b.val] at hb
    dsimp only [Q] at hb
    rw [card_image_of_injective _ Subtype.val_injective] at hb
    omega
  exact complete_seven_minus_fourteen r ((Fintype.card_coe J).trans hJC)
    ((Fintype.card_coe T).trans hTC) hFew hRow hPair hColumn

end DegreeNine
end DirectedPacking

#print axioms DirectedPacking.DegreeNine.seven_residual_match
