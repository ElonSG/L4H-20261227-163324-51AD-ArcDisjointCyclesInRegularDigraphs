import ResidualMatching
import FourVertexPattern

namespace DirectedPacking
namespace DegreeSeven

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
variable (A : V → V → Prop) [DecidableRel A]

/-- A balanced Hall obstruction is repaired by three explicit missing
arcs and a four-by-four residual matching. -/
theorem balanced_seven_repair (hA : IsTournament A)
    (hOut : ∀ a, (outNeighbors A a).card = 7)
    (hIn : ∀ a, (inNeighbors A a).card = 7)
    (v : V) (S T : Finset V) (hS : S ⊆ inNeighbors A v) (hT : T ⊆ outNeighbors A v)
    (hSC : S.card = 4) (hTC : T.card = 4)
    (hST : ∀ a ∈ S, ∀ b ∈ T, A a b) :
    ∃ x, CanSplit A x := by
  classical
  have hVnotS : v ∉ S := fun h => hA.irrefl v (mem_filter.mp (hS h)).2
  have hVnotT : v ∉ T := fun h => hA.irrefl v (mem_filter.mp (hT h)).2
  have hDis : Disjoint S T := disjoint_of_subset_left hS
    (disjoint_of_subset_right hT (split_disjoint_neighbors A hA v))
  have hSin (a : V) (ha : a ∈ S) : A a v := (mem_filter.mp (hS ha)).2
  have hOutS (a : V) (ha : a ∈ S) :
      S.filter (A a) ∪ insert v T ⊆ outNeighbors A a := by
    apply union_subset
    · exact fun b hb => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2⟩
    · intro b hb
      rcases mem_insert.mp hb with rfl | h
      · exact mem_filter.mpr ⟨mem_univ _,hSin a ha⟩
      · exact mem_filter.mpr ⟨mem_univ _,hST a ha b h⟩
  have hSetDis (a : V) : Disjoint (S.filter (A a)) (insert v T) := by
    rw [disjoint_left]
    intro b hb hg
    have hs := (mem_filter.mp hb).1
    exact (mem_insert.mp hg).elim (fun he => hVnotS (he ▸ hs)) (disjoint_left.mp hDis hs)
  have hDegree (a : V) (ha : a ∈ S) : (S.filter (A a)).card ≤ 2 := by
    have hh := card_le_card (hOutS a ha)
    rw [card_union_of_disjoint (hSetDis a), card_insert_of_notMem hVnotT,hTC,hOut a] at hh
    omega
  obtain ⟨x,y,z,k,hx,hy,hz,hk,hxy,hxz,hxk,hyz,hyk,hzk,hXY,hYZ,hZX,hXK,hLow⟩ :=
    triangle_with_low_extra_neighbor A hA S hSC hDegree
  have hzI : z ∈ inNeighbors A x := mem_filter.mpr ⟨mem_univ _,hZX⟩
  have hyO : y ∈ outNeighbors A x := mem_filter.mpr ⟨mem_univ _,hXY⟩
  have hkO : k ∈ outNeighbors A x := mem_filter.mpr ⟨mem_univ _,hXK⟩
  have hvO : v ∈ outNeighbors A x := mem_filter.mpr ⟨mem_univ _,hSin x hx⟩
  have hSO : S.filter (A x) = {y,k} := by
    have hs : {y,k} ⊆ S.filter (A x) := by
      intro b hb
      rcases mem_insert.mp hb with rfl | h
      · exact mem_filter.mpr ⟨hy,hXY⟩
      · rw [mem_singleton.mp h]
        exact mem_filter.mpr ⟨hk,hXK⟩
    apply (eq_of_subset_of_card_le hs ?_).symm
    rw [card_insert_of_notMem (by simpa only [mem_singleton] using hyk),card_singleton]
    exact hDegree x hx
  have hXOut : outNeighbors A x = {y,k} ∪ insert v T := by
    have hsub := hOutS x hx
    rw [hSO] at hsub
    apply (eq_of_subset_of_card_le hsub ?_).symm
    have h' := hSetDis x
    rw [hSO] at h'
    rw [hOut x,card_union_of_disjoint h',
      card_insert_of_notMem (by simpa only [mem_singleton] using hyk),card_singleton,
      card_insert_of_notMem hVnotT,hTC]
  have hTsub : T ⊆ outNeighbors A x := fun b hb => mem_filter.mpr ⟨mem_univ _,hST x hx b hb⟩
  let L := outNeighbors A k \ (S.filter (A k) ∪ insert v T)
  have hL : 0 < L.card := by
    rw [card_sdiff_of_subset (hOutS k hk),hOut k,card_union_of_disjoint (hSetDis k),
      card_insert_of_notMem hVnotT,hTC]
    omega
  obtain ⟨a,ha⟩ := card_pos.mp hL
  obtain ⟨haK,haOutside⟩ := mem_sdiff.mp ha
  have hKa : A k a := (mem_filter.mp haK).2
  have haS : a ∉ S := fun h => haOutside (mem_union_left _ (mem_filter.mpr ⟨h,hKa⟩))
  have haT : a ∉ T := fun h => haOutside (mem_union_right _ (mem_insert_of_mem h))
  have haV : a ≠ v := fun h => haOutside (h.symm ▸ mem_union_right _ (mem_insert_self _ _))
  have haI : a ∈ inNeighbors A x := by
    have hh : ¬ A x a := by
      intro he
      have hm : a ∈ outNeighbors A x := mem_filter.mpr ⟨mem_univ _,he⟩
      rw [hXOut] at hm
      simp only [mem_union,mem_insert,mem_singleton] at hm
      exact hm.elim (fun h => h.elim (fun he => haS (he.symm ▸ hy)) (fun he => haS (he.symm ▸ hk)))
        (fun h => h.elim haV haT)
    exact mem_filter.mpr ⟨mem_univ _,(hA.opposite x a (fun he => haS (he ▸ hx))).mp hh⟩
  let P := outNeighbors A v \ T
  have hPc : P.card = 3 := by rw [card_sdiff_of_subset hT,hOut v,hTC]
  have hPw : 0 < (P.erase a).card := by
    have hle : P.card - 1 ≤ (P.erase a).card := Finset.pred_card_le_card_erase
    omega
  obtain ⟨w,hw⟩ := card_pos.mp hPw
  obtain ⟨hwa,hwP⟩ := mem_erase.mp hw
  obtain ⟨hwO,hwT⟩ := mem_sdiff.mp hwP
  have hVw : A v w := (mem_filter.mp hwO).2
  have hwS : w ∉ S := fun he => hA.asymm A hVw (hSin w he)
  have hwV : w ≠ v := fun he => hA.irrefl v (he ▸ hVw)
  have hwI : w ∈ inNeighbors A x := by
    have hh : ¬ A x w := by
      intro he
      have hm : w ∈ outNeighbors A x := mem_filter.mpr ⟨mem_univ _,he⟩
      rw [hXOut] at hm
      simp only [mem_union,mem_insert,mem_singleton] at hm
      exact hm.elim (fun h => h.elim (fun he => hwS (he.symm ▸ hy)) (fun he => hwS (he.symm ▸ hk)))
        (fun h => h.elim hwV hwT)
    exact mem_filter.mpr ⟨mem_univ _,(hA.opposite x w (fun he => hwS (he ▸ hx))).mp hh⟩
  let p : Fin 3 ↪ inNeighbors A x := ⟨![⟨z,hzI⟩,⟨a,haI⟩,⟨w,hwI⟩],by
    intro i j he
    have hh := congrArg Subtype.val he
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]⟩
  let q : Fin 3 ↪ outNeighbors A x := ⟨![⟨y,hyO⟩,⟨k,hkO⟩,⟨v,hvO⟩],by
    intro i j he
    have hh := congrArg Subtype.val he
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]⟩
  let J := inNeighbors A x \ (univ.image fun i => (p i).val)
  have hJC : J.card = 4 := by rw [card_after_removing_indexed _ 3 p,hIn x]
  have hJ (b : V) (hb : b ∈ J) : b ∉ S ∧ b ∉ T ∧ b ≠ v := by
    obtain ⟨hI,hn⟩ := mem_sdiff.mp hb
    have hIX : A b x := (mem_filter.mp hI).2
    have hSTeq : S = {x,y,z,k} := by
      refine (eq_of_subset_of_card_le ?_ ?_).symm
      · intro b hb
        simp only [mem_insert, mem_singleton] at hb
        rcases hb with rfl | rfl | rfl | rfl <;> assumption
      · rw [hSC]
        simp [hxy,hxz,hxk,hyz,hyk,hzk]
    refine ⟨?_,fun he => disjoint_left.mp (split_disjoint_neighbors A hA x) hI (hTsub he),?_⟩
    · intro hm
      rw [hSTeq] at hm
      simp only [mem_insert,mem_singleton] at hm
      rcases hm with he | he | he | he
      · exact hA.irrefl x (he ▸ hIX)
      · exact hA.asymm A hXY (he ▸ hIX)
      · exact hn (mem_image.mpr ⟨0,mem_univ _,he.symm⟩)
      · exact hA.asymm A hXK (he ▸ hIX)
    · exact fun he => hA.asymm A (hSin x hx) (he ▸ hIX)
  have hTarget (b : outNeighbors A x) : b ∉ Set.range q ↔ b.val ∈ T := by
    have hq : b ∈ Set.range q ↔ b.val = y ∨ b.val = k ∨ b.val = v := by
      constructor
      · rintro ⟨i,rfl⟩
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (h|h|h)
        · exact ⟨0,Subtype.ext h.symm⟩
        · exact ⟨1,Subtype.ext h.symm⟩
        · exact ⟨2,Subtype.ext h.symm⟩
    have hb : b.val ∈ ({y,k} : Finset V) ∪ insert v T := by
      rw [← hXOut]
      exact b.property
    simp only [mem_insert,mem_union,mem_singleton] at hb
    rw [hq]
    constructor
    · intro hn
      exact hb.elim (fun h => (hn (h.elim Or.inl (Or.inr ∘ Or.inl))).elim)
        (fun h => h.elim (fun h => (hn (Or.inr (Or.inr h))).elim) id)
    · intro h ht
      exact ht.elim (fun he => disjoint_left.mp hDis hy (he ▸ h)) (fun hh =>
        hh.elim (fun he => disjoint_left.mp hDis hk (he ▸ h)) (fun he => hVnotT (he ▸ h)))
  let r (a : J) (b : T) := ¬ A a.val b.val
  have hFew : ((univ : Finset (J × T)).filter (fun p => ¬ r p.1 p.2)).card ≤ 2 := by
    have hB : 2*(7*T.card) ≤ T.card*(T.card-1)+2*(T.card*(S.card+1))+2*2 := by
      rw [hSC,hTC]
    simpa only [r,not_not] using forbidden_pairs_bound A 7 2 hA hIn v S T J hS hT hB hST hJ
  obtain ⟨e,he⟩ := DegreeSix.complete_four_minus_two r ((Fintype.card_coe J).trans hJC)
    ((Fintype.card_coe T).trans hTC) hFew
  refine ⟨x,complete_residual_pairing A x 3 p q ?_ J T
    (not_mem_range_iff_remaining _ 3 p) hTarget sdiff_subset hTsub e he⟩
  intro i
  fin_cases i
  · exact hA.asymm A hYZ
  · exact hA.asymm A hKa
  · exact hA.asymm A hVw

end DegreeSeven
end DirectedPacking

#print axioms DirectedPacking.DegreeSeven.balanced_seven_repair
