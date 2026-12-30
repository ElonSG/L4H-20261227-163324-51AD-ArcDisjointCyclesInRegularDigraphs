import NineRepairChoices
import FourVertexPattern

namespace DirectedPacking
namespace DegreeNine

open Finset DegreeSeven

variable {V : Type} [Fintype V] [DecidableEq V]
variable (A : V → V → Prop) [DecidableRel A]

/-- A balanced Hall obstruction is repaired by three explicit missing
arcs and a six-by-six residual matching. -/
theorem balanced_nine_repair (hA : IsTournament A)
    (hOut : ∀ a, (outNeighbors A a).card = 9)
    (hIn : ∀ a, (inNeighbors A a).card = 9)
    (v : V) (S T : Finset V) (hS : S ⊆ inNeighbors A v) (hT : T ⊆ outNeighbors A v)
    (hSC : S.card = 4) (hTC : T.card = 6)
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
  have hSList : S = {x,y,z,k} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro b hb
      simp only [mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl | rfl | rfl <;> assumption
    · rw [hSC]
      simp [hxy,hxz,hxk,hyz,hyk,hzk]
  have hXC : (S.filter (A x)).card = 2 := by simp [hSO,hyk]
  have hSecond : ∃ j ∈ S, x ≠ j ∧ j ≠ k ∧ (S.filter (A j)).card = 2 := by
    have hTotal := DegreeSix.tournament_internal_edges A hA S
    rw [hSC] at hTotal
    rw [show (∑ a ∈ S, (S.filter (A a)).card) =
      (S.filter (A x)).card + ((S.filter (A y)).card +
      ((S.filter (A z)).card + (S.filter (A k)).card)) by
        conv_lhs => rw [hSList]
        simp [Finset.sum_insert,hxy,hxz,hxk,hyz,hyk,hzk]
        rw [hSList]] at hTotal
    by_cases hYC : (S.filter (A y)).card = 2
    · exact ⟨y,hy,hxy,hyk,hYC⟩
    · exact ⟨z,hz,hxz,hzk,by have := hDegree y hy; have := hDegree z hz; omega⟩
  obtain ⟨j,hj,hxj,hjk,hJC'⟩ := hSecond
  have hTo (c : V) (hc : c ∈ S) (hcC : (S.filter (A c)).card = 2)
      (b : V) (hbS : b ∉ S) (hbT : b ∉ T) (hbV : b ≠ v) : A b c := by
    have hEq : outNeighbors A c = S.filter (A c) ∪ insert v T := by
      apply (eq_of_subset_of_card_le (hOutS c hc) ?_).symm
      rw [hOut c,card_union_of_disjoint (hSetDis c),card_insert_of_notMem hVnotT,hTC,hcC]
    apply (hA.opposite c b (fun he => hbS (he ▸ hc))).mp
    intro he
    have hb : b ∈ outNeighbors A c := mem_filter.mpr ⟨mem_univ _,he⟩
    rw [hEq] at hb
    rcases mem_union.mp hb with h | h
    · exact hbS (mem_filter.mp h).1
    · exact (mem_insert.mp h).elim hbV hbT
  have hInto (b : V) (hbS : b ∉ S) (hbT : b ∉ T) (hbV : b ≠ v) : A b x ∧ A b j :=
    ⟨hTo x hx hXC b hbS hbT hbV,hTo j hj hJC' b hbS hbT hbV⟩
  let L := outNeighbors A k \ (S.filter (A k) ∪ insert v T)
  have hL : 0 < L.card := by
    rw [card_sdiff_of_subset (hOutS k hk),hOut k,card_union_of_disjoint (hSetDis k),
      card_insert_of_notMem hVnotT,hTC]
    omega
  have hExternal : ∃ a, A k a ∧ a ∉ S ∧ a ∉ T ∧ a ≠ v := by
    obtain ⟨a,ha⟩ := card_pos.mp hL
    obtain ⟨haK,haOutside⟩ := mem_sdiff.mp ha
    have hKa : A k a := (mem_filter.mp haK).2
    exact ⟨a,hKa,fun h => haOutside (mem_union_left _ (mem_filter.mpr ⟨h,hKa⟩)),
      fun h => haOutside (mem_union_right _ (mem_insert_of_mem h)),
      fun h => haOutside (h.symm ▸ mem_union_right _ (mem_insert_self _ _))⟩
  obtain ⟨a,w,⟨hKa,haS,haT,haV⟩,⟨hVw,hwS,hwT,hwV⟩,hwa,hRemoved⟩ :=
    choose_outside_sources_nine A hA hOut hIn v S T hS hT hSC hTC hST
      x k j hx hk hj hxk hxj hjk hInto hExternal
  have haI : a ∈ inNeighbors A x := mem_filter.mpr ⟨mem_univ _,(hInto a haS haT haV).1⟩
  have hwI : w ∈ inNeighbors A x := mem_filter.mpr ⟨mem_univ _,(hInto w hwS hwT hwV).1⟩
  have hza : z ≠ a := fun he => haS (he ▸ hz)
  have hzw : z ≠ w := fun he => hwS (he ▸ hz)
  have hyv : y ≠ v := fun he => hVnotS (he ▸ hy)
  have hkv : k ≠ v := fun he => hVnotS (he ▸ hk)
  let p : Fin 3 ↪ inNeighbors A x := ⟨![⟨z,hzI⟩,⟨a,haI⟩,⟨w,hwI⟩],by
    intro i j he
    have hh := congrArg Subtype.val he
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hza hh).elim
    · exact (hzw hh).elim
    · exact (hza hh.symm).elim
    · rfl
    · exact (hwa hh.symm).elim
    · exact (hzw hh.symm).elim
    · exact (hwa hh).elim
    · rfl⟩
  let q : Fin 3 ↪ outNeighbors A x := ⟨![⟨y,hyO⟩,⟨k,hkO⟩,⟨v,hvO⟩],by
    intro i j he
    have hh := congrArg Subtype.val he
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hyk hh).elim
    · exact (hyv hh).elim
    · exact (hyk hh.symm).elim
    · rfl
    · exact (hkv hh).elim
    · exact (hyv hh.symm).elim
    · exact (hkv hh.symm).elim
    · rfl⟩
  let J := inNeighbors A x \ (univ.image fun i => (p i).val)
  have hJC : J.card = 6 := by rw [card_after_removing_indexed _ 3 p,hIn x]
  have hJ (b : V) (hb : b ∈ J) : b ∉ S ∧ b ∉ T ∧ b ≠ v := by
    obtain ⟨hI,hn⟩ := mem_sdiff.mp hb
    have hIX : A b x := (mem_filter.mp hI).2
    refine ⟨?_,fun he => disjoint_left.mp (split_disjoint_neighbors A hA x) hI (hTsub he),?_⟩
    · intro hm
      rw [hSList] at hm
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
  have hFew : ((univ : Finset (J × T)).filter (fun p => ¬ r p.1 p.2)).card ≤ 9 := by
    have hB : 2*(9*T.card) ≤ T.card*(T.card-1)+2*(T.card*(S.card+1))+2*9 := by
      rw [hSC,hTC]
    simpa only [r,not_not] using forbidden_pairs_bound A 9 9 hA hIn v S T J hS hT hB hST hJ
  have hRow (b : J) : ∃ t : T, r b t := by
    by_contra! h
    obtain ⟨hbS,hbT,hbV⟩ := hJ b.val b.property
    have hFull (t : V) (ht : t ∈ T) : A b.val t := not_not.mp (h ⟨t,ht⟩)
    have hNo := (mem_sdiff.mp b.property).2
    rcases hRemoved b.val hbS hbT hbV hFull with he | he
    · exact hNo (mem_image.mpr ⟨1,mem_univ _,he.symm⟩)
    · exact hNo (mem_image.mpr ⟨2,mem_univ _,he.symm⟩)
  have hColumn (b : T) : ∃ a : J, r a b := by
    by_contra! hn
    have hA1 : insert v S ⊆ inNeighbors A b.val := by
      intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (hT b.property)).2⟩
      · exact mem_filter.mpr ⟨mem_univ _,hST _ ha _ b.property⟩
    have hA2 : J ⊆ inNeighbors A b.val := fun a ha => mem_filter.mpr ⟨mem_univ _,not_not.mp (hn ⟨a,ha⟩)⟩
    have hDJ : Disjoint (insert v S) J := by
      rw [disjoint_left]
      intro a ha hj
      exact (mem_insert.mp ha).elim (hJ _ hj).2.2 (hJ _ hj).1
    have hb := subset_complement_filtered hA1 hA2 hDJ
    rw [card_insert_of_notMem hVnotS,hSC,hJC,hIn b.val] at hb
    omega
  obtain ⟨e,he⟩ := DegreeEight.complete_six_minus_nine r ((Fintype.card_coe J).trans hJC)
    ((Fintype.card_coe T).trans hTC) hFew hRow hColumn
  refine ⟨x,complete_residual_pairing A x 3 p q ?_ J T
    (not_mem_range_iff_remaining _ 3 p) hTarget sdiff_subset hTsub e he⟩
  intro i
  fin_cases i
  · exact hA.asymm A hYZ
  · exact hA.asymm A hKa
  · exact hA.asymm A hVw

end DegreeNine
end DirectedPacking

#print axioms DirectedPacking.DegreeNine.balanced_nine_repair
