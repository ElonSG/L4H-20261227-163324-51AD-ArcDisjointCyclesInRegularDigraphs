import HallWitness

namespace DirectedPacking

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
variable (A : V → V → Prop) [DecidableRel A]

private theorem out_internal_one (S T : Finset V) (v a : V)
    (hA : IsTournament A) (hS : S ⊆ inNeighbors A v) (hT : T ⊆ outNeighbors A v)
    (hTC : T.card = 3) (hDegree : (outNeighbors A a).card = 5)
    (hEq : outNeighbors A a = S.filter (A a) ∪ insert v T) :
    (S.filter (A a)).card = 1 := by
  have hvS : v ∉ S := fun h => hA.irrefl v (mem_filter.mp (hS h)).2
  have hvT : v ∉ T := fun h => hA.irrefl v (mem_filter.mp (hT h)).2
  have hST := split_disjoint_neighbors A hA v
  have hDis : Disjoint (S.filter (A a)) (insert v T) := by
    rw [disjoint_left]
    intro b hb hc
    have hm := (mem_filter.mp hb).1
    rcases mem_insert.mp hc with rfl | ht
    · exact hvS hm
    · exact disjoint_left.mp hST (hS hm) (hT ht)
  rw [hEq, card_union_of_disjoint hDis, card_insert_of_notMem hvT, hTC] at hDegree
  omega

private theorem repair_split (hA : IsTournament A)
    (hOut : ∀ a, (outNeighbors A a).card = 5)
    (hIn : ∀ a, (inNeighbors A a).card = 5)
    (v : V) (S T : Finset V) (hS : S ⊆ inNeighbors A v) (hT : T ⊆ outNeighbors A v)
    (hSC : S.card = 3) (hTC : T.card = 3)
    (hSE : ∀ a ∈ S, outNeighbors A a = S.filter (A a) ∪ insert v T)
    (hTE : ∀ b ∈ T, inNeighbors A b = T.filter (fun a => A a b) ∪ insert v S) :
    ∃ x, CanSplit A x := by
  have hNonempty := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨x,hx⟩ := hNonempty
  have hOutOne (a : V) (ha : a ∈ S) : (S.filter (A a)).card = 1 :=
    out_internal_one A S T v a hA hS hT hTC (hOut a) (hSE a ha)
  obtain ⟨y, hy⟩ := card_eq_one.mp (hOutOne x hx)
  have hyS : y ∈ S ∧ A x y := mem_filter.mp (hy.symm ▸ mem_singleton_self y)
  have hxy : x ≠ y := fun h => hA.irrefl y (h ▸ hyS.2)
  have hZc : ((S.erase x).erase y).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm,hyS.1⟩), card_erase_of_mem hx, hSC]
  obtain ⟨z,hz⟩ := card_eq_one.mp hZc
  have hzS : z ∈ S ∧ z ≠ x ∧ z ≠ y := by
    have hm := mem_erase.mp (hz.symm ▸ mem_singleton_self z)
    exact ⟨(mem_erase.mp hm.2).2,(mem_erase.mp hm.2).1,hm.1⟩
  have hSList (a : V) (ha : a ∈ S) : a = x ∨ a = y ∨ a = z := by
    by_cases hh : a = x
    · exact Or.inl hh
    by_cases hh' : a = y
    · exact Or.inr (Or.inl hh')
    have he : a ∈ (S.erase x).erase y := mem_erase.mpr ⟨hh',mem_erase.mpr ⟨hh,ha⟩⟩
    exact Or.inr (Or.inr (mem_singleton.mp (hz ▸ he)))
  have hNZX : ¬ A x z := by
    intro h
    exact hzS.2.2 (mem_singleton.mp (hy ▸ mem_filter.mpr ⟨hzS.1,h⟩))
  have hZX : A z x := (hA.opposite x z hzS.2.1.symm).mp hNZX
  have hYZ : A y z := by
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (S.filter (A y)).card by rw [hOutOne y hyS.1]; decide)
    obtain ⟨haS,hYa⟩ := mem_filter.mp ha
    rcases hSList a haS with he | he | he
    · rw [he] at hYa
      exact (hA.asymm A hyS.2 hYa).elim
    · rw [he] at hYa
      exact (hA.irrefl y hYa).elim
    · simpa only [he] using hYa
  let P := outNeighbors A v \ T
  have hPc : P.card = 2 := by rw [card_sdiff_of_subset hT,hOut v,hTC]
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < P.card by omega)
  have hwv : A v w := (mem_filter.mp (mem_sdiff.mp hw).1).2
  have hwT : w ∉ T := (mem_sdiff.mp hw).2
  have hwS : w ∉ S := fun h => hA.asymm A hwv (mem_filter.mp (hS h)).2
  have hwNe : w ≠ v := fun h => hA.irrefl v (h ▸ hwv)
  have hXOut : outNeighbors A x = insert y (insert v T) := by
    rw [hSE x hx, hy, singleton_union]
  have hwX : A w x := by
    have hN : ¬ A x w := by
      intro e
      have hm : w ∈ outNeighbors A x := mem_filter.mpr ⟨mem_univ _,e⟩
      rw [hXOut] at hm
      simp only [mem_insert] at hm
      rcases hm with rfl | he | hm
      · exact hwS hyS.1
      · exact hwNe he
      · exact hwT hm
    exact (hA.opposite x w (fun h => hwS (h ▸ hx))).mp hN
  have hzI : z ∈ inNeighbors A x := mem_filter.mpr ⟨mem_univ _,hZX⟩
  have hwI : w ∈ inNeighbors A x := mem_filter.mpr ⟨mem_univ _,hwX⟩
  have hyO : y ∈ outNeighbors A x := by rw [hXOut]; exact mem_insert_self _ _
  have hvO : v ∈ outNeighbors A x := by rw [hXOut]; simp
  have hTsub : T ⊆ outNeighbors A x := by rw [hXOut]; exact subset_insert _ _ |>.trans (subset_insert _ _)
  have hZv : y ≠ v := fun h => hA.irrefl v (mem_filter.mp (hS (h ▸ hyS.1))).2
  have hYnot : y ∉ T := fun h => disjoint_left.mp (split_disjoint_neighbors A hA v) (hS hyS.1) (hT h)
  have hvnot : v ∉ T := fun h => hA.irrefl v (mem_filter.mp (hT h)).2
  let J := ((inNeighbors A x).erase z).erase w
  have hwz : w ≠ z := fun h => hwS (h.symm ▸ hzS.1)
  have hJc : J.card = 3 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hwz,hwI⟩),
      card_erase_of_mem hzI, hIn x]
  have hJ (a : V) (ha : a ∈ J) : a ∈ inNeighbors A x ∧ a ≠ z ∧ a ≠ w := by
    have h1 := mem_erase.mp ha
    have h2 := mem_erase.mp h1.2
    exact ⟨h2.2,h2.1,h1.1⟩
  have hCross (a : V) (ha : a ∈ J) (b : V) (hb : b ∈ T) : A b a := by
    have haI := (hJ a ha).1
    have hAIn := (mem_filter.mp haI).2
    have hnotS : a ∉ S := by
      intro hh
      rcases hSList a hh with he | he | he
      · exact hA.irrefl x (he ▸ hAIn)
      · exact hA.asymm A hyS.2 (he ▸ hAIn)
      · exact (hJ _ ha).2.1 he
    have hnotV : a ≠ v := fun he => (hA.asymm A (mem_filter.mp hvO).2) (he ▸ hAIn)
    have hnotT : a ∉ T := fun hh =>
      disjoint_left.mp (split_disjoint_neighbors A hA x) haI (hTsub hh)
    have hnot : ¬ A a b := by
      intro he
      have hm : a ∈ inNeighbors A b := mem_filter.mpr ⟨mem_univ _,he⟩
      rw [hTE b hb] at hm
      simp only [mem_union,mem_filter,mem_insert] at hm
      exact hm.elim (fun h => hnotT h.1) (fun h => h.elim hnotV hnotS)
    exact (hA.opposite a b (fun he => hnotT (he.symm ▸ hb))).mp hnot
  let e : J ≃ T := ((Fintype.equivFinOfCardEq ((Fintype.card_coe J).trans hJc))).trans
    (Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans hTC)).symm
  let f (a : inNeighbors A x) : outNeighbors A x :=
    if hz : a.val = z then ⟨y,hyO⟩ else if hw : a.val = w then ⟨v,hvO⟩
    else ⟨(e ⟨a.val,mem_erase.mpr ⟨hw,mem_erase.mpr ⟨hz,a.property⟩⟩⟩).val,
      hTsub (e ⟨a.val,mem_erase.mpr ⟨hw,mem_erase.mpr ⟨hz,a.property⟩⟩⟩).property⟩
  have hInject : Function.Injective f := by
    let fJ (a : inNeighbors A x) (ha : a.val ≠ z) (hw : a.val ≠ w) : J :=
      ⟨a.val,mem_erase.mpr ⟨hw,mem_erase.mpr ⟨ha,a.property⟩⟩⟩
    have hval (a : inNeighbors A x) (ha : a.val ≠ z) (hw : a.val ≠ w) :
        (f a).val = (e (fJ a ha hw)).val := by simp only [f, dite_eq_right ha, dite_eq_right hw, fJ]
    have hfy (a : inNeighbors A x) : (f a).val = y ↔ a.val = z := by
      by_cases ha : a.val = z
      · simp [f,ha]
      by_cases hh : a.val = w
      · simpa only [f, dite_eq_right ha, dite_eq_left hh, ha, iff_false] using hZv.symm
      · rw [hval a ha hh, iff_false_intro ha]
        apply iff_false_intro
        intro he
        exact hYnot (show y ∈ T by rw [← he]; exact (e (fJ a ha hh)).property)
    have hfv (a : inNeighbors A x) : (f a).val = v ↔ a.val = w := by
      by_cases ha : a.val = z
      · have hh : a.val ≠ w := ha ▸ hwz.symm
        simpa only [f, dite_eq_left ha, hh, iff_false] using hZv
      by_cases hh : a.val = w
      · simp [f,hh,hwz]
      · rw [hval a ha hh, iff_false_intro hh]
        apply iff_false_intro
        intro he
        exact hvnot (show v ∈ T by rw [← he]; exact (e (fJ a ha hh)).property)
    intro a b h
    have h' := congrArg Subtype.val h
    by_cases ha : a.val = z
    · exact Subtype.ext (ha.trans ((hfy b).mp (h'.symm.trans ((hfy a).mpr ha))).symm)
    by_cases ha' : a.val = w
    · exact Subtype.ext (ha'.trans ((hfv b).mp (h'.symm.trans ((hfv a).mpr ha'))).symm)
    have hb : b.val ≠ z := fun hz => ha ((hfy a).mp (h'.trans ((hfy b).mpr hz)))
    have hb' : b.val ≠ w := fun hw => ha' ((hfv a).mp (h'.trans ((hfv b).mpr hw)))
    rw [hval a ha ha', hval b hb hb'] at h'
    exact Subtype.ext (congrArg (fun p : J => p.val) (e.injective (Subtype.ext h')))
  have hFCard : Fintype.card (inNeighbors A x) = Fintype.card (outNeighbors A x) := by
    rw [Fintype.card_coe,Fintype.card_coe,hIn x,hOut x]
  let ef := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hInject,hFCard⟩)
  refine ⟨x,ef,?_⟩
  intro a
  change ¬ A a.val (f a).val
  unfold f
  split_ifs with hz hw
  · exact hz.symm ▸ hA.asymm A hYZ
  · exact hw.symm ▸ hA.asymm A hwv
  · have haJ : a.val ∈ J := mem_erase.mpr ⟨hw,mem_erase.mpr ⟨hz,a.property⟩⟩
    exact hA.asymm A (hCross a.val haJ (e ⟨a.val,haJ⟩).val (e ⟨a.val,haJ⟩).property)

/-- Every 5-regular finite tournament has a vertex that permits a
missing-arc split. Its order is necessarily eleven. -/
theorem exists_split_vertex [Nonempty V] (hA : IsTournament A)
    (hOut : ∀ a, (outNeighbors A a).card = 5)
    (hIn : ∀ a, (inNeighbors A a).card = 5) :
    ∃ x, CanSplit A x := by
  let v : V := Classical.choice inferInstance
  by_cases h : CanSplit A v
  · exact ⟨v,h⟩
  obtain ⟨S,T,hS,hT,hSix,hST⟩ := shortage_blocks A v (hIn v) (hOut v) h
  obtain ⟨hSC,hTC,hSE,hTE⟩ := hall_shortage_saturates_three A hA hOut hIn v S T hS hT hSix hST
  exact repair_split A hA hOut hIn v S T hS hT hSC hTC hSE hTE

end DirectedPacking

#print axioms DirectedPacking.exists_split_vertex
