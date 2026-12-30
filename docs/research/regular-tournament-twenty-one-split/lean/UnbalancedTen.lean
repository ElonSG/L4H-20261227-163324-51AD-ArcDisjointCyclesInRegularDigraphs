import ThreeEightMatching

namespace DirectedPacking
namespace DegreeTen

open Finset DegreeSeven

variable {V : Type} [Fintype V] [DecidableEq V]
variable (A : V → V → Prop) [DecidableRel A]

private theorem out_internal_one_ten (S T : Finset V) (v a : V)
    (hA : IsTournament A) (hS : S ⊆ inNeighbors A v) (hT : T ⊆ outNeighbors A v)
    (hTC : T.card = 8) (hDegree : (outNeighbors A a).card = 10)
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

theorem unbalanced_ten_repair (hA : IsTournament A)
    (hOut : ∀ a, (outNeighbors A a).card = 10)
    (hIn : ∀ a, (inNeighbors A a).card = 10)
    (v : V) (S T : Finset V) (hS : S ⊆ inNeighbors A v) (hT : T ⊆ outNeighbors A v)
    (hSC : S.card = 3) (hTC : T.card = 8)
    (hSE : ∀ a ∈ S, outNeighbors A a = S.filter (A a) ∪ insert v T)
    (hST : ∀ a ∈ S, ∀ b ∈ T, A a b) :
    ∃ x, CanSplit A x := by
  have hNonempty := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨x,hx⟩ := hNonempty
  have hOutOne (a : V) (ha : a ∈ S) : (S.filter (A a)).card = 1 :=
    out_internal_one_ten A S T v a hA hS hT hTC (hOut a) (hSE a ha)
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
  have hXOut : outNeighbors A x = insert y (insert v T) := by
    rw [hSE x hx, hy, singleton_union]
  have hzI : z ∈ inNeighbors A x := mem_filter.mpr ⟨mem_univ _,hZX⟩
  let J₀ := (inNeighbors A x).erase z
  have hJ₀Card : J₀.card = 9 := by rw [card_erase_of_mem hzI,hIn x]
  have hyO : y ∈ outNeighbors A x := by rw [hXOut]; exact mem_insert_self _ _
  have hvO : v ∈ outNeighbors A x := by rw [hXOut]; simp
  have hTsub : T ⊆ outNeighbors A x := by rw [hXOut]; exact subset_insert _ _ |>.trans (subset_insert _ _)
  have hAway (a : V) (ha : a ∈ J₀) : a ∉ S ∧ a ∉ T ∧ a ≠ v := by
    obtain ⟨haZ,haI⟩ := mem_erase.mp ha
    have hAIn := (mem_filter.mp haI).2
    have hnotS : a ∉ S := by
      intro hh
      rcases hSList a hh with he | he | he
      · exact hA.irrefl x (he ▸ hAIn)
      · exact hA.asymm A hyS.2 (he ▸ hAIn)
      · exact haZ he
    have hnotV : a ≠ v := fun he => (hA.asymm A (mem_filter.mp hvO).2) (he ▸ hAIn)
    have hnotT : a ∉ T := fun hh =>
      disjoint_left.mp (split_disjoint_neighbors A hA x) haI (hTsub hh)
    exact ⟨hnotS,hnotT,hnotV⟩
  have hW : ∃ w ∈ J₀, A v w := by
    obtain ⟨w, hw⟩ := card_pos.mp (show 0 < P.card by omega)
    have hwv : A v w := (mem_filter.mp (mem_sdiff.mp hw).1).2
    have hwT : w ∉ T := (mem_sdiff.mp hw).2
    have hwS : w ∉ S := fun h => hA.asymm A hwv (mem_filter.mp (hS h)).2
    have hwNe : w ≠ v := fun h => hA.irrefl v (h ▸ hwv)
    refine ⟨w,mem_erase.mpr ⟨fun h => hwS (h.symm ▸ hzS.1),?_⟩,hwv⟩
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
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
  obtain ⟨w,hw,hwv,e,he⟩ :=
    eight_residual_choice A hA hOut hIn v S T J₀ hS hT hSC hTC hJ₀Card hST hAway hSE hW
  have hwI : w ∈ inNeighbors A x := (mem_erase.mp hw).2
  have hwz : w ≠ z := (mem_erase.mp hw).1
  have hZv : y ≠ v := fun h => hA.irrefl v (mem_filter.mp (hS (h ▸ hyS.1))).2
  have hYnot : y ∉ T := fun h => disjoint_left.mp (split_disjoint_neighbors A hA v) (hS hyS.1) (hT h)
  have hvnot : v ∉ T := fun h => hA.irrefl v (mem_filter.mp (hT h)).2
  let J := J₀.erase w
  have hJ (a : V) (ha : a ∈ J) : a ∈ inNeighbors A x ∧ a ≠ z ∧ a ≠ w := by
    have h1 := mem_erase.mp ha
    have h2 := mem_erase.mp h1.2
    exact ⟨h2.2,h2.1,h1.1⟩
  let p : Fin 2 ↪ inNeighbors A x := ⟨![⟨z,hzI⟩,⟨w,hwI⟩],by
    intro i j he
    have hh := congrArg Subtype.val he
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]⟩
  let q : Fin 2 ↪ outNeighbors A x := ⟨![⟨y,hyO⟩,⟨v,hvO⟩],by
    intro i j he
    have hh := congrArg Subtype.val he
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]⟩
  have hSource (a : inNeighbors A x) : a ∉ Set.range p ↔ a.val ∈ J := by
    have hEq : a ∈ Set.range p ↔ a.val = z ∨ a.val = w := by
      constructor
      · rintro ⟨i,rfl⟩
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (h|h)
        · exact ⟨0,Subtype.ext h.symm⟩
        · exact ⟨1,Subtype.ext h.symm⟩
    rw [hEq]
    simp only [J, J₀, mem_erase, a.property, and_true, not_or]
    tauto
  have hTarget (b : outNeighbors A x) : b ∉ Set.range q ↔ b.val ∈ T := by
    have hEq : b ∈ Set.range q ↔ b.val = y ∨ b.val = v := by
      constructor
      · rintro ⟨i,rfl⟩
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (h|h)
        · exact ⟨0,Subtype.ext h.symm⟩
        · exact ⟨1,Subtype.ext h.symm⟩
    have hb : b.val ∈ insert y (insert v T) := by
      rw [← hXOut]
      exact b.property
    simp only [mem_insert] at hb
    rw [hEq]
    constructor
    · intro hn
      exact hb.elim (fun h => (hn (Or.inl h)).elim)
        (fun h => h.elim (fun h => (hn (Or.inr h)).elim) id)
    · intro h ht
      exact ht.elim (fun he => hYnot (he ▸ h)) (fun he => hvnot (he ▸ h))
  have hJsub : J ⊆ inNeighbors A x := fun a ha => (hJ a ha).1
  refine ⟨x,complete_residual_pairing A x 2 p q ?_ J T hSource hTarget hJsub hTsub e he⟩
  intro i
  fin_cases i
  · exact hA.asymm A hYZ
  · exact hA.asymm A hwv

end DegreeTen
end DirectedPacking

#print axioms DirectedPacking.DegreeTen.unbalanced_ten_repair
