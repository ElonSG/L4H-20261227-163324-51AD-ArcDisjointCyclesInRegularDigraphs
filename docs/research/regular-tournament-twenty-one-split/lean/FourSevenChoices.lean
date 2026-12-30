import FourSevenMatching

namespace DirectedPacking
namespace DegreeTen

open Finset DegreeSeven

variable {V : Type} [Fintype V] [DecidableEq V]
variable (A : V → V → Prop) [DecidableRel A]

theorem choose_four_seven_sources (hA : IsTournament A)
    (hOut : ∀ a, (outNeighbors A a).card = 10)
    (hIn : ∀ a, (inNeighbors A a).card = 10)
    (v : V) (S T J : Finset V) (hS : S ⊆ inNeighbors A v) (hT : T ⊆ outNeighbors A v)
    (hSC : S.card = 4) (hTC : T.card = 7) (hJC : J.card = 9)
    (hST : ∀ a ∈ S, ∀ b ∈ T, A a b)
    (hAway : ∀ a ∈ J, a ∉ S ∧ a ∉ T ∧ a ≠ v)
    (x j k : V) (hx : x ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (hxj : x ≠ j) (hxk : x ≠ k) (hjk : j ≠ k)
    (hInto : ∀ a ∈ J, A a x ∧ A a j)
    (hASeed : ∃ a ∈ J, A k a)
    (hWSeed : ∀ a : V, ∃ w ∈ J, A v w ∧ w ≠ a) :
    ∃ a ∈ J, ∃ w ∈ J, A k a ∧ A v w ∧ w ≠ a ∧
      ∃ e : (J.erase a).erase w ≃ T, ∀ b, ¬ A b.val (e b).val := by
  classical
  let full (b : V) := ∀ t ∈ T, A b t
  let H := J.filter full
  have hBudget : 2*(10*T.card) ≤ T.card*(T.card-1)+2*(T.card*(S.card+1))+2*14 := by rw [hSC,hTC]
  have hFew := forbidden_pairs_bound A 10 14 hA hIn v S T J hS hT hBudget hST hAway
  have hPhys := (physical_forbidden_count A J T).trans_le hFew
  have hH : H.card ≤ 2 := by
    have hc := (rectangle_card_bound A J T H T (filter_subset _ _) (Subset.rfl) (fun a ha => (mem_filter.mp ha).2)).trans hFew
    rw [hTC] at hc
    omega
  have hSV : ∀ a ∈ S, a ≠ v := fun a ha he => hA.irrefl v (he ▸ (mem_filter.mp (hS ha)).2)
  have hSTDis : Disjoint S T := disjoint_of_subset_left hS
    (disjoint_of_subset_right hT (split_disjoint_neighbors A hA v))
  have hNoT : ∀ a ∈ S, a ∉ T := fun a ha => disjoint_left.mp hSTDis ha
  have hVnotT : v ∉ T := fun ht => hA.irrefl v (mem_filter.mp (hT ht)).2
  have hCommon (b : V) (hb : b ∈ J) (Q : Finset V) (hQ : Q ⊆ T)
      (hbQ : ∀ a ∈ Q, A b a) :
      insert x (insert j Q) ⊆ outNeighbors A b := by
    intro a ha
    simp only [mem_insert] at ha
    rcases ha with rfl | rfl | ha
    · exact mem_filter.mpr ⟨mem_univ _,(hInto b hb).1⟩
    · exact mem_filter.mpr ⟨mem_univ _,(hInto b hb).2⟩
    · exact mem_filter.mpr ⟨mem_univ _,hbQ a ha⟩
  have appendFull (b c : V) (hb : b ∈ J) (hbT : full b)
      (hcX : c ≠ x) (hcJ : c ≠ j) (hcT : c ∉ T) (hbc : A b c) :
      outNeighbors A b = insert c (insert x (insert j T)) := by
    have hSub : insert c (insert x (insert j T)) ⊆ outNeighbors A b := by
      intro a ha
      exact (mem_insert.mp ha).elim (fun he => mem_filter.mpr ⟨mem_univ _,he.symm ▸ hbc⟩)
        (fun he => hCommon b hb T Subset.rfl hbT he)
    apply (eq_of_subset_of_card_le hSub ?_).symm
    rw [card_insert_of_notMem (by simp [hcX,hcJ,hcT]),
      card_insert_of_notMem (by simp [hxj,hNoT x hx]),card_insert_of_notMem (hNoT j hj),hTC,hOut b]
  have hNoOutside (b b' c : V) (hb : b ∈ J) (hb' : b' ∈ J) (hbFull : full b)
      (hcX : c ≠ x) (hcJ : c ≠ j) (hcT : c ∉ T) (hn : b' ≠ c) (hbc : A b c) :
      ¬ A b b' := by
    intro he
    have hh : b' ∈ outNeighbors A b := mem_filter.mpr ⟨mem_univ _,he⟩
    rw [appendFull b c hb hbFull hcX hcJ hcT hbc] at hh
    simp only [mem_insert] at hh
    obtain ⟨hS',hT',_⟩ := hAway b' hb'
    rcases hh with he | he | he | he
    · exact hn he
    · exact hS' (he.symm ▸ hx)
    · exact hS' (he.symm ▸ hj)
    · exact hT' he
  have hvX : v ≠ x := (hSV x hx).symm
  have hvJ : v ≠ j := (hSV j hj).symm
  have hkX : k ≠ x := hxk.symm
  have hkJ : k ≠ j := hjk.symm
  have hKV : k ≠ v := hSV k hk
  have hFullEither (b : V) (hb : b ∈ J) (hbT : full b) : A v b ∨ A k b := by
    by_contra! hn
    have hBv := (hA.opposite v b (hAway b hb).2.2.symm).mp hn.1
    have hBk := (hA.opposite k b (fun he => (hAway b hb).1 (he ▸ hk))).mp hn.2
    have hInK : k ∈ outNeighbors A b := mem_filter.mpr ⟨mem_univ _,hBk⟩
    rw [appendFull b v hb hbT hvX hvJ hVnotT hBv] at hInK
    simp [hKV,hkX,hkJ,hNoT k hk] at hInK
  have hFullNoTwo (b b' : V) (hb : b ∈ J) (hb' : b' ∈ J) (hbT : full b) (hbT' : full b')
      (hNe : b ≠ b') (c : V) (hcX : c ≠ x) (hcJ : c ≠ j) (hcT : c ∉ T)
      (hc : ∀ a ∈ J, a ≠ c) : A c b ∨ A c b' := by
    by_contra! hn
    have hbc := (hA.opposite c b (hc b hb).symm).mp hn.1
    have hb'c := (hA.opposite c b' (hc b' hb').symm).mp hn.2
    have hN := hNoOutside b b' c hb hb' hbT hcX hcJ hcT (hc b' hb') hbc
    have hN' := hNoOutside b' b c hb' hb hbT' hcX hcJ hcT (hc b hb) hb'c
    exact hN' ((hA.opposite b b' hNe).mp hN)
  have make (a w : V) (ha : a ∈ J) (hw : w ∈ J) (hKa : A k a) (hVw : A v w) (hwa : w ≠ a)
      (hRow : ∀ b ∈ J, full b → b=a ∨ b=w)
      (hPair : ∀ P Q : Finset V, P ⊆ J → Q ⊆ T → P.card=2 → Q.card=6 →
        (∀ a ∈ P, ∀ b ∈ Q, A a b) → a∈P ∨ w∈P) :
      ∃ a ∈ J, ∃ w ∈ J, A k a ∧ A v w ∧ w ≠ a ∧
        ∃ e : (J.erase a).erase w ≃ T, ∀ b, ¬ A b.val (e b).val :=
    ⟨a,ha,w,hw,hKa,hVw,hwa,erase_two_completes_seven A hA hIn v S T J hS hT hSC hTC hJC
      hST hAway a w ha hw hwa hRow hPair⟩
  by_cases hFull : ∃ b ∈ J, full b
  · obtain ⟨b,hb,hbT⟩ := hFull
    have hbH : b ∈ H := mem_filter.mpr ⟨hb,hbT⟩
    have pair_of_full (P Q : Finset V) (hP : P ⊆ J) (hQ : Q ⊆ T)
        (hPC : P.card=2) (hQC : Q.card=6) (hPQ : ∀ a ∈ P, ∀ b ∈ Q, A a b) : b ∈ P := by
      have he := obstruction_sources_share A J T {b} T P Q
        (singleton_subset_iff.mpr hb) Subset.rfl hP hQ
        (fun a ha t ht => (mem_singleton.mp ha).symm ▸ hbT t ht) hPQ hPhys
        (Or.inl ⟨card_singleton _,hTC⟩) ⟨hPC,hQC⟩
      exact he (mem_singleton_self _)
    by_cases hOther : ∃ b' ∈ H, b' ≠ b
    · obtain ⟨b',hb'H,hNe⟩ := hOther
      obtain ⟨hb',hbT'⟩ := mem_filter.mp hb'H
      have hBoth : H = {b,b'} := by
        apply (eq_of_subset_of_card_le ?_ ?_).symm
        · intro a ha
          simp only [mem_insert,mem_singleton] at ha
          exact ha.elim (fun he => he.symm ▸ hbH) (fun he => he.symm ▸ hb'H)
        · rw [card_insert_of_notMem (by simpa only [mem_singleton] using hNe.symm),card_singleton]
          exact hH
      have hPairBoth (a w : V) (he : a=b ∧ w=b' ∨ a=b' ∧ w=b)
          (P Q : Finset V) (hP : P ⊆ J) (hQ : Q ⊆ T)
          (hPC : P.card=2) (hQC : Q.card=6) (hPQ : ∀ a ∈ P, ∀ b ∈ Q, A a b) : a∈P ∨ w∈P := by
        have hs := pair_of_full P Q hP hQ hPC hQC hPQ
        rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact Or.inl hs
        · exact Or.inr hs
      have hWhich (c : V) (hc : c ∈ J) (hcF : full c) : c=b ∨ c=b' := by
        have hh : c ∈ H := mem_filter.mpr ⟨hc,hcF⟩
        simpa only [hBoth,mem_insert,mem_singleton] using hh
      have hEitherV := hFullNoTwo b b' hb hb' hbT hbT' hNe.symm v hvX hvJ hVnotT
        (fun c hc => (hAway c hc).2.2)
      have hEitherK := hFullNoTwo b b' hb hb' hbT hbT' hNe.symm k hkX hkJ (hNoT k hk)
        (fun c hc he => (hAway c hc).1 (he.symm ▸ hk))
      have hAssign : A k b ∧ A v b' ∨ A k b' ∧ A v b := by
        have hEither := hFullEither b hb hbT
        have hEither' := hFullEither b' hb' hbT'
        tauto
      rcases hAssign with ⟨hkB,hvB'⟩ | ⟨hkB',hvB⟩
      · exact make b b' hb hb' hkB hvB' hNe hWhich (hPairBoth _ _ (Or.inl ⟨rfl,rfl⟩))
      · exact make b' b hb' hb hkB' hvB hNe.symm
          (fun c hc he => (hWhich c hc he).symm) (hPairBoth _ _ (Or.inr ⟨rfl,rfl⟩))
    · have hOnly (c : V) (hc : c ∈ J) (hC : full c) : c=b := by
        by_contra! hn
        exact hOther ⟨c,mem_filter.mpr ⟨hc,hC⟩,hn⟩
      by_cases hKb : A k b
      · obtain ⟨w,hw,hwV,hwNe⟩ := hWSeed b
        exact make b w hb hw hKb hwV hwNe (fun c hc hF => Or.inl (hOnly c hc hF))
          (fun P Q hp hq hc hd h => Or.inl (pair_of_full P Q hp hq hc hd h))
      · have hVb := (hFullEither b hb hbT).resolve_right hKb
        obtain ⟨a,ha,hKa⟩ := hASeed
        have hne : b ≠ a := fun he => hKb (he.symm ▸ hKa)
        exact make a b ha hb hKa hVb hne (fun c hc hF => Or.inr (hOnly c hc hF))
          (fun P Q hp hq hc hd h => Or.inr (pair_of_full P Q hp hq hc hd h))
  · have hNoRow (a w : V) (c : V) (hc : c ∈ J) (he : full c) : c=a ∨ c=w :=
      (hFull ⟨c,hc,he⟩).elim
    by_cases hBad : ∃ P Q : Finset V, P ⊆ J ∧ Q ⊆ T ∧ P.card=2 ∧ Q.card=6 ∧
        ∀ a ∈ P, ∀ b ∈ Q, A a b
    · obtain ⟨P,Q,hP,hQ,hPC,hQC,hPQ⟩ := hBad
      have hSome : ∃ c ∈ P, A k c ∨ A v c := by
        by_contra! hn
        have hRx : x ∉ Q := fun he => hNoT x hx (hQ he)
        have hRj : j ∉ Q := fun he => hNoT j hj (hQ he)
        have hRk : k ∉ Q := fun he => hNoT k hk (hQ he)
        have hRv : v ∉ Q := fun he => hVnotT (hQ he)
        have hCnt : Disjoint P (insert v (insert k (insert x (insert j Q)))) := by
          rw [disjoint_left]
          intro a ha hm
          obtain ⟨haS,haT,haV⟩ := hAway a (hP ha)
          simp only [mem_insert] at hm
          rcases hm with he | he | he | he | he
          · exact haV he
          · exact haS (he.symm ▸ hk)
          · exact haS (he.symm ▸ hx)
          · exact haS (he.symm ▸ hj)
          · exact haT (hQ he)
        have hAll (a : V) (ha : a ∈ P) (c : V)
            (hc : c ∈ insert v (insert k (insert x (insert j Q)))) : A a c := by
          simp only [mem_insert] at hc
          rcases hc with he | he | he | he | he
          · rw [he]
            exact (hA.opposite v a (hAway a (hP ha)).2.2.symm).mp (hn a ha).2
          · rw [he]
            exact (hA.opposite k a (fun he => (hAway a (hP ha)).1 (he ▸ hk))).mp (hn a ha).1
          · exact he.symm ▸ (hInto a (hP ha)).1
          · exact he.symm ▸ (hInto a (hP ha)).2
          · exact hPQ a ha c he
        have hBd := out_target_bound A P _ hCnt hAll hOut
        have hC := DegreeSix.tournament_internal_edges A hA P
        rw [card_insert_of_notMem (by simp [hKV.symm,hvX,hvJ,hRv]),
          card_insert_of_notMem (by simp [hkX,hkJ,hRk]),
          card_insert_of_notMem (by simp [hxj,hRx]),card_insert_of_notMem hRj,hPC,hQC] at hBd
        rw [hPC] at hC
        omega
      have hMust (R U : Finset V) (hR : R ⊆ J) (hU : U ⊆ T) (hRC : R.card=2)
          (hUC : U.card=6) (hRU : ∀ a ∈ R, ∀ b ∈ U, A a b) : P ⊆ R :=
        obstruction_sources_share A J T P Q R U hP hQ hR hU hPQ hRU hPhys
          (Or.inr ⟨hPC,hQC⟩) ⟨hRC,hUC⟩
      obtain ⟨c,hc,hKc | hVc⟩ := hSome
      · obtain ⟨w,hw,hVw,hne⟩ := hWSeed c
        exact make c w (hP hc) hw hKc hVw hne (hNoRow c w)
          (fun R U hr hu hc' hd h => Or.inl (hMust R U hr hu hc' hd h hc))
      · by_cases hKc : A k c
        · obtain ⟨w,hw,hVw,hne⟩ := hWSeed c
          exact make c w (hP hc) hw hKc hVw hne (hNoRow c w)
            (fun R U hr hu hc' hd h => Or.inl (hMust R U hr hu hc' hd h hc))
        · obtain ⟨a,ha,hKa⟩ := hASeed
          have hne : c ≠ a := fun he => hKc (he.symm ▸ hKa)
          exact make a c ha (hP hc) hKa hVc hne (hNoRow a c)
            (fun R U hr hu hc' hd h => Or.inr (hMust R U hr hu hc' hd h hc))
    · obtain ⟨a,ha,hKa⟩ := hASeed
      obtain ⟨w,hw,hVw,hne⟩ := hWSeed a
      exact make a w ha hw hKa hVw hne (hNoRow a w)
        (fun P Q hp hq hc hd h => (hBad ⟨P,Q,hp,hq,hc,hd,h⟩).elim)

end DegreeTen
end DirectedPacking

#print axioms DirectedPacking.DegreeTen.choose_four_seven_sources
