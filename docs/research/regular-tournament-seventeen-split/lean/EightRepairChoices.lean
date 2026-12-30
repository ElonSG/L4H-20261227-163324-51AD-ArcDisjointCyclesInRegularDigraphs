import EightCounts
import ResidualMatching

namespace DirectedPacking
namespace DegreeEight

open Finset DegreeSeven

variable {V : Type} [Fintype V] [DecidableEq V]
variable (A : V → V → Prop) [DecidableRel A]

/-- Among vertices outside the shores and centre, at most one points
to all five outgoing targets. -/
theorem full_row_unique_eight (hA : IsTournament A)
    (hIn : ∀ a, (inNeighbors A a).card = 8)
    (v : V) (S T : Finset V) (hS : S ⊆ inNeighbors A v) (hT : T ⊆ outNeighbors A v)
    (hSC : S.card = 4) (hTC : T.card = 5) (hST : ∀ a ∈ S, ∀ b ∈ T, A a b)
    {a b : V} (ha : a ∉ S ∧ a ∉ T ∧ a ≠ v) (hb : b ∉ S ∧ b ∉ T ∧ b ≠ v)
    (haT : ∀ t ∈ T, A a t) (hbT : ∀ t ∈ T, A b t) : a = b := by
  classical
  by_contra hn
  let J : Finset V := {a,b}
  have hJ : ∀ c ∈ J, c ∉ S ∧ c ∉ T ∧ c ≠ v := by
    intro c hc
    simp only [J, mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl <;> assumption
  have hBudget : 2*(8*T.card) ≤ T.card*(T.card-1)+2*(T.card*(S.card+1))+2*5 := by
    rw [hSC,hTC]
  have hFew := forbidden_pairs_bound A 8 5 hA hIn v S T J hS hT hBudget hST hJ
  have hFilter : ((univ : Finset (J × T)).filter (fun p => A p.1.val p.2.val)) = univ := by
    apply eq_univ_of_forall
    intro p
    have hp := p.1.property
    simp only [J,mem_insert,mem_singleton] at hp
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases hp with he | he
    · exact he.symm ▸ haT p.2.val p.2.property
    · exact he.symm ▸ hbT p.2.val p.2.property
  have hJC : J.card = 2 := by simp [J,hn]
  rw [hFilter,card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,hJC,hTC] at hFew
  omega

/-- Choose the two outside sources for the balanced repair. If a full
forbidden row exists, choose its source for one of these pairs. -/
theorem choose_outside_sources_eight (hA : IsTournament A)
    (hOut : ∀ a, (outNeighbors A a).card = 8)
    (hIn : ∀ a, (inNeighbors A a).card = 8)
    (v : V) (S T : Finset V) (hS : S ⊆ inNeighbors A v) (hT : T ⊆ outNeighbors A v)
    (hSC : S.card = 4) (hTC : T.card = 5) (hST : ∀ a ∈ S, ∀ b ∈ T, A a b)
    (x k j : V) (hx : x ∈ S) (hk : k ∈ S) (hj : j ∈ S)
    (hxk : x ≠ k) (hxj : x ≠ j) (hjk : j ≠ k)
    (hInto : ∀ a, a ∉ S → a ∉ T → a ≠ v → A a x ∧ A a j)
    (hExternal : ∃ a, A k a ∧ a ∉ S ∧ a ∉ T ∧ a ≠ v) :
    ∃ a w, (A k a ∧ a ∉ S ∧ a ∉ T ∧ a ≠ v) ∧
      (A v w ∧ w ∉ S ∧ w ∉ T ∧ w ≠ v) ∧ w ≠ a ∧
      ∀ b, b ∉ S → b ∉ T → b ≠ v → (∀ t ∈ T, A b t) → b = a ∨ b = w := by
  classical
  have hSDis : ∀ s ∈ S, s ∉ T := fun s hs ht =>
    disjoint_left.mp (split_disjoint_neighbors A hA v) (hS hs) (hT ht)
  have hSv : ∀ s ∈ S, s ≠ v := fun s hs he =>
    hA.irrefl v (he ▸ (mem_filter.mp (hS hs)).2)
  have hVT : v ∉ T := fun ht => hA.irrefl v (mem_filter.mp (hT ht)).2
  let P := outNeighbors A v \ T
  have hPC : P.card = 3 := by rw [card_sdiff_of_subset hT,hOut v,hTC]
  have pick (a : V) : ∃ w, A v w ∧ w ∉ S ∧ w ∉ T ∧ w ≠ v ∧ w ≠ a := by
    have hle : P.card - 1 ≤ (P.erase a).card := pred_card_le_card_erase
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (P.erase a).card by omega)
    obtain ⟨hwa,hw⟩ := mem_erase.mp hw
    obtain ⟨hw,hwT⟩ := mem_sdiff.mp hw
    have he := (mem_filter.mp hw).2
    exact ⟨w,he,fun hs => hA.asymm A he (mem_filter.mp (hS hs)).2,
      hwT,fun hh => hA.irrefl v (hh ▸ he),hwa⟩
  by_cases hFull : ∃ b, b ∉ S ∧ b ∉ T ∧ b ≠ v ∧ ∀ t ∈ T, A b t
  · obtain ⟨b,hbS,hbT,hbV,hbFull⟩ := hFull
    have hu (c : V) (hcS : c ∉ S) (hcT : c ∉ T) (hcV : c ≠ v)
        (hcFull : ∀ t ∈ T, A c t) : c = b :=
      full_row_unique_eight A hA hIn v S T hS hT hSC hTC hST
        ⟨hcS,hcT,hcV⟩ ⟨hbS,hbT,hbV⟩ hcFull hbFull
    by_cases hVb : A v b
    · obtain ⟨a,ha⟩ := hExternal
      by_cases hab : a = b
      · subst a
        obtain ⟨w,hw1,hw2,hw3,hw4,hw5⟩ := pick b
        exact ⟨b,w,ha,⟨hw1,hw2,hw3,hw4⟩,hw5,fun c h1 h2 h3 h4 => Or.inl (hu c h1 h2 h3 h4)⟩
      · exact ⟨a,b,ha,⟨hVb,hbS,hbT,hbV⟩,fun he => hab he.symm,fun c h1 h2 h3 h4 => Or.inr (hu c h1 h2 h3 h4)⟩
    · have hbV' : A b v := (hA.opposite v b hbV.symm).mp hVb
      have hkb : A k b := by
        apply (hA.opposite b k (fun he => hbS (he.symm ▸ hk))).mp
        intro hbk
        have hPair := hInto b hbS hbT hbV
        have hSub : insert k (insert x (insert j (insert v T))) ⊆ outNeighbors A b := by
          intro t ht
          simp only [mem_insert] at ht
          rcases ht with rfl | rfl | rfl | rfl | ht
          · exact mem_filter.mpr ⟨mem_univ _,hbk⟩
          · exact mem_filter.mpr ⟨mem_univ _,hPair.1⟩
          · exact mem_filter.mpr ⟨mem_univ _,hPair.2⟩
          · exact mem_filter.mpr ⟨mem_univ _,hbV'⟩
          · exact mem_filter.mpr ⟨mem_univ _,hbFull t ht⟩
        have hCard := card_le_card hSub
        have h1 : k ∉ insert x (insert j (insert v T)) := by
          simp [hxk.symm,hjk.symm,hSv k hk,hSDis k hk]
        have h2 : x ∉ insert j (insert v T) := by simp [hxj,hSv x hx,hSDis x hx]
        have h3 : j ∉ insert v T := by simp [hSv j hj,hSDis j hj]
        rw [card_insert_of_notMem h1,card_insert_of_notMem h2,card_insert_of_notMem h3,
          card_insert_of_notMem hVT,hTC,hOut b] at hCard
        omega
      obtain ⟨w,hw1,hw2,hw3,hw4,hw5⟩ := pick b
      exact ⟨b,w,⟨hkb,hbS,hbT,hbV⟩,⟨hw1,hw2,hw3,hw4⟩,hw5,fun c h1 h2 h3 h4 => Or.inl (hu c h1 h2 h3 h4)⟩
  · obtain ⟨a,ha⟩ := hExternal
    obtain ⟨w,hw1,hw2,hw3,hw4,hw5⟩ := pick a
    exact ⟨a,w,ha,⟨hw1,hw2,hw3,hw4⟩,hw5,fun b h1 h2 h3 h4 => (hFull ⟨b,h1,h2,h3,h4⟩).elim⟩

end DegreeEight
end DirectedPacking

#print axioms DirectedPacking.DegreeEight.choose_outside_sources_eight
