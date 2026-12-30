import SplitSixCounts

namespace DirectedPacking
namespace DegreeSeven

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
variable (A : V → V → Prop) [DecidableRel A]

/-- An in-degree budget bounds the forbidden pairs between the remaining
incoming and outgoing vertices. -/
theorem forbidden_pairs_bound (degree cap : ℕ) (hA : IsTournament A)
    (hIn : ∀ a, (inNeighbors A a).card = degree)
    (v : V) (S T J : Finset V) (hS : S ⊆ inNeighbors A v) (hT : T ⊆ outNeighbors A v)
    (hBudget : 2*(degree*T.card) ≤ T.card*(T.card-1) + 2*(T.card*(S.card+1)) + 2*cap)
    (hST : ∀ a ∈ S, ∀ b ∈ T, A a b)
    (hJ : ∀ a ∈ J, a ∉ S ∧ a ∉ T ∧ a ≠ v) :
    ((univ : Finset (J × T)).filter (fun p => A p.1.val p.2.val)).card ≤ cap := by
  classical
  let Q := insert v (S ∪ T)
  have hSTDis : Disjoint S T := disjoint_of_subset_left hS (disjoint_of_subset_right hT (split_disjoint_neighbors A hA v))
  have hVS : v ∉ S := fun h => hA.irrefl v (mem_filter.mp (hS h)).2
  have hVT : v ∉ T := fun h => hA.irrefl v (mem_filter.mp (hT h)).2
  have hQ (p : V) : p ∈ Q ↔ p = v ∨ p ∈ S ∨ p ∈ T := by simp [Q]
  have hDis : Disjoint Q J := by
    rw [disjoint_left]
    intro a ha haJ
    obtain ⟨h1,h2,h3⟩ := hJ a haJ
    exact (hQ a).mp ha |>.elim h3 (fun h => h.elim h1 h2)
  have hKnown (b : V) (hb : b ∈ T) :
      (Q.filter (fun a => A a b)).card = (T.filter (fun a => A a b)).card+(S.card+1) := by
    have he : Q.filter (fun a => A a b) = (T.filter (fun a => A a b)) ∪ insert v S := by
      ext a
      simp only [mem_filter,mem_union,mem_insert,hQ]
      constructor
      · rintro ⟨ha,hab⟩
        rcases ha with he | he | he
        · exact Or.inr (Or.inl he)
        · exact Or.inr (Or.inr he)
        · exact Or.inl ⟨he,hab⟩
      · rintro (⟨ha,hab⟩ | h)
        · exact ⟨Or.inr (Or.inr ha),hab⟩
        · rcases h with rfl | ha
          · exact ⟨Or.inl rfl,(mem_filter.mp (hT hb)).2⟩
          · exact ⟨Or.inr (Or.inl ha),hST a ha b hb⟩
    have heDis : Disjoint (T.filter fun a => A a b) (insert v S) := by
      rw [disjoint_left]
      intro a ha hg
      have ht := (mem_filter.mp ha).1
      rcases mem_insert.mp hg with rfl | hs
      · exact hVT ht
      · exact disjoint_left.mp hSTDis hs ht
    rw [he,card_union_of_disjoint heDis,card_insert_of_notMem hVS]
  have hSum (b : V) (hb : b ∈ T) :
      (T.filter (fun a => A a b)).card + (S.card+1) + (J.filter (fun a => A a b)).card ≤ degree := by
    rw [← hKnown b hb, ← card_union_of_disjoint (disjoint_of_subset_left (filter_subset _ _) (disjoint_of_subset_right (filter_subset _ _) hDis))]
    rw [← hIn b]
    apply card_le_card
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _,(mem_union.mp ha).elim (fun h => (mem_filter.mp h).2)
      (fun h => (mem_filter.mp h).2)⟩
  have hs := Finset.sum_le_sum (s := T) (fun b hb => hSum b hb)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,
    Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at hs
  have hTT := DegreeSix.tournament_internal_edges (fun a b => A b a)
    (⟨hA.irrefl,fun a b h => hA.opposite b a h.symm⟩ : IsTournament (fun a b => A b a)) T
  rw [mul_comm T.card degree] at hs
  have hBound : (∑ b ∈ T, (J.filter (fun a => A a b)).card) ≤ cap := by omega
  have heq : ((univ : Finset (J × T)).filter (fun p => A p.1.val p.2.val)).card =
      ∑ b ∈ T, (J.filter (fun a => A a b)).card := by
    rw [card_filter,Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    let g (b : V) : ℕ := ∑ a : J, if A a.val b then 1 else 0
    change (∑ b : T, g b.val) = ∑ b ∈ T, (J.filter (fun a => A a b)).card
    have hsum : (∑ b : T, g b.val) = ∑ b ∈ T, g b := by
      simpa only [Finset.attach_eq_univ] using (Finset.sum_attach T g)
    rw [hsum]
    apply Finset.sum_congr rfl
    intro b _
    rw [card_filter]
    simpa only [Finset.attach_eq_univ, g] using
      (Finset.sum_attach J (fun a => if A a b then (1 : ℕ) else 0))
  rw [heq]
  exact hBound

end DegreeSeven
end DirectedPacking

#print axioms DirectedPacking.DegreeSeven.forbidden_pairs_bound
