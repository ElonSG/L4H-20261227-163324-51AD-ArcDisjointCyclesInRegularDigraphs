import EightHall
import PairingBudget

namespace DirectedPacking
namespace DegreeTen

open Finset DegreeSeven DegreeEight

variable {V : Type} [Fintype V] [DecidableEq V]
variable (A : V → V → Prop) [DecidableRel A]

theorem out_target_bound (S R : Finset V)
    (hDis : Disjoint S R) (hR : ∀ a ∈ S, ∀ b ∈ R, A a b)
    (hDegree : ∀ a, (outNeighbors A a).card = 10) :
    (∑ a ∈ S, (S.filter (A a)).card) + S.card*R.card ≤ 10*S.card := by
  have hP (a : V) (ha : a ∈ S) : (S.filter (A a)).card + R.card ≤ 10 := by
    have hD : Disjoint (S.filter (A a)) R :=
      disjoint_of_subset_left (filter_subset _ _) hDis
    rw [← card_union_of_disjoint hD, ← hDegree a]
    exact card_le_card <| union_subset
      (fun b hb => mem_filter.mpr ⟨mem_univ b, (mem_filter.mp hb).2⟩)
      (fun b hb => mem_filter.mpr ⟨mem_univ b,hR a ha b hb⟩)
  have hh := Finset.sum_le_sum (s := S) (fun a ha => hP a ha)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
    Nat.nsmul_eq_mul] at hh
  change (∑ a ∈ S, (S.filter (A a)).card) + S.card*R.card ≤ S.card*10 at hh
  rw [mul_comm S.card 10] at hh
  exact hh

private theorem out_target_saturated (S R : Finset V)
    (hDis : Disjoint S R) (hR : ∀ a ∈ S, ∀ b ∈ R, A a b)
    (hDegree : ∀ a, (outNeighbors A a).card = 10)
    (hExact : (∑ a ∈ S, (S.filter (A a)).card) + S.card*R.card = 10*S.card) :
    ∀ a ∈ S, outNeighbors A a = S.filter (A a) ∪ R := by
  intro a ha
  let B (c : V) := S.filter (A c) ∪ R
  have hB (c : V) (hc : c ∈ S) : B c ⊆ outNeighbors A c :=
    union_subset (fun b hb => mem_filter.mpr ⟨mem_univ b,(mem_filter.mp hb).2⟩)
      (fun b hb => mem_filter.mpr ⟨mem_univ b,hR c hc b hb⟩)
  apply (eq_of_subset_of_card_le (hB a ha) ?_).symm
  by_contra! hn
  have hLt : (∑ c ∈ S, (B c).card) < ∑ c ∈ S, (outNeighbors A c).card := by
    exact Finset.sum_lt_sum (fun c hc => card_le_card (hB c hc)) ⟨a,ha,hn⟩
  have hCards (c : V) : (B c).card = (S.filter (A c)).card + R.card :=
    card_union_of_disjoint (disjoint_of_subset_left (filter_subset _ _) hDis)
  simp_rw [hCards, hDegree] at hLt
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
    Nat.nsmul_eq_mul] at hLt
  change (∑ a ∈ S, (S.filter (A a)).card) + S.card*R.card < S.card*10 at hLt
  rw [mul_comm S.card 10, hExact] at hLt
  exact (lt_irrefl _ hLt)



theorem hall_shortage_shapes_ten
    (hA : IsTournament A)
    (hOut : ∀ a, (outNeighbors A a).card = 10)
    (hIn : ∀ a, (inNeighbors A a).card = 10)
    (v : V) (S T : Finset V) (hS : S ⊆ inNeighbors A v) (hT : T ⊆ outNeighbors A v)
    (hEleven : S.card+T.card = 11)
    (hST : ∀ a ∈ S, ∀ b ∈ T, A a b) :
    (S.card = 3 ∧ T.card = 8 ∧
      (∀ a ∈ S, outNeighbors A a = S.filter (A a) ∪ insert v T)) ∨
    (S.card = 4 ∧ T.card = 7) ∨ (S.card = 5 ∧ T.card = 6) ∨ (S.card = 6 ∧ T.card = 5) ∨ (S.card = 7 ∧ T.card = 4) ∨ (S.card = 8 ∧ T.card = 3) := by
  have hDis := split_disjoint_neighbors A hA v
  have hSv : v ∉ S := fun h => hA.irrefl v ((mem_filter.mp (hS h)).2)
  have hTv : v ∉ T := fun h => hA.irrefl v ((mem_filter.mp (hT h)).2)
  have hSR : Disjoint S (insert v T) := by
    rw [disjoint_left]
    intro a ha hb
    rcases mem_insert.mp hb with rfl | ht
    · exact hSv ha
    · exact disjoint_left.mp hDis (hS ha) (hT ht)
  have hTR : Disjoint T (insert v S) := by
    rw [disjoint_left]
    intro a ha hb
    rcases mem_insert.mp hb with rfl | hs
    · exact hTv ha
    · exact disjoint_left.mp hDis (hS hs) (hT ha)
  have hSAll (a : V) (ha : a ∈ S) (b : V) (hb : b ∈ insert v T) : A a b := by
    rcases mem_insert.mp hb with rfl | ht
    · exact (mem_filter.mp (hS ha)).2
    · exact hST a ha b ht
  have hTAll (b : V) (hb : b ∈ T) (a : V) (ha : a ∈ insert v S) : A a b := by
    rcases mem_insert.mp ha with rfl | hs
    · exact (mem_filter.mp (hT hb)).2
    · exact hST a hs b hb
  let revA (a b : V) := A b a
  have hRev : IsTournament revA := by
    refine ⟨hA.irrefl, ?_⟩
    intro a b hne
    exact hA.opposite b a hne.symm
  have hLS := out_target_bound A S (insert v T) hSR hSAll hOut
  have hLT := out_target_bound revA T (insert v S) hTR hTAll hIn
  have hDS := DegreeSix.tournament_internal_edges A hA S
  have hDT := DegreeSix.tournament_internal_edges revA hRev T
  rw [card_insert_of_notMem hTv] at hLS
  rw [card_insert_of_notMem hSv] at hLT
  have hC1 : S.card ≤ 10 := (card_le_card hS).trans_eq (hIn v)
  have hC2 : T.card ≤ 10 := (card_le_card hT).trans_eq (hOut v)
  have arithmetic (s t p q : ℕ) (hs : s ≤ 10) (ht : t ≤ 10) (hsum : s+t=11)
      (hps : 2*p = s*(s-1)) (hqt : 2*q = t*(t-1))
      (hp : p+s*(t+1) ≤ 10*s) (hq : q+t*(s+1) ≤ 10*t) :
      s=3 ∧ t=8 ∨ s=4 ∧ t=7 ∨ s=5 ∧ t=6 ∨ s=6 ∧ t=5 ∨ s=7 ∧ t=4 ∨ s=8 ∧ t=3 := by
    interval_cases s <;> interval_cases t <;> omega
  rcases arithmetic _ _ _ _ hC1 hC2 hEleven hDS hDT hLS hLT with ⟨hS3,hT8⟩ | h
  · have hSE : (∑ a ∈ S, (S.filter (A a)).card) + S.card*(insert v T).card = 10*S.card := by
      rw [card_insert_of_notMem hTv, hS3, hT8]
      rw [hS3] at hDS
      omega
    exact Or.inl ⟨hS3,hT8,out_target_saturated A S (insert v T) hSR hSAll hOut hSE⟩
  · exact Or.inr h

end DegreeTen
end DirectedPacking

#print axioms DirectedPacking.DegreeTen.hall_shortage_shapes_ten
