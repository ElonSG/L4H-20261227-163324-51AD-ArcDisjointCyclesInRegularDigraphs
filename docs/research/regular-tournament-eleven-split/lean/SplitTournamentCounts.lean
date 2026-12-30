import TargetCycles
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace DirectedPacking

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
variable (A : V → V → Prop) [DecidableRel A]

def outNeighbors (v : V) : Finset V := univ.filter (A v)

def inNeighbors (v : V) : Finset V := univ.filter (fun u => A u v)

structure IsTournament : Prop where
  irrefl : ∀ v, ¬ A v v
  opposite : ∀ a b, a ≠ b → (¬ A a b ↔ A b a)

omit [Fintype V] [DecidableEq V] [DecidableRel A] in
theorem IsTournament.asymm (hA : IsTournament A) {a b : V} (hab : A a b) : ¬ A b a := by
  intro hba
  have hne : a ≠ b := fun h => hA.irrefl b (h ▸ hab)
  exact ((hA.opposite a b hne).mpr hba) hab

omit [Fintype V] in
private theorem triangle_count_double (hA : IsTournament A) (S : Finset V) :
    2*(∑ a ∈ S, (S.filter (A a)).card) = S.card*(S.card-1) := by
  have hHand (a : V) (ha : a ∈ S) :
      (S.filter (A a)).card + (S.filter (fun b => A b a)).card = S.card-1 := by
    have he : (S.filter (A a)) ∪ (S.filter (fun b => A b a)) = S.erase a := by
      ext b
      simp only [mem_union, mem_filter, mem_erase]
      exact ⟨fun h => h.elim
        (fun ⟨hb,hab⟩ => ⟨fun hn => hA.irrefl a (hn ▸ hab),hb⟩)
        (fun ⟨hb,hba⟩ => ⟨fun hn => hA.irrefl a (hn ▸ hba),hb⟩),
        fun ⟨hne,hb⟩ => (em (A a b)).elim
          (fun hab => Or.inl ⟨hb,hab⟩)
          (fun hab => Or.inr ⟨hb,(hA.opposite a b hne.symm).mp hab⟩)⟩
    have hd : Disjoint (S.filter (A a)) (S.filter (fun b => A b a)) := by
      rw [disjoint_left]
      exact fun b hb hc => hA.asymm A (mem_filter.mp hb).2 (mem_filter.mp hc).2
    rw [← card_union_of_disjoint hd, he, card_erase_of_mem ha]
  have hs : (∑ a ∈ S, (S.filter (A a)).card) =
      ∑ a ∈ S, (S.filter (fun b => A b a)).card := by
    simp_rw [card_filter]
    rw [Finset.sum_comm]
  rw [two_mul]
  nth_rw 2 [hs]
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hHand, Finset.sum_const, nsmul_eq_mul,
    Nat.cast_id]

private theorem out_target_bound (S R : Finset V)
    (hDis : Disjoint S R) (hR : ∀ a ∈ S, ∀ b ∈ R, A a b)
    (hDegree : ∀ a, (outNeighbors A a).card = 5) :
    (∑ a ∈ S, (S.filter (A a)).card) + S.card*R.card ≤ 5*S.card := by
  have hP (a : V) (ha : a ∈ S) : (S.filter (A a)).card + R.card ≤ 5 := by
    have hD : Disjoint (S.filter (A a)) R :=
      disjoint_of_subset_left (filter_subset _ _) hDis
    rw [← card_union_of_disjoint hD, ← hDegree a]
    exact card_le_card <| union_subset
      (fun b hb => mem_filter.mpr ⟨mem_univ b, (mem_filter.mp hb).2⟩)
      (fun b hb => mem_filter.mpr ⟨mem_univ b,hR a ha b hb⟩)
  have hh := Finset.sum_le_sum (s := S) (fun a ha => hP a ha)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
    Nat.nsmul_eq_mul] at hh
  change (∑ a ∈ S, (S.filter (A a)).card) + S.card*R.card ≤ S.card*5 at hh
  rw [mul_comm S.card 5] at hh
  exact hh

private theorem out_target_saturated (S R : Finset V)
    (hDis : Disjoint S R) (hR : ∀ a ∈ S, ∀ b ∈ R, A a b)
    (hDegree : ∀ a, (outNeighbors A a).card = 5)
    (hExact : (∑ a ∈ S, (S.filter (A a)).card) + S.card*R.card = 5*S.card) :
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
  change (∑ a ∈ S, (S.filter (A a)).card) + S.card*R.card < S.card*5 at hLt
  rw [mul_comm S.card 5, hExact] at hLt
  exact (lt_irrefl _ hLt)

omit [DecidableEq V] in
theorem split_disjoint_neighbors (hA : IsTournament A) (v : V) :
    Disjoint (inNeighbors A v) (outNeighbors A v) := by
  rw [disjoint_left]
  exact fun b hb hc => hA.asymm A (mem_filter.mp hb).2 (mem_filter.mp hc).2

/-- A Hall obstruction at a 5-regular tournament vertex consists of
two three-element shores, with each external degree already saturated. -/
theorem hall_shortage_saturates_three
    (hA : IsTournament A)
    (hOut : ∀ a, (outNeighbors A a).card = 5)
    (hIn : ∀ a, (inNeighbors A a).card = 5)
    (v : V) (S T : Finset V) (hS : S ⊆ inNeighbors A v) (hT : T ⊆ outNeighbors A v)
    (hSix : S.card+T.card = 6)
    (hST : ∀ a ∈ S, ∀ b ∈ T, A a b) :
    S.card = 3 ∧ T.card = 3 ∧
      (∀ a ∈ S, outNeighbors A a = S.filter (A a) ∪ insert v T) ∧
      (∀ b ∈ T, inNeighbors A b = T.filter (fun a => A a b) ∪ insert v S) := by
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
  have hDS := triangle_count_double A hA S
  have hDT := triangle_count_double revA hRev T
  rw [card_insert_of_notMem hTv] at hLS
  rw [card_insert_of_notMem hSv] at hLT
  have hC1 : S.card ≤ 5 := (card_le_card hS).trans_eq (hIn v)
  have hC2 : T.card ≤ 5 := (card_le_card hT).trans_eq (hOut v)
  have hAns : S.card = 3 ∧ T.card = 3 := by
    have arithmetic (s t p q : ℕ) (hs : s ≤ 5) (ht : t ≤ 5) (hsum : s+t=6)
        (hps : 2*p = s*(s-1)) (hqt : 2*q = t*(t-1))
        (hp : p+s*(t+1) ≤ 5*s) (hq : q+t*(s+1) ≤ 5*t) : s=3 ∧ t=3 := by
      interval_cases s <;> interval_cases t <;> omega
    exact arithmetic _ _ _ _ hC1 hC2 hSix hDS hDT hLS hLT
  have hSE : (∑ a ∈ S, (S.filter (A a)).card) + S.card*(insert v T).card = 5*S.card := by
    rw [card_insert_of_notMem hTv, hAns.1, hAns.2]
    rw [hAns.1] at hDS
    omega
  have hTE : (∑ b ∈ T, (T.filter (revA b)).card) + T.card*(insert v S).card = 5*T.card := by
    rw [card_insert_of_notMem hSv, hAns.2, hAns.1]
    rw [hAns.2] at hDT
    omega
  exact ⟨hAns.1,hAns.2,out_target_saturated A S (insert v T) hSR hSAll hOut hSE,
    out_target_saturated revA T (insert v S) hTR hTAll hIn hTE⟩

end DirectedPacking

#print axioms DirectedPacking.hall_shortage_saturates_three
