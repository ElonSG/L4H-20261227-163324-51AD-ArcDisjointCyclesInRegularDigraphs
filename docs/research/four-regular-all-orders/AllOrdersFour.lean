import SparseDigons
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace DirectedPacking.Four

open Finset

section Splitting

variable {V : Type} [Fintype V] [DecidableEq V]
variable (A : V → V → Prop) [DecidableRel A]

theorem ordinary_split_to_predecessor
    (n : ℕ) (hn : 13 ≤ n)
    (hPrevious : FourRegularPackingBound (n - 1))
    (hCard : Fintype.card V = n)
    (hLoop : ∀ v, ¬ A v v)
    (hOut : ∀ v, (outNeighbors A v).card = 4)
    (hIn : ∀ v, (inNeighbors A v).card = 4)
    (hFew : Nat.card {v : V // ¬ Ordinary A v} ≤ 4) :
    PacksDirectedCycles A 10 := by
  classical
  have hOrd := exists_ordinary_split A hLoop hOut hIn (by
    rw [show Nat.card V = n from Nat.card_eq_fintype_card.trans hCard]
    omega)
  obtain ⟨x, hOrd, f, hf⟩ := hOrd
  let W := {z : V // z ≠ x}
  have hWC : Fintype.card W = n - 1 := by
    rw [show Fintype.card W = Fintype.card {z : V // z ≠ x} from rfl,
      Fintype.card_subtype_compl (fun z => z=x), Fintype.card_subtype_eq, hCard]
  apply packing_lifts_of_split A x f
  apply hPrevious W (splitAdj A x f) hWC
  · rintro a (h | ⟨u, hu, hv⟩)
    · exact hLoop a.val h
    · have hIn := (mem_filter.mp u.property).2
      have hOut := (mem_filter.mp (f u).property).2
      rw [hu] at hIn
      rw [hv] at hOut
      exact hOrd a.val hOut hIn
  · exact fun a => (split_out_degree A x (hLoop x) f hf a).trans (hOut a.val)
  · exact fun a => (split_in_degree A x (hLoop x) f hf a).trans (hIn a.val)

end Splitting

/-- The count expresses the entire cut without a regularity hypothesis. -/
theorem shortest_cycle_arc_bound
    (n girth outside interior crossing total : ℕ)
    (hOrder : girth + outside = n)
    (hPartition : total = girth + interior + 2 * crossing)
    (hDegree : interior + crossing ≤ 4 * outside)
    (hCross : 2 * crossing ≤ 4 * outside) :
    total + 5 * girth ≤ 6 * n := by
  omega

/-- The two crossing masks of a mixed vertex have at most three members in total. -/
theorem mixed_crossings {g : ℕ} [NeZero g] (hg : 3 ≤ g)
    (incoming outgoing : Finset (ZMod g))
    (hi : incoming.Nonempty) (ho : outgoing.Nonempty)
    (hShort : ∀ a ∈ incoming, ∀ b ∈ outgoing, b = a + 1 ∨ b = a + 2) :
    incoming.card + outgoing.card ≤ 3 := by
  classical
  obtain ⟨a, ha⟩ := hi
  obtain ⟨b, hb⟩ := ho
  have hOut : outgoing ⊆ {a + 1, a + 2} := by
    intro j hj
    simpa using hShort a ha j hj
  have hIn : incoming ⊆ {b - 1, b - 2} := by
    intro j hj
    rcases hShort j hj b hb with he | he
    · simp [he]
    · simp [he]
  have hcOut := (card_le_card hOut).trans card_le_two
  have hcIn := (card_le_card hIn).trans card_le_two
  by_contra! hSum
  obtain ⟨a₁, a₂, ha₁, ha₂, haNe⟩ := one_lt_card_iff.mp (by omega : 1 < incoming.card)
  obtain ⟨b₁, b₂, hb₁, hb₂, hbNe⟩ := one_lt_card_iff.mp (by omega : 1 < outgoing.card)
  have hTwo : (2 : ZMod g) ≠ 0 := by
    rw [show (2 : ZMod g) = ((2 : ℕ) : ZMod g) from rfl]
    exact fun h => (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) ((ZMod.natCast_eq_zero_iff _ _).mp h)
  rcases hShort a₁ ha₁ b₁ hb₁ with h11 | h11 <;>
    rcases hShort a₁ ha₁ b₂ hb₂ with h12 | h12 <;>
    rcases hShort a₂ ha₂ b₁ hb₁ with h21 | h21 <;>
    rcases hShort a₂ ha₂ b₂ hb₂ with h22 | h22
  all_goals first
    | exact hbNe (h11.trans h12.symm)
    | exact hbNe (h21.trans h22.symm)
    | exact haNe (add_right_cancel (h11.symm.trans h21))
    | exact hTwo (by linear_combination h11 - h12 - h21 + h22)
    | exact hTwo (by linear_combination -h11 + h12 + h21 - h22)

/-- A single deletion of a shortest cycle gives this linear bound. -/
theorem deletion_bound (n current remaining g : ℕ)
    (hPart : current = remaining + g)
    (hGirth : current + 5 * g ≤ 6 * n) : 6 * current ≤ 5 * remaining + 6 * n := by
  omega

theorem three_digon_bound (n r₁ r₂ r₃ : ℕ) (h : 21 ≤ n)
    (h₁ : 6 * (4*n - 6) ≤ 5*r₁ + 6*n)
    (h₂ : 6*r₁ ≤ 5*r₂ + 6*n) (h₃ : 6*r₂ ≤ 5*r₃ + 6*n) :
    2*n + 1 ≤ r₃ := by omega

theorem four_digon_bound (n r₁ r₂ : ℕ) (h : 18 ≤ n)
    (h₁ : 6 * (4*n - 8) ≤ 5*r₁ + 6*n) (h₂ : 6*r₁ ≤ 5*r₂ + 6*n) :
    2*n + 1 ≤ r₂ := by omega

theorem five_digon_bound (n r₁ : ℕ) (h : 18 ≤ n)
    (h₁ : 6 * (4*n - 10) ≤ 5*r₁ + 6*n) :
    2*n + 1 ≤ r₁ := by omega

theorem three_digon_edges_19_or_20 (n r₁ r₂ r₃ : ℕ) (h : n = 19 ∨ n = 20)
    (h₁ : 6 * (4*n - 6) ≤ 5*r₁ + 6*n)
    (h₂ : 6*r₁ ≤ 5*r₂ + 6*n) (h₃ : 6*r₂ ≤ 5*r₃ + 6*n) :
    2*n + 1 ≤ r₃ := by rcases h with rfl | rfl <;> omega

theorem all_orders_from_large_digon_case
    (hBase : ∀ n ≤ 18, FourRegularPackingBound n)
    (hMany : ∀ n, 19 ≤ n →
      ∀ (V : Type) [Fintype V] (A : V → V → Prop) [DecidableRel A],
        Fintype.card V = n → (∀ v, ¬ A v v) →
        (∀ v, (univ.filter (A v)).card = 4) →
        (∀ v, (univ.filter (fun u => A u v)).card = 4) →
        5 ≤ Nat.card {v : V // ¬ Ordinary A v} →
        PacksDirectedCycles A 10) :
    ∀ n, FourRegularPackingBound n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hsmall : n ≤ 18
      · exact hBase n hsmall
      · intro V _ A _ hCard hLoop hOut hIn
        classical
        by_cases hFew : Nat.card {v : V // ¬ Ordinary A v} ≤ 4
        · exact ordinary_split_to_predecessor A n (by omega) (ih (n-1) (by omega))
            hCard hLoop hOut hIn hFew
        · exact hMany n (by omega) V A hCard hLoop hOut hIn (by omega)

/-- Each pair is an arc threshold and an upper bound on the cycle length. -/
def checkSchedule (arcs : ℕ) (steps : List (ℕ × ℕ)) (terminal : ℕ) : Prop :=
  match steps with
  | [] => terminal ≤ arcs
  | (threshold, length) :: rest =>
      threshold ≤ arcs ∧ checkSchedule (arcs - length) rest terminal

instance (arcs terminal : ℕ) (steps : List (ℕ × ℕ)) : Decidable (checkSchedule arcs steps terminal) := by
  induction steps generalizing arcs with
  | nil => exact inferInstanceAs (Decidable (terminal ≤ arcs))
  | cons head tail ih =>
      rcases head with ⟨threshold, length⟩
      letI := ih (arcs - length)
      exact inferInstanceAs (Decidable (_ ∧ _))

theorem sixteen_schedule : ∀ b : Fin 10, 3 ≤ b.val →
    checkSchedule (64 - 2 * b.val) (List.replicate (6 - b.val) (42, 8)) 33 := by decide

theorem seventeen_schedule : ∀ b : Fin 10, 3 ≤ b.val →
    checkSchedule (68 - 2 * b.val) (List.replicate (6 - b.val) (44, 9)) 35 := by decide

theorem eighteen_three_schedule : checkSchedule 66 [(66, 8), (47, 10), (47, 10)] 37 := by decide

theorem eighteenth_first_length (len : ℕ) (h : 66 + 5 * len ≤ 6 * 18) : len ≤ 8 := by omega

end DirectedPacking.Four

#print axioms DirectedPacking.Four.mixed_crossings
#print axioms DirectedPacking.Four.shortest_cycle_arc_bound
#print axioms DirectedPacking.Four.three_digon_bound
#print axioms DirectedPacking.Four.three_digon_edges_19_or_20
#print axioms DirectedPacking.Four.all_orders_from_large_digon_case
#print axioms DirectedPacking.Four.sixteen_schedule
#print axioms DirectedPacking.Four.seventeen_schedule
#print axioms DirectedPacking.Four.eighteen_three_schedule
