import SparseDigons
import Mathlib.Tactic

namespace DirectedPacking.Four

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
variable (A : V → V → Prop) [DecidableRel A]

/-- With at most four vertices incident with digons, split to order fourteen. -/
theorem fifteen_ordinary_split_to_fourteen
    (hFourteen : FourRegularPackingBound 14)
    (hCard : Fintype.card V = 15)
    (hLoop : ∀ v, ¬ A v v)
    (hOut : ∀ v, (outNeighbors A v).card = 4)
    (hIn : ∀ v, (inNeighbors A v).card = 4)
    (hFew : Nat.card {v : V // ¬ Ordinary A v} ≤ 4) :
    PacksDirectedCycles A 10 := by
  classical
  have hOrd := exists_ordinary_split A hLoop hOut hIn (by
    rw [show Nat.card V = 15 from Nat.card_eq_fintype_card.trans hCard]
    omega)
  obtain ⟨x, hOrd, f, hf⟩ := hOrd
  let W := {z : V // z ≠ x}
  have hWC : Fintype.card W = 14 := by
    rw [show Fintype.card W = Fintype.card {z : V // z ≠ x} from rfl,
      Fintype.card_subtype_compl (fun z => z=x), Fintype.card_subtype_eq, hCard]
  apply packing_lifts_of_split A x f
  apply hFourteen W (splitAdj A x f) hWC
  · rintro a (h | ⟨u, hu, hv⟩)
    · exact hLoop a.val h
    · have hIn := (mem_filter.mp u.property).2
      have hOut := (mem_filter.mp (f u).property).2
      rw [hu] at hIn
      rw [hv] at hOut
      exact hOrd a.val hOut hIn
  · exact fun a => (split_out_degree A x (hLoop x) f hf a).trans (hOut a.val)
  · exact fun a => (split_in_degree A x (hLoop x) f hf a).trans (hIn a.val)

/-- The upper arc bound for girth eleven or more is at most 29. -/
theorem at_least_eleven_bound (g p : ℕ) (hg : 11 ≤ g) (h : g + p = 15) :
    g + 3 * p + p.choose 2 ≤ 29 := by
  have hp : p < 5 := by omega
  have table : ∀ q : Fin 5, q.val.choose 2 ≤ 6 := by decide
  have hchoose : p.choose 2 ≤ 6 := table ⟨p, hp⟩
  omega

/-- Deletion thresholds and total cycle count for every nontrivial larger digon count. -/
theorem digon_deletions (b : ℕ) (hb : 3 ≤ b) (hsmall : b < 10) :
    ∃ k : ℕ,
      (∀ i < k, 38 ≤ 60 - 2 * b - 7 * i) ∧
      31 ≤ 60 - 2 * b - 7 * k ∧
      10 ≤ b + k + 4 := by
  refine ⟨6 - b, ?_, ?_, ?_⟩
  · intro i hi
    omega
  · omega
  · omega

end DirectedPacking.Four

#print axioms DirectedPacking.Four.fifteen_ordinary_split_to_fourteen
#print axioms DirectedPacking.Four.at_least_eleven_bound
#print axioms DirectedPacking.Four.digon_deletions
