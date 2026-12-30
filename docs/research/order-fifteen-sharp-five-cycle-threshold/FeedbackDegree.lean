import Mathlib.Tactic

namespace DirectedPacking.FeedbackDegree

open Finset

theorem backward_count_invariant (before after entering leaving : ℕ)
    (hMovingFirst : before + leaving = after + entering)
    (hBalanced : entering = leaving) : before = after := by omega

theorem quadratic_bound {V : Type} (vertices : Finset V) (d : V → ℤ)
    (hDegree : ∑ v ∈ vertices, d v = 2 * (vertices.card : ℤ))
    (hVariable : ∃ v ∈ vertices, d v ≠ 2) :
    6 * (vertices.card : ℤ) < ∑ v ∈ vertices, (d v * (d v + 1)) := by
  obtain ⟨v,hv,hv'⟩ := hVariable
  have hPos : 0 < ∑ x ∈ vertices, (d x - 2)^2 := by
    apply Finset.sum_pos'
    · exact fun x _ => sq_nonneg _
    · exact ⟨v,hv,sq_pos_of_ne_zero (sub_ne_zero.mpr hv')⟩
  have hIdentity : ∑ x ∈ vertices, (d x - 2)^2 =
      (∑ x ∈ vertices, (d x * (d x + 1))) -
        5 * (∑ x ∈ vertices, d x) + 4 * (vertices.card : ℤ) := by
    calc
      _ = ∑ x ∈ vertices, (d x * (d x + 1) - 5 * d x + 4) := by
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul, mul_comm (vertices.card : ℤ)]
  rw [hIdentity, hDegree] at hPos
  omega

theorem forced_regular {V : Type} (vertices : Finset V) (d : V → ℤ)
    (hDegree : ∑ v ∈ vertices, d v = 2 * (vertices.card : ℤ))
    (hUpper : ∑ v ∈ vertices, (d v * (d v + 1)) ≤ 6 * (vertices.card : ℤ)) :
    ∀ v ∈ vertices, d v = 2 := by
  intro v hv
  by_contra h
  exact (quadratic_bound vertices d hDegree ⟨v,hv,h⟩).not_ge hUpper

theorem degree_three_support {V : Type} [DecidableEq V] (vertices cycle : Finset V)
    (d : V → ℕ) (hResidual : ∀ v ∈ vertices, d v = 2 + if v ∈ cycle then 1 else 0) :
    ∀ v ∈ vertices, d v = 3 ↔ v ∈ cycle := by
  intro v hv
  rw [hResidual v hv]
  by_cases h : v ∈ cycle <;> simp [h]

end DirectedPacking.FeedbackDegree

#print axioms DirectedPacking.FeedbackDegree.backward_count_invariant
#print axioms DirectedPacking.FeedbackDegree.quadratic_bound
#print axioms DirectedPacking.FeedbackDegree.forced_regular
#print axioms DirectedPacking.FeedbackDegree.degree_three_support
