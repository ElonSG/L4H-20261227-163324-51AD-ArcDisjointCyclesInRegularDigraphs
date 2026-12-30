import Mathlib.Tactic

namespace DirectedPacking.FiveDensity

open scoped BigOperators

def weight (a : ℕ) : ℤ :=
  if a = 0 then 3 else if a = 1 then 1 else if a = 2 then 0 else if a = 3 then -1 else -3

theorem exterior_arc_nonnegative (a b : ℕ) (ha : a ≤ 5) (hb : b ≤ 5)
    (h : a = 0 ∨ b = 0 ∨ a + b ≤ 4) : 0 ≤ weight a + weight b := by
  interval_cases a <;> interval_cases b <;> simp_all [weight]

theorem exterior_vertex_bound (a b d : ℕ) (hda : a ≤ d) (hdb : b ≤ d)
    (hd : d ≤ 5) (h : a = 0 ∨ b = 0 ∨ a + b ≤ 3) :
    weight a * (d - (b : ℤ)) + weight b * (d - (a : ℤ)) ≤
      30 - 9 * ((a : ℤ) + b) := by
  have ha : a ≤ 5 := hda.trans hd
  have hb : b ≤ 5 := hdb.trans hd
  interval_cases a <;> interval_cases b <;> interval_cases d <;> simp_all [weight]

theorem exterior_weight_nonnegative {V : Type} [DecidableEq V]
    (outside : Finset V) (arcs : Finset (V × V))
    (a b d : V → ℕ)
    (hEnds : ∀ e ∈ arcs, e.1 ∈ outside ∧ e.2 ∈ outside)
    (hOut : ∀ v ∈ outside, ((arcs.filter fun e => e.1 = v).card : ℤ) = d v - (b v : ℤ))
    (hIn : ∀ v ∈ outside, ((arcs.filter fun e => e.2 = v).card : ℤ) = d v - (a v : ℤ))
    (hDegree : ∀ v ∈ outside, d v ≤ 5)
    (hCross : ∀ v ∈ outside, a v ≤ d v ∧ b v ≤ d v)
    (hArc : ∀ e ∈ arcs, a e.1 = 0 ∨ b e.2 = 0 ∨ a e.1 + b e.2 ≤ 4) :
    0 ≤ ∑ v ∈ outside,
      (weight (a v) * (d v - (b v : ℤ)) + weight (b v) * (d v - (a v : ℤ))) := by
  have hOutSum :
      (∑ v ∈ outside, weight (a v) * (d v - (b v : ℤ))) =
        ∑ e ∈ arcs, weight (a e.1) := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun e he => (hEnds e he).1)]
    apply Finset.sum_congr rfl
    intro v hv
    calc
      _ = (∑ e ∈ arcs.filter fun e => e.1 = v, weight (a v)) := by
        rw [Finset.sum_const, nsmul_eq_mul, hOut v hv, mul_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro e he
        rw [(Finset.mem_filter.mp he).2]
  have hInSum :
      (∑ v ∈ outside, weight (b v) * (d v - (a v : ℤ))) =
        ∑ e ∈ arcs, weight (b e.2) := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun e he => (hEnds e he).2)]
    apply Finset.sum_congr rfl
    intro v hv
    calc
      _ = (∑ e ∈ arcs.filter fun e => e.2 = v, weight (b v)) := by
        rw [Finset.sum_const, nsmul_eq_mul, hIn v hv, mul_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro e he
        rw [(Finset.mem_filter.mp he).2]
  rw [Finset.sum_add_distrib, hOutSum, hInSum, ← Finset.sum_add_distrib]
  exact Finset.sum_nonneg fun e he => exterior_arc_nonnegative _ _
    ((hCross e.1 (hEnds e he).1).1.trans (hDegree e.1 (hEnds e he).1))
    ((hCross e.2 (hEnds e he).2).2.trans (hDegree e.2 (hEnds e he).2))
    (hArc e he)

theorem total_crossing_bound {V : Type} (outside : Finset V)
    (a b d : V → ℕ)
    (hda : ∀ v ∈ outside, a v ≤ d v) (hdb : ∀ v ∈ outside, b v ≤ d v)
    (hd : ∀ v ∈ outside, d v ≤ 5)
    (hMixed : ∀ v ∈ outside, a v = 0 ∨ b v = 0 ∨ a v + b v ≤ 3)
    (hWeight : 0 ≤ ∑ v ∈ outside,
      (weight (a v) * (d v - (b v : ℤ)) + weight (b v) * (d v - (a v : ℤ)))) :
    9 * (∑ v ∈ outside, ((a v : ℤ) + b v)) ≤ 30 * (outside.card : ℤ) := by
  have h := Finset.sum_le_sum fun v hv => exterior_vertex_bound (a v) (b v) (d v)
    (hda v hv) (hdb v hv) (hd v hv) (hMixed v hv)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h
  rw [Finset.mul_sum]
  linarith [hWeight]

theorem arc_bound (n g p c h : ℤ) (hn : n = g + p)
    (hCross : 18 * c ≤ 30 * p) (hExterior : h + c ≤ 5 * p) :
    3 * (g + h + 2 * c) ≤ 20 * n - 17 * g := by omega

theorem girth_three_bound (n m : ℤ) (hn : 11 ≤ n) (hm : m ≤ 5 * n) :
    3 * m ≤ 20 * n - 17 * 3 := by omega

def lower (n : ℤ) : ℕ → ℤ → ℤ
  | 0, m => m
  | k + 1, m => (20 * lower n k m - 20 * n + 16) / 17

theorem lower_le_of_sequence (n m : ℤ) (M : ℕ → ℤ)
    (hInit : m ≤ M 0)
    (hStep : ∀ j, 17 * M (j + 1) ≥ 20 * M j - 20 * n) :
    ∀ k, lower n k m ≤ M k := by
  intro k
  induction k with
  | zero => exact hInit
  | succ k hk =>
    change (20 * lower n k m - 20 * n + 16) / 17 ≤ M (k + 1)
    have hs := hStep k
    omega

private theorem many_digons_small (b n : ℤ)
    (h :
      b = 5 ∧ 97 ≤ n ∧ n ≤ 107 ∨
      b = 6 ∧ 27 ≤ n ∧ n ≤ 29 ∨
      b = 7 ∧ 17 ≤ n ∧ n ≤ 18) :
    lower n (11 - b).toNat (5 * n - 2 * b) ≥ 2 * n + 1 := by
  rcases h with ⟨rfl, hl, hu⟩ | ⟨rfl, hl, hu⟩ | ⟨rfl, hl, hu⟩ <;>
    interval_cases n <;> decide

theorem many_digons_schedule (b n : ℤ) (hb : 5 ≤ b) (hb' : b < 15) (hn : 16 ≤ n)
    (h5 : b = 5 → 97 ≤ n) (h6 : b = 6 → 27 ≤ n) (h7 : b = 7 → 17 ≤ n) :
    lower n (11 - b).toNat (5 * n - 2 * b) ≥ 2 * n + 1 := by
  interval_cases b
  · by_cases hn' : n ≤ 107
    · exact many_digons_small 5 n (Or.inl ⟨rfl, h5 rfl, hn'⟩)
    · norm_num [lower]
      omega
  · by_cases hn' : n ≤ 29
    · exact many_digons_small 6 n (Or.inr (Or.inl ⟨rfl, h6 rfl, hn'⟩))
    · norm_num [lower]
      omega
  · by_cases hn' : n ≤ 18
    · exact many_digons_small 7 n (Or.inr (Or.inr ⟨rfl, h7 rfl, hn'⟩))
    · norm_num [lower]
      omega
  all_goals (norm_num [lower]; omega)

end DirectedPacking.FiveDensity

#print axioms DirectedPacking.FiveDensity.total_crossing_bound
#print axioms DirectedPacking.FiveDensity.exterior_weight_nonnegative
#print axioms DirectedPacking.FiveDensity.arc_bound
#print axioms DirectedPacking.FiveDensity.many_digons_schedule
