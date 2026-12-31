import Mathlib.Tactic

namespace DirectedPacking.SevenTwoStep

open scoped BigOperators

def allowed (bound a b : ℕ) : Prop := a = 0 ∨ b = 0 ∨ a + b ≤ bound

instance (bound a b : ℕ) : Decidable (allowed bound a b) := by
  unfold allowed
  infer_instance

def weight (a b : ℕ) : ℤ :=
  match a, b with
  | 0, 1 => 1
  | 0, 2 => 2
  | 0, 3 => 3
  | 0, 4 => 3
  | 0, 5 => 4
  | 0, 6 => 5
  | 0, 7 => 5
  | 1, 3 => 1
  | 1, 0 => -1
  | 2, 0 => -2
  | 3, 0 => -3
  | 4, 0 => -3
  | 5, 0 => -4
  | 6, 0 => -5
  | 7, 0 => -5
  | 3, 1 => -1
  | _, _ => 0

set_option maxHeartbeats 1000000 in
private theorem arc_table :
    ∀ a r b q : Fin 8,
      a.val ≤ q.val → b.val ≤ r.val →
      allowed 4 a.val r.val → allowed 4 b.val q.val →
      0 ≤ weight a.val r.val + weight b.val q.val := by decide

theorem arc_weight_nonnegative (a r b q : ℕ)
    (ha : a ≤ q) (hb : b ≤ r) (hq : q ≤ 7) (hr : r ≤ 7)
    (hOut : allowed 4 a r) (hIn : allowed 4 b q) :
    0 ≤ weight a r + weight b q :=
  arc_table ⟨a, by omega⟩ ⟨r, by omega⟩ ⟨b, by omega⟩ ⟨q, by omega⟩ ha hb hOut hIn

set_option maxHeartbeats 2500000 in
private theorem vertex_table :
    ∀ a b q r d : Fin 8,
      a.val ≤ d.val → b.val ≤ d.val →
      allowed 3 a.val b.val → allowed 4 a.val r.val →
      allowed 4 b.val q.val → allowed 5 q.val r.val →
      weight a.val r.val * (d.val - (b.val : ℤ)) +
        weight b.val q.val * (d.val - (a.val : ℤ)) ≤
      35 - 10 * ((a.val : ℤ) + b.val) := by decide

theorem exterior_vertex_bound (a b q r d : ℕ)
    (ha : a ≤ d) (hb : b ≤ d) (hq : q ≤ 7) (hr : r ≤ 7) (hd : d ≤ 7)
    (hMixed : allowed 3 a b) (hOneOut : allowed 4 a r)
    (hOneIn : allowed 4 b q) (hTwo : allowed 5 q r) :
    weight a r * (d - (b : ℤ)) + weight b q * (d - (a : ℤ)) ≤
      35 - 10 * ((a : ℤ) + b) :=
  vertex_table ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨q, by omega⟩ ⟨r, by omega⟩
    ⟨d, by omega⟩ ha hb hMixed hOneOut hOneIn hTwo

theorem exterior_weight_nonnegative {V : Type} [DecidableEq V]
    (outside : Finset V) (arcs : Finset (V × V))
    (a b q r d : V → ℕ)
    (hEnds : ∀ e ∈ arcs, e.1 ∈ outside ∧ e.2 ∈ outside)
    (hOut : ∀ v ∈ outside, ((arcs.filter fun e => e.1 = v).card : ℤ) = d v - (b v : ℤ))
    (hIn : ∀ v ∈ outside, ((arcs.filter fun e => e.2 = v).card : ℤ) = d v - (a v : ℤ))
    (hq : ∀ v ∈ outside, q v ≤ 7) (hr : ∀ v ∈ outside, r v ≤ 7)
    (hOneOut : ∀ v ∈ outside, allowed 4 (a v) (r v))
    (hOneIn : ∀ v ∈ outside, allowed 4 (b v) (q v))
    (hArc : ∀ e ∈ arcs, a e.1 ≤ q e.2 ∧ b e.2 ≤ r e.1) :
    0 ≤ ∑ v ∈ outside,
      (weight (a v) (r v) * (d v - (b v : ℤ)) +
       weight (b v) (q v) * (d v - (a v : ℤ))) := by
  have hOutSum :
      (∑ v ∈ outside, weight (a v) (r v) * (d v - (b v : ℤ))) =
        ∑ e ∈ arcs, weight (a e.1) (r e.1) := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun e he => (hEnds e he).1)]
    apply Finset.sum_congr rfl
    intro v hv
    calc
      _ = (∑ e ∈ arcs.filter fun e => e.1 = v, weight (a v) (r v)) := by
        rw [Finset.sum_const, nsmul_eq_mul, hOut v hv, mul_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro e he
        rw [(Finset.mem_filter.mp he).2]
  have hInSum :
      (∑ v ∈ outside, weight (b v) (q v) * (d v - (a v : ℤ))) =
        ∑ e ∈ arcs, weight (b e.2) (q e.2) := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun e he => (hEnds e he).2)]
    apply Finset.sum_congr rfl
    intro v hv
    calc
      _ = (∑ e ∈ arcs.filter fun e => e.2 = v, weight (b v) (q v)) := by
        rw [Finset.sum_const, nsmul_eq_mul, hIn v hv, mul_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro e he
        rw [(Finset.mem_filter.mp he).2]
  rw [Finset.sum_add_distrib, hOutSum, hInSum, ← Finset.sum_add_distrib]
  exact Finset.sum_nonneg fun e he => arc_weight_nonnegative _ _ _ _
    (hArc e he).1 (hArc e he).2 (hq e.2 (hEnds e he).2) (hr e.1 (hEnds e he).1)
    (hOneOut e.1 (hEnds e he).1) (hOneIn e.2 (hEnds e he).2)

theorem total_crossing_bound {V : Type} (outside : Finset V)
    (a b q r d : V → ℕ)
    (hda : ∀ v ∈ outside, a v ≤ d v) (hdb : ∀ v ∈ outside, b v ≤ d v)
    (hq : ∀ v ∈ outside, q v ≤ 7) (hr : ∀ v ∈ outside, r v ≤ 7)
    (hd : ∀ v ∈ outside, d v ≤ 7)
    (hMixed : ∀ v ∈ outside, allowed 3 (a v) (b v))
    (hOneOut : ∀ v ∈ outside, allowed 4 (a v) (r v))
    (hOneIn : ∀ v ∈ outside, allowed 4 (b v) (q v))
    (hTwo : ∀ v ∈ outside, allowed 5 (q v) (r v))
    (hWeight : 0 ≤ ∑ v ∈ outside,
      (weight (a v) (r v) * (d v - (b v : ℤ)) +
       weight (b v) (q v) * (d v - (a v : ℤ)))) :
    10 * (∑ v ∈ outside, ((a v : ℤ) + b v)) ≤ 35 * (outside.card : ℤ) := by
  have h := Finset.sum_le_sum fun v hv => exterior_vertex_bound (a v) (b v) (q v) (r v) (d v)
    (hda v hv) (hdb v hv) (hq v hv) (hr v hv) (hd v hv)
    (hMixed v hv) (hOneOut v hv) (hOneIn v hv) (hTwo v hv)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h
  rw [Finset.mul_sum]
  linarith [hWeight]

theorem arc_bound (n g p c h : ℤ) (hn : n = g + p)
    (hCross : 4 * c ≤ 7 * p) (hExterior : h + c ≤ 7 * p) :
    4 * (g + h + 2 * c) + 31 * g ≤ 35 * n := by omega

theorem small_girth_bound (n m g : ℤ) (hn : 18 ≤ n) (hm : m ≤ 7 * n) (hg : g ≤ 4) :
    4 * m + 31 * g ≤ 35 * n := by omega

def lower (n : ℤ) : ℕ → ℤ → ℤ
  | 0, m => m
  | k + 1, m => (35 * lower n k m - 35 * n + 30) / 31

theorem lower_mono (n : ℤ) (k : ℕ) {m m' : ℤ} (h : m ≤ m') :
    lower n k m ≤ lower n k m' := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simp only [lower]
    exact Int.ediv_le_ediv (by decide) (by omega)

theorem lower_succ (n m : ℤ) (k : ℕ) :
    lower n (k + 1) m = lower n k (lower n 1 m) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (35 * lower n (k + 1) m - 35 * n + 30) / 31 =
      (35 * lower n k (lower n 1 m) - 35 * n + 30) / 31
    rw [ih]

theorem bound_round (n m g : ℤ) (h : 4 * m + 31 * g ≤ 35 * n) :
    lower n 1 m ≤ m - g := by
  change (35 * m - 35 * n + 30) / 31 ≤ m - g
  omega

theorem lower_after_first (n b : ℤ) (hn : 18 ≤ n) (hb : 0 ≤ b) :
    lower n 1 (7 * n - 2 * b) ≤ 7 * n - 2 * (b + 1) := by
  change (35 * (7 * n - 2 * b) - 35 * n + 30) / 31 ≤ 7 * n - 2 * (b + 1)
  omega

theorem lower_ge (n b : ℤ) (j : ℕ) :
    4 * (31 : ℤ) ^ j * lower n j (7 * n - 2 * b) ≥
      35 * n * (31 : ℤ) ^ j - (7 * n + 8 * b) * (35 : ℤ) ^ j := by
  induction j with
  | zero => simp [lower]; omega
  | succ j ih =>
    have hround :
        35 * lower n j (7 * n - 2 * b) - 35 * n ≤
          31 * lower n (j + 1) (7 * n - 2 * b) := by
      simp only [lower]
      omega
    have hscale := mul_le_mul_of_nonneg_left hround
      (show 0 ≤ 4 * (31 : ℤ) ^ j by positivity)
    rw [pow_succ, pow_succ]
    nlinarith only [ih, hscale]

theorem six_tail (n b : ℤ) (j : ℕ)
    (h : 40 * n * (31 : ℤ) ^ j <
      105 * n * (31 : ℤ) ^ j - 3 * (7 * n + 8 * b) * (35 : ℤ) ^ j) :
    10 * n < 3 * lower n j (7 * n - 2 * b) := by
  by_contra! hb
  linarith only [mul_le_mul_of_nonneg_left hb
    (show 0 ≤ 4 * (31 : ℤ) ^ j by positivity), lower_ge n b j, h]

private theorem six_tail_cases_rational (n : ℤ) (b : ℕ)
    (hc : (b = 13 ∧ 388 ≤ n) ∨ (b = 14 ∧ 93 ≤ n) ∨
          (b = 15 ∧ 53 ≤ n) ∨ (b = 16 ∧ 37 ≤ n) ∨
          (b = 17 ∧ 29 ≤ n) ∨ (b = 18 ∧ 23 ≤ n) ∨
          (b = 19 ∧ 19 ≤ n) ∨ (20 ≤ b ∧ b ≤ 22 ∧ 18 ≤ n)) :
    10 * n < 3 * lower n (22 - b) (7 * n - 2 * (b : ℤ)) := by
  apply six_tail
  rcases hc with ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hn⟩ |
    ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨hlo, hhi, hn⟩
  all_goals try (norm_num; omega)
  interval_cases b <;> norm_num <;> omega

set_option maxHeartbeats 2000000 in
theorem six_tail_cases (n : ℤ) (b : ℕ)
    (hc : (b = 13 ∧ 359 ≤ n) ∨ (b = 14 ∧ 87 ≤ n) ∨
          (b = 15 ∧ 51 ≤ n) ∨ (b = 16 ∧ 36 ≤ n) ∨
          (b = 17 ∧ 27 ≤ n) ∨ (b = 18 ∧ 22 ≤ n) ∨
          (b = 19 ∧ 19 ≤ n) ∨ (20 ≤ b ∧ b ≤ 22 ∧ 18 ≤ n)) :
    10 * n < 3 * lower n (22 - b) (7 * n - 2 * (b : ℤ)) := by
  rcases hc with ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hn⟩ |
    ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨hlo, hhi, hn⟩
  · by_cases h : 388 ≤ n
    · exact six_tail_cases_rational n 13 (Or.inl ⟨rfl, h⟩)
    · interval_cases n <;> decide
  · by_cases h : 93 ≤ n
    · exact six_tail_cases_rational n 14 (Or.inr (Or.inl ⟨rfl, h⟩))
    · interval_cases n <;> decide
  · by_cases h : 53 ≤ n
    · exact six_tail_cases_rational n 15 (by omega)
    · interval_cases n <;> decide
  · by_cases h : 37 ≤ n
    · exact six_tail_cases_rational n 16 (by omega)
    · interval_cases n
      decide
  · by_cases h : 29 ≤ n
    · exact six_tail_cases_rational n 17 (by omega)
    · interval_cases n <;> decide
  · by_cases h : 23 ≤ n
    · exact six_tail_cases_rational n 18 (by omega)
    · interval_cases n
      decide
  · exact six_tail_cases_rational n 19 (by omega)
  · exact six_tail_cases_rational n b (by omega)

theorem earlier_lower_positive (n m : ℤ) (k : ℕ) (hn : 0 ≤ n)
    (h : 0 < lower n (k + 1) m) : 0 < lower n k m := by
  simp only [lower] at h
  omega

theorem six_tail_no_deletions (n b : ℤ) (hn : 18 ≤ n) (hb : b ≤ 27) :
    10 * n < 3 * (7 * n - 2 * b) := by omega

theorem five_cycles_average (n m : ℕ) (lengths : Fin 5 → ℕ)
    (hm : m = ∑ i, lengths i)
    (h : ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k →
      lengths i + lengths j + lengths k ≤ 2 * n) :
    3 * m ≤ 10 * n := by
  have h₁ := h 0 1 2 (by decide) (by decide) (by decide)
  have h₂ := h 1 2 3 (by decide) (by decide) (by decide)
  have h₃ := h 2 3 4 (by decide) (by decide) (by decide)
  have h₄ := h 3 4 0 (by decide) (by decide) (by decide)
  have h₅ := h 4 0 1 (by decide) (by decide) (by decide)
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero] at hm
  change m = lengths 0 + (lengths 1 + (lengths 2 + (lengths 3 + (lengths 4 + 0)))) at hm
  omega

#print axioms arc_weight_nonnegative
#print axioms total_crossing_bound
#print axioms lower_ge
#print axioms six_tail_cases
#print axioms five_cycles_average

end DirectedPacking.SevenTwoStep
