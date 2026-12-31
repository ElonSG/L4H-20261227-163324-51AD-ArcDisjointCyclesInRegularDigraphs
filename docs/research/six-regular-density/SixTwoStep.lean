import Mathlib.Tactic

namespace DirectedPacking.SixTwoStep

open scoped BigOperators

def weight (a r : ℕ) : ℤ :=
  match a, r with
  | 0, 2 => 6
  | 0, 3 => 13
  | 0, 4 => 20
  | 0, 5 => 34
  | 0, 6 => 34
  | 1, 3 => 6
  | 2, 0 => -6
  | 3, 0 => -13
  | 4, 0 => -20
  | 5, 0 => -34
  | 6, 0 => -34
  | 3, 1 => -6
  | _, _ => 0

def allowed (bound a b : ℕ) : Prop := a = 0 ∨ b = 0 ∨ a + b ≤ bound

instance (bound a b : ℕ) : Decidable (allowed bound a b) := by
  unfold allowed
  infer_instance

set_option maxHeartbeats 500000 in
private theorem arc_weight_table :
    ∀ a r b q : Fin 7,
      a.val ≤ q.val → b.val ≤ r.val →
      allowed 4 a.val r.val → allowed 4 b.val q.val →
      0 ≤ weight a.val r.val + weight b.val q.val := by decide

theorem exterior_arc_nonnegative (a r b q : ℕ)
    (ha : a ≤ q) (hb : b ≤ r) (hq : q ≤ 6) (hr : r ≤ 6)
    (h1 : allowed 4 a r) (h2 : allowed 4 b q) :
    0 ≤ weight a r + weight b q :=
  arc_weight_table ⟨a, by omega⟩ ⟨r, by omega⟩ ⟨b, by omega⟩ ⟨q, by omega⟩ ha hb h1 h2

set_option maxHeartbeats 1000000 in
private theorem vertex_weight_table :
    ∀ a b q r d : Fin 7,
      a.val ≤ d.val → b.val ≤ d.val →
      allowed 3 a.val b.val → allowed 4 a.val r.val → allowed 4 b.val q.val →
      allowed 5 q.val r.val →
      weight a.val r.val * (d.val - (b.val : ℤ)) +
        weight b.val q.val * (d.val - (a.val : ℤ)) ≤
      252 - 76 * ((a.val : ℤ) + b.val) := by decide

theorem exterior_vertex_bound (a b q r d : ℕ) (ha : a ≤ d) (hb : b ≤ d)
    (hq : q ≤ 6) (hr : r ≤ 6) (hd : d ≤ 6) (hMixed : allowed 3 a b)
    (hOneOut : allowed 4 a r) (hOneIn : allowed 4 b q) (hTwo : allowed 5 q r) :
    weight a r * (d - (b : ℤ)) + weight b q * (d - (a : ℤ)) ≤
      252 - 76 * ((a : ℤ) + b) :=
  vertex_weight_table ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨q, by omega⟩ ⟨r, by omega⟩
    ⟨d, by omega⟩ ha hb hMixed hOneOut hOneIn hTwo

theorem exterior_weight_nonnegative {V : Type} [DecidableEq V]
    (outside : Finset V) (arcs : Finset (V × V))
    (a b q r d : V → ℕ)
    (hEnds : ∀ e ∈ arcs, e.1 ∈ outside ∧ e.2 ∈ outside)
    (hOut : ∀ v ∈ outside, ((arcs.filter fun e => e.1 = v).card : ℤ) = d v - (b v : ℤ))
    (hIn : ∀ v ∈ outside, ((arcs.filter fun e => e.2 = v).card : ℤ) = d v - (a v : ℤ))
    (hq : ∀ v ∈ outside, q v ≤ 6) (hr : ∀ v ∈ outside, r v ≤ 6)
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
  exact Finset.sum_nonneg fun e he => exterior_arc_nonnegative _ _ _ _
    (hArc e he).1 (hArc e he).2 (hq e.2 (hEnds e he).2) (hr e.1 (hEnds e he).1)
    (hOneOut e.1 (hEnds e he).1) (hOneIn e.2 (hEnds e he).2)

theorem total_crossing_bound {V : Type} (outside : Finset V)
    (a b q r d : V → ℕ)
    (hda : ∀ v ∈ outside, a v ≤ d v) (hdb : ∀ v ∈ outside, b v ≤ d v)
    (hq : ∀ v ∈ outside, q v ≤ 6) (hr : ∀ v ∈ outside, r v ≤ 6)
    (hd : ∀ v ∈ outside, d v ≤ 6)
    (hMixed : ∀ v ∈ outside, allowed 3 (a v) (b v))
    (hOneOut : ∀ v ∈ outside, allowed 4 (a v) (r v))
    (hOneIn : ∀ v ∈ outside, allowed 4 (b v) (q v))
    (hTwo : ∀ v ∈ outside, allowed 5 (q v) (r v))
    (hWeight : 0 ≤ ∑ v ∈ outside,
      (weight (a v) (r v) * (d v - (b v : ℤ)) +
       weight (b v) (q v) * (d v - (a v : ℤ)))) :
    76 * (∑ v ∈ outside, ((a v : ℤ) + b v)) ≤ 252 * (outside.card : ℤ) := by
  have h := Finset.sum_le_sum fun v hv => exterior_vertex_bound (a v) (b v) (q v) (r v) (d v)
    (hda v hv) (hdb v hv) (hq v hv) (hr v hv) (hd v hv) (hMixed v hv)
    (hOneOut v hv) (hOneIn v hv) (hTwo v hv)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h
  rw [Finset.mul_sum]
  linarith [hWeight]

theorem arc_bound (n g p c h : ℤ) (hn : n = g + p)
    (hCross : 38 * c ≤ 63 * p) (hExterior : h + c ≤ 6 * p) :
    38 * (g + h + 2 * c) ≤ 291 * n - 253 * g := by omega

theorem small_girth_bound (n m g : ℤ) (hn : 17 ≤ n) (hm : m ≤ 6 * n) (hg : g ≤ 4) :
    38 * m ≤ 291 * n - 253 * g := by omega

def lower (n : ℤ) : ℕ → ℤ → ℤ
  | 0, m => m
  | k + 1, m => (291 * lower n k m - 291 * n + 252) / 253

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
    change (291 * lower n (k + 1) m - 291 * n + 252) / 253 =
      (291 * lower n k (lower n 1 m) - 291 * n + 252) / 253
    rw [ih]

theorem lower_after_first (n : ℤ) (b : ℕ) (hn : 17 ≤ n) :
    lower n 1 (6 * n - 2 * (b : ℤ)) ≤ 6 * n - 2 * (b + 1 : ℕ) := by
  norm_num [lower]
  omega

private theorem finite_schedule (n : ℤ) (hn : 85 ≤ n) (hn' : n ≤ 96) :
    lower n 8 (6 * n - 18) ≥ 2 * n + 1 := by
  interval_cases n <;> decide

theorem nine_digon_schedule (n : ℤ) (hn : 85 ≤ n) :
    lower n 8 (6 * n - 18) ≥ 2 * n + 1 := by
  by_cases h : n ≤ 96
  · exact finite_schedule n hn h
  · norm_num [lower]
    omega

theorem ten_digon_schedule (n : ℤ) (hn : 39 ≤ n) :
    lower n 7 (6 * n - 20) ≥ 2 * n + 1 := by
  by_cases h : n ≤ 43
  · interval_cases n <;> decide
  · norm_num [lower]
    omega

theorem eleven_digon_schedule (n : ℤ) (hn : 26 ≤ n) :
    lower n 6 (6 * n - 22) ≥ 2 * n + 1 := by
  by_cases h : n ≤ 28
  · interval_cases n <;> decide
  · norm_num [lower]
    omega

theorem twelve_digon_schedule (n : ℤ) (hn : 20 ≤ n) :
    lower n 5 (6 * n - 24) ≥ 2 * n + 1 := by
  by_cases h : n ≤ 21
  · interval_cases n <;> decide
  · norm_num [lower]
    omega

theorem thirteen_digon_schedule (n : ℤ) (hn : 17 ≤ n) :
    lower n 4 (6 * n - 26) ≥ 2 * n + 1 := by
  norm_num [lower]
  omega

end DirectedPacking.SixTwoStep

#print axioms DirectedPacking.SixTwoStep.exterior_arc_nonnegative
#print axioms DirectedPacking.SixTwoStep.exterior_weight_nonnegative
#print axioms DirectedPacking.SixTwoStep.total_crossing_bound
#print axioms DirectedPacking.SixTwoStep.arc_bound
#print axioms DirectedPacking.SixTwoStep.lower_mono
#print axioms DirectedPacking.SixTwoStep.lower_succ
#print axioms DirectedPacking.SixTwoStep.lower_after_first
#print axioms DirectedPacking.SixTwoStep.nine_digon_schedule
#print axioms DirectedPacking.SixTwoStep.ten_digon_schedule
#print axioms DirectedPacking.SixTwoStep.eleven_digon_schedule
#print axioms DirectedPacking.SixTwoStep.twelve_digon_schedule
#print axioms DirectedPacking.SixTwoStep.thirteen_digon_schedule
