import Mathlib.Tactic

namespace DirectedPacking.FiveTwoStep

open scoped BigOperators

def weight (a r : ℕ) : ℤ :=
  match a, r with
  | 0, 3 => 13
  | 0, 4 => 28
  | 0, 5 => 43
  | 1, 3 => 7
  | 3, 0 => -13
  | 4, 0 => -28
  | 5, 0 => -43
  | 3, 1 => -7
  | _, _ => 0

def allowed (bound a b : ℕ) : Prop := a = 0 ∨ b = 0 ∨ a + b ≤ bound

instance (bound a b : ℕ) : Decidable (allowed bound a b) := by
  unfold allowed
  infer_instance

set_option maxHeartbeats 500000 in
private theorem arc_weight_table :
    ∀ a r b q : Fin 6,
      a.val ≤ q.val → b.val ≤ r.val →
      allowed 4 a.val r.val → allowed 4 b.val q.val →
      0 ≤ weight a.val r.val + weight b.val q.val := by decide

theorem exterior_arc_nonnegative (a r b q : ℕ)
    (ha : a ≤ q) (hb : b ≤ r) (hq : q ≤ 5) (hr : r ≤ 5)
    (h1 : allowed 4 a r) (h2 : allowed 4 b q) :
    0 ≤ weight a r + weight b q :=
  arc_weight_table ⟨a, by omega⟩ ⟨r, by omega⟩ ⟨b, by omega⟩ ⟨q, by omega⟩ ha hb h1 h2

set_option maxHeartbeats 1000000 in
private theorem vertex_weight_table :
    ∀ a b q r d : Fin 6,
      a.val ≤ d.val → b.val ≤ d.val →
      allowed 3 a.val b.val → allowed 4 a.val r.val → allowed 4 b.val q.val →
      allowed 5 q.val r.val →
      weight a.val r.val * (d.val - (b.val : ℤ)) +
        weight b.val q.val * (d.val - (a.val : ℤ)) ≤
      375 - 118 * ((a.val : ℤ) + b.val) := by decide

theorem exterior_vertex_bound (a b q r d : ℕ) (ha : a ≤ d) (hb : b ≤ d)
    (hq : q ≤ 5) (hr : r ≤ 5) (hd : d ≤ 5) (hMixed : allowed 3 a b)
    (hOneOut : allowed 4 a r) (hOneIn : allowed 4 b q) (hTwo : allowed 5 q r) :
    weight a r * (d - (b : ℤ)) + weight b q * (d - (a : ℤ)) ≤
      375 - 118 * ((a : ℤ) + b) :=
  vertex_weight_table ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨q, by omega⟩ ⟨r, by omega⟩
    ⟨d, by omega⟩ ha hb hMixed hOneOut hOneIn hTwo

theorem exterior_weight_nonnegative {V : Type} [DecidableEq V]
    (outside : Finset V) (arcs : Finset (V × V))
    (a b q r d : V → ℕ)
    (hEnds : ∀ e ∈ arcs, e.1 ∈ outside ∧ e.2 ∈ outside)
    (hOut : ∀ v ∈ outside, ((arcs.filter fun e => e.1 = v).card : ℤ) = d v - (b v : ℤ))
    (hIn : ∀ v ∈ outside, ((arcs.filter fun e => e.2 = v).card : ℤ) = d v - (a v : ℤ))
    (hq : ∀ v ∈ outside, q v ≤ 5) (hr : ∀ v ∈ outside, r v ≤ 5)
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
    (hq : ∀ v ∈ outside, q v ≤ 5) (hr : ∀ v ∈ outside, r v ≤ 5)
    (hd : ∀ v ∈ outside, d v ≤ 5)
    (hMixed : ∀ v ∈ outside, allowed 3 (a v) (b v))
    (hOneOut : ∀ v ∈ outside, allowed 4 (a v) (r v))
    (hOneIn : ∀ v ∈ outside, allowed 4 (b v) (q v))
    (hTwo : ∀ v ∈ outside, allowed 5 (q v) (r v))
    (hWeight : 0 ≤ ∑ v ∈ outside,
      (weight (a v) (r v) * (d v - (b v : ℤ)) +
       weight (b v) (q v) * (d v - (a v : ℤ)))) :
    118 * (∑ v ∈ outside, ((a v : ℤ) + b v)) ≤ 375 * (outside.card : ℤ) := by
  have h := Finset.sum_le_sum fun v hv => exterior_vertex_bound (a v) (b v) (q v) (r v) (d v)
    (hda v hv) (hdb v hv) (hq v hv) (hr v hv) (hd v hv) (hMixed v hv)
    (hOneOut v hv) (hOneIn v hv) (hTwo v hv)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h
  rw [Finset.mul_sum]
  linarith [hWeight]

theorem arc_bound (n g p c h : ℤ) (hn : n = g + p)
    (hCross : 236 * c ≤ 375 * p) (hExterior : h + c ≤ 5 * p) :
    236 * (g + h + 2 * c) ≤ 1555 * n - 1319 * g := by omega

theorem small_girth_bound (n m g : ℤ) (hn : 15 ≤ n) (hm : m ≤ 5 * n) (hg : g ≤ 4) :
    236 * m ≤ 1555 * n - 1319 * g := by omega

def lower (n : ℤ) : ℕ → ℤ → ℤ
  | 0, m => m
  | k + 1, m => (1555 * lower n k m - 1555 * n + 1318) / 1319

private theorem small_five_digon_schedule (n : ℤ) (hn : 76 ≤ n) (hn' : n ≤ 83) :
    lower n 6 (5 * n - 2 * 5) ≥ 2 * n + 1 := by
  interval_cases n <;> decide

theorem five_digon_schedule (n : ℤ) (hn : 76 ≤ n) :
    lower n 6 (5 * n - 2 * 5) ≥ 2 * n + 1 := by
  by_cases h : n ≤ 83
  · exact small_five_digon_schedule n hn h
  · norm_num [lower]
    omega

end DirectedPacking.FiveTwoStep

#print axioms DirectedPacking.FiveTwoStep.exterior_arc_nonnegative
#print axioms DirectedPacking.FiveTwoStep.exterior_weight_nonnegative
#print axioms DirectedPacking.FiveTwoStep.total_crossing_bound
#print axioms DirectedPacking.FiveTwoStep.arc_bound
#print axioms DirectedPacking.FiveTwoStep.five_digon_schedule
