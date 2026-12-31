import Mathlib.Tactic

namespace DirectedPacking

open scoped BigOperators

theorem balance_layer_increments {V : Type*} [Fintype V] [DecidableEq V]
    (arcs : Finset (V × V)) (layer : V → ℤ)
    (balanced : ∀ v, (arcs.filter fun e => e.1 = v).card =
      (arcs.filter fun e => e.2 = v).card) :
    ∑ e ∈ arcs, (layer e.2 - layer e.1) = 0 := by
  have headSum : (∑ e ∈ arcs, layer e.2) =
      ∑ v : V, (arcs.filter fun e => e.2 = v).card • layer v := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun e (_ : e ∈ arcs) =>
      Finset.mem_univ e.2) (g := Prod.snd) (f := fun e => layer e.2)]
    refine Finset.sum_congr rfl ?_
    intro v _
    rw [← Finset.sum_const]
    exact Finset.sum_congr rfl fun e he => congrArg layer (Finset.mem_filter.mp he).2
  have tailSum : (∑ e ∈ arcs, layer e.1) =
      ∑ v : V, (arcs.filter fun e => e.1 = v).card • layer v := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun e (_ : e ∈ arcs) =>
      Finset.mem_univ e.1) (g := Prod.fst) (f := fun e => layer e.1)]
    refine Finset.sum_congr rfl ?_
    intro v _
    rw [← Finset.sum_const]
    exact Finset.sum_congr rfl fun e he => congrArg layer (Finset.mem_filter.mp he).2
  rw [Finset.sum_sub_distrib, headSum, tailSum]
  simp only [balanced, sub_self]

theorem balance_cuts {V : Type*} [Fintype V] [DecidableEq V]
    (arcs : Finset (V × V)) (inCut : V → Prop) [DecidablePred inCut]
    (balanced : ∀ v, (arcs.filter fun e => e.1 = v).card =
      (arcs.filter fun e => e.2 = v).card) :
    (arcs.filter fun e => inCut e.1 ∧ ¬ inCut e.2).card =
      (arcs.filter fun e => ¬ inCut e.1 ∧ inCut e.2).card := by
  have h := balance_layer_increments arcs (fun v => if inCut v then 0 else 1) balanced
  have difference (e : V × V) :
      (if inCut e.2 then (0 : ℤ) else 1) - (if inCut e.1 then 0 else 1) =
        (if inCut e.1 ∧ ¬ inCut e.2 then 1 else 0) -
          (if ¬ inCut e.1 ∧ inCut e.2 then 1 else 0) := by
    by_cases ht : inCut e.1 <;> by_cases hh : inCut e.2 <;> simp [ht, hh]
  simp only [difference, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one] at h
  omega

theorem consecutive_layer_capacity {V : Type*} [Fintype V] [DecidableEq V]
    (arcs : Finset (V × V)) (layer : V → ℕ) (boundary d : ℕ)
    (balanced : ∀ v, (arcs.filter fun e => e.1 = v).card =
      (arcs.filter fun e => e.2 = v).card)
    (steps : ∀ e ∈ arcs, layer e.2 ≤ layer e.1 + 1)
    (incoming : d ≤ (arcs.filter fun e => ¬ layer e.1 ≤ boundary ∧ layer e.2 ≤ boundary).card) :
    d ≤ (Finset.univ.filter fun v => layer v = boundary).card *
      (Finset.univ.filter fun v => layer v = boundary + 1).card := by
  have equal := balance_cuts arcs (fun v => layer v ≤ boundary) balanced
  have incl : (arcs.filter fun e => layer e.1 ≤ boundary ∧ ¬ layer e.2 ≤ boundary) ⊆
      (Finset.univ.filter fun v => layer v = boundary) ×ˢ
        (Finset.univ.filter fun v => layer v = boundary + 1) := by
    intro e he
    have noSkip := steps e (Finset.mem_filter.mp he).1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at he ⊢
    omega
  rw [← equal] at incoming
  exact incoming.trans (Finset.card_le_card incl |>.trans_eq (Finset.card_product _ _))

end DirectedPacking

#print axioms DirectedPacking.balance_layer_increments
#print axioms DirectedPacking.balance_cuts
#print axioms DirectedPacking.consecutive_layer_capacity
