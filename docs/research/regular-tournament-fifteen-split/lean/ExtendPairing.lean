import HallWitness
import Mathlib.Logic.Equiv.Basic

namespace DirectedPacking

open Finset

private noncomputable def complementCongr {α β : Type} {r : ℕ}
    (p : Fin r ↪ α) (q : Fin r ↪ β)
    (e : {a : α // a ∉ Set.range p} ≃ {b : β // b ∉ Set.range q}) : α ≃ β := by
  classical
  let hRange : Set.range p ≃ Set.range q := (Equiv.ofInjective p p.injective).symm.trans (Equiv.ofInjective q q.injective)
  exact ((Equiv.Set.sumCompl (Set.range p)).symm.trans (Equiv.sumCongr hRange e)).trans
    (Equiv.Set.sumCompl (Set.range q))

private theorem complementCongr_index {α β : Type} {r : ℕ}
    (p : Fin r ↪ α) (q : Fin r ↪ β)
    (e : {a : α // a ∉ Set.range p} ≃ {b : β // b ∉ Set.range q}) (i : Fin r) :
    complementCongr p q e (p i) = q i := by
  classical
  simp [complementCongr, Equiv.Set.sumCompl_symm_apply_of_mem (Set.mem_range_self i)]
  rfl

private theorem complementCongr_outside {α β : Type} {r : ℕ}
    (p : Fin r ↪ α) (q : Fin r ↪ β)
    (e : {a : α // a ∉ Set.range p} ≃ {b : β // b ∉ Set.range q}) (a : α)
    (ha : a ∉ Set.range p) :
    complementCongr p q e a = (e ⟨a,ha⟩).val := by
  classical
  simp [complementCongr, Equiv.Set.sumCompl_symm_apply_of_notMem ha]
  rfl

/-- Combine an indexed partial pairing and a matching on the remaining
neighbors. The original arcs in all matched directions must be absent. -/
theorem extend_missing_pairing {V : Type} [Fintype V] (A : V → V → Prop)
    [DecidableRel A] (x : V) (r : ℕ)
    (p : Fin r ↪ inNeighbors A x) (q : Fin r ↪ outNeighbors A x)
    (hp : ∀ i, ¬ A (p i).val (q i).val)
    (e : {a : inNeighbors A x // a ∉ Set.range p} ≃
         {b : outNeighbors A x // b ∉ Set.range q})
    (he : ∀ a, ¬ A a.val.val (e a).val.val) : CanSplit A x := by
  classical
  refine ⟨complementCongr p q e,?_⟩
  intro a
  by_cases ha : a ∈ Set.range p
  · obtain ⟨i,rfl⟩ := ha
    rw [complementCongr_index]
    exact hp i
  · rw [complementCongr_outside p q e a ha]
    exact he ⟨a,ha⟩

end DirectedPacking

#print axioms DirectedPacking.extend_missing_pairing
