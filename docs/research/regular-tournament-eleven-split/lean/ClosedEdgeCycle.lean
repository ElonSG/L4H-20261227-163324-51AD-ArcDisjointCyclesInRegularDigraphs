import TargetCycles
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic

namespace DirectedPacking

open Function

private theorem exists_periodic {U : Type} [Finite U] [Nonempty U] (f : U → U) :
    ∃ x, x ∈ periodicPts f := by
  let x : U := Classical.choice inferInstance
  obtain ⟨a, b, h, hn⟩ : ∃ a b : ℕ, f^[a] x = f^[b] x ∧ a ≠ b := by
    simpa [Injective] using not_injective_infinite_finite (fun n : ℕ => f^[n] x)
  have from_lt (i j : ℕ) (hij : i < j) (he : f^[j] x = f^[i] x) :
      f^[i] x ∈ periodicPts f := by
    apply mk_mem_periodicPts (show 0 < j-i by omega)
    rw [IsPeriodicPt, IsFixedPt, ← iterate_add_apply, Nat.sub_add_cancel hij.le]
    exact he
  rcases lt_or_gt_of_ne hn with hh | hh
  · exact ⟨f^[a] x,from_lt a b hh h.symm⟩
  · exact ⟨f^[b] x,from_lt b a hh h⟩

private theorem cycle_from_finite_map {U : Type} [Finite U] [Nonempty U]
    (f : U → U) :
    ∃ n : ℕ, ∃ c : Fin n → U, 0 < n ∧ Injective c ∧ ∀ i, f (c i) = c (finRotate n i) := by
  obtain ⟨x,hx⟩ := exists_periodic f
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (minimalPeriod_pos_of_mem_periodicPts hx).ne'
  let c (i : Fin (n+1)) := f^[i.val] x
  refine ⟨n+1,c,Nat.succ_pos _,?_ ,?_⟩
  · intro i j h
    exact Fin.ext (iterate_injOn_Iio_minimalPeriod (f := f) (x := x)
      (show i.val < minimalPeriod f x by rw [hn]; exact i.isLt)
      (show j.val < minimalPeriod f x by rw [hn]; exact j.isLt) h)
  · intro i
    change f (f^[i.val] x) = f^[(finRotate (n+1) i).val] x
    rw [← Function.iterate_succ_apply' f i.val x,coe_finRotate]
    split
    · rename_i hi
      have he : i.val.succ = minimalPeriod f x := by rw [hi,hn]; rfl
      rw [he,iterate_minimalPeriod,iterate_zero, id_eq]
    · rfl

/-- A nonempty relation on a finite set contains a directed simple cycle
if the target of each arc has an outgoing arc. -/
theorem cycle_of_out_on_targets {V : Type} [Finite V] (E : V → V → Prop)
    (hSome : ∃ a b, E a b)
    (hMore : ∀ a b, E a b → ∃ c, E b c) :
    ∃ n : ℕ, ∃ c : Fin n → V, 0 < n ∧ Injective c ∧ ∀ i, E (c i) (c (finRotate n i)) := by
  classical
  let U := {a : V // ∃ b, E a b}
  have : Nonempty U := by
    obtain ⟨a,b,h⟩ := hSome
    exact ⟨⟨a,b,h⟩⟩
  choose next hNext using (fun a : U => a.property)
  let f (a : U) : U := ⟨next a,hMore _ _ (hNext a)⟩
  obtain ⟨n,c,hn,hInject,hStep⟩ := cycle_from_finite_map f
  refine ⟨n,fun i => (c i).val,hn,Subtype.val_injective.comp hInject,?_⟩
  intro i
  have he := congrArg Subtype.val (hStep i)
  change E (c i).val (c (finRotate n i)).val
  rw [← he]
  exact hNext (c i)

end DirectedPacking

#print axioms DirectedPacking.cycle_of_out_on_targets
