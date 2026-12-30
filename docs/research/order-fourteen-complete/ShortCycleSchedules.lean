import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic

namespace DirectedPacking.ShortCycleSchedules

open Finset

def stepArc (x y : ZMod 14) : Prop := (y - x).val ∈ ({1, 2, 3} : Finset ℕ)

instance (x y : ZMod 14) : Decidable (stepArc x y) :=
  inferInstanceAs (Decidable (_ ∈ _))

theorem step_arc_count :
    (univ.filter (fun p : ZMod 14 × ZMod 14 => stepArc p.1 p.2)).card = 42 := by decide

theorem step_orientation : ∀ x y : ZMod 14, stepArc x y → ¬ stepArc y x := by decide

theorem step_balance : ∀ x : ZMod 14,
    (univ.filter (stepArc x)).card = (univ.filter (fun y => stepArc y x)).card := by decide

private def stepWeight {m : ℕ} (c : Fin m → ZMod 14) (j : Fin m) : ℕ :=
  (c (finRotate m j) - c j).val

private theorem step_weight_dvd {m : ℕ} (c : Fin m → ZMod 14) :
    14 ∣ ∑ j : Fin m, stepWeight c j := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_sum]
  simp only [stepWeight, ZMod.natCast_zmod_val, Finset.sum_sub_distrib]
  rw [Equiv.sum_comp (finRotate m) c, sub_self]

/-- The 42-arc example has no directed closed walk of length at most four. -/
theorem step_no_short_closed_walk (m : ℕ) (hm : 0 < m) (hm4 : m ≤ 4)
    (c : Fin m → ZMod 14) : ¬ ∀ j, stepArc (c j) (c (finRotate m j)) := by
  intro h
  have weights (j : Fin m) : 0 < stepWeight c j ∧ stepWeight c j ≤ 3 := by
    have hmem := h j
    change stepWeight c j ∈ ({1, 2, 3} : Finset ℕ) at hmem
    simp only [mem_insert, mem_singleton] at hmem
    omega
  let first : Fin m := ⟨0, hm⟩
  have hp : 0 < ∑ j : Fin m, stepWeight c j :=
    (weights first).1.trans_le
      (single_le_sum (f := stepWeight c) (fun _ _ => Nat.zero_le _) (mem_univ first))
  have hs : (∑ j : Fin m, stepWeight c j) ≤ 3 * m := by
    calc
      _ ≤ ∑ _j : Fin m, 3 := sum_le_sum (fun j _ => (weights j).2)
      _ = _ := by simp [mul_comm]
  have hlarge := Nat.le_of_dvd hp (step_weight_dvd c)
  omega

/-- Each pair gives the threshold and the maximum number of arcs removed. -/
def schedule (arcs : ℕ) (steps : List (ℕ × ℕ)) (terminal : ℕ) : Prop :=
  match steps with
  | [] => terminal ≤ arcs
  | (threshold, remove) :: rest =>
      threshold ≤ arcs ∧ schedule (arcs - remove) rest terminal

instance (arcs terminal : ℕ) (steps : List (ℕ × ℕ)) : Decidable (schedule arcs steps terminal) := by
  induction steps generalizing arcs with
  | nil =>
      exact inferInstanceAs (Decidable (terminal ≤ arcs))
  | cons head tail ih =>
      rcases head with ⟨threshold, remove⟩
      letI := ih (arcs - remove)
      exact inferInstanceAs (Decidable (_ ∧ _))

theorem four_digons_schedule :
    schedule 76 (List.replicate 7 (57, 3) ++ List.replicate 4 (43, 4) ++
      List.replicate 2 (34, 5)) 29 := by decide

theorem five_digons_schedule :
    schedule 74 (List.replicate 6 (57, 3) ++ List.replicate 4 (43, 4) ++
      [(34, 5)]) 35 := by decide

end DirectedPacking.ShortCycleSchedules

#print axioms DirectedPacking.ShortCycleSchedules.step_no_short_closed_walk
#print axioms DirectedPacking.ShortCycleSchedules.four_digons_schedule
#print axioms DirectedPacking.ShortCycleSchedules.five_digons_schedule
