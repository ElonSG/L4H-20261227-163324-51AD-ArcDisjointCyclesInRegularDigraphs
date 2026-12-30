import Target
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace DirectedPacking.PackingThresholds

open Finset

def arcForty (x y : ZMod 15) : Prop :=
  y = x + 1 ∨ y = x + 2 ∨ ((x.val % 3 = 0 ∨ x.val % 3 = 1) ∧ y = x + 3)

instance (x y : ZMod 15) : Decidable (arcForty x y) := inferInstanceAs <| Decidable (_ ∨ _)

def arcFortyFive (x y : ZMod 15) : Prop := y = x + 1 ∨ y = x + 2 ∨ y = x + 3

instance (x y : ZMod 15) : Decidable (arcFortyFive x y) := inferInstanceAs <| Decidable (_ ∨ _)

private def weight (e : ZMod 15 × ZMod 15) : ℕ := (e.2 - e.1).val

def edges (arc : ZMod 15 → ZMod 15 → Prop) [DecidableRel arc] :
    Finset (ZMod 15 × ZMod 15) := univ.filter fun e => arc e.1 e.2

theorem forty_measurements :
    (edges arcForty).card = 40 ∧ (∑ e ∈ edges arcForty, weight e) = 75 ∧
    (∀ x, ¬ arcForty x x) ∧ (∀ x y, arcForty x y → ¬ arcForty y x) ∧
    (∀ x, (univ.filter (arcForty x)).card =
      (univ.filter (fun y => arcForty y x)).card) := by decide

theorem forty_five_measurements :
    (edges arcFortyFive).card = 45 ∧ (∑ e ∈ edges arcFortyFive, weight e) = 90 ∧
    (∀ x, ¬ arcFortyFive x x) ∧ (∀ x y, arcFortyFive x y → ¬ arcFortyFive y x) ∧
    (∀ x, (univ.filter (arcFortyFive x)).card =
      (univ.filter (fun y => arcFortyFive y x)).card) := by decide
private theorem cycle_weight_multiple {m : ℕ} (c : Fin m → ZMod 15) :
    15 ∣ ∑ j : Fin m, weight (c j,c (finRotate m j)) := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_sum]
  simp only [weight,ZMod.natCast_zmod_val,Finset.sum_sub_distrib]
  rw [Equiv.sum_comp (finRotate m) c,sub_self]

private theorem cycle_weight_lower {m : ℕ} (arc : ZMod 15 → ZMod 15 → Prop)
    (weight_positive : ∀ x y, arc x y → 0 < weight (x,y))
    (c : Fin m → ZMod 15) (hm : 0 < m)
    (h : ∀ j, arc (c j) (c (finRotate m j))) :
    15 ≤ ∑ j : Fin m, weight (c j,c (finRotate m j)) := by
  apply Nat.le_of_dvd _ (cycle_weight_multiple c)
  let j : Fin m := ⟨0,hm⟩
  exact (weight_positive _ _ (h j)).trans_le
    (single_le_sum (f := fun i => weight (c i,c (finRotate m i)))
      (fun _ _ => Nat.zero_le _) (mem_univ j))

theorem packing_upper (arc : ZMod 15 → ZMod 15 → Prop) [DecidableRel arc]
    (weight_positive : ∀ x y, arc x y → 0 < weight (x,y))
    (r : ℕ) (h : PacksDirectedCycles arc r) :
    15 * r ≤ ∑ e ∈ edges arc, weight e := by
  classical
  obtain ⟨m,c,hC,hDis⟩ := h
  let I := Σ i : Fin r, Fin (m i)
  let edge (p : I) : ZMod 15 × ZMod 15 := (c p.1 p.2,c p.1 (finRotate (m p.1) p.2))
  have hInj : Function.Injective edge := by
    intro a b he
    by_cases heq : a.1 = b.1
    · rcases a with ⟨i,j⟩
      rcases b with ⟨i',j'⟩
      change i = i' at heq
      subst i'
      have hj : j = j' := (hC i).2.1 (congrArg Prod.fst he)
      subst j'
      rfl
    · exact False.elim (Set.disjoint_left.mp (hDis a.1 b.1 heq) ⟨a.2,rfl⟩ ⟨b.2,he.symm⟩)
  have hSub : (univ : Finset I).image edge ⊆ edges arc := by
    intro a ha
    obtain ⟨p,_,rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨mem_univ _,(hC p.1).2.2 p.2⟩
  have hUpper := sum_le_sum_of_subset_of_nonneg (f := weight) hSub (fun _ _ _ => Nat.zero_le _)
  rw [sum_image hInj.injOn,Fintype.sum_sigma] at hUpper
  have hLower : (∑ _i : Fin r, 15) ≤ ∑ i : Fin r, ∑ j : Fin (m i), weight (edge ⟨i,j⟩) :=
    sum_le_sum (fun i _ => cycle_weight_lower arc weight_positive (c i) (hC i).1 (hC i).2.2)
  have hBound := hLower.trans hUpper
  rw [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at hBound
  omega

theorem forty_excludes_six : ¬ PacksDirectedCycles arcForty 6 := by
  intro h
  have hp : ∀ x y, arcForty x y → 0 < weight (x,y) := by decide
  have hb := packing_upper arcForty hp 6 h
  rw [forty_measurements.2.1] at hb
  omega

theorem forty_five_excludes_seven : ¬ PacksDirectedCycles arcFortyFive 7 := by
  intro h
  have hp : ∀ x y, arcFortyFive x y → 0 < weight (x,y) := by decide
  have hb := packing_upper arcFortyFive hp 7 h
  rw [forty_five_measurements.2.1] at hb
  omega

end DirectedPacking.PackingThresholds

#print axioms DirectedPacking.PackingThresholds.forty_excludes_six
#print axioms DirectedPacking.PackingThresholds.forty_five_excludes_seven
