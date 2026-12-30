import Target
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace DirectedPacking.Packing37

open Finset

/-- The step-one and step-two circulants together with `(0,3,6,9,12,1,4,7,10,0)`. -/
def arc (x y : ZMod 14) : Prop :=
  y = x + 1 ∨ y = x + 2 ∨
    (x = 0 ∧ y = 3) ∨ (x = 3 ∧ y = 6) ∨ (x = 6 ∧ y = 9) ∨
    (x = 9 ∧ y = 12) ∨ (x = 12 ∧ y = 1) ∨ (x = 1 ∧ y = 4) ∨
    (x = 4 ∧ y = 7) ∨ (x = 7 ∧ y = 10) ∨ (x = 10 ∧ y = 0)

instance (x y : ZMod 14) : Decidable (arc x y) := inferInstanceAs <| Decidable (_ ∨ _)

private def weight (e : ZMod 14 × ZMod 14) : ℕ := (e.2 - e.1).val

theorem loopless : ∀ x : ZMod 14, ¬ arc x x := by decide

theorem oriented : ∀ x y : ZMod 14, arc x y → ¬ arc y x := by decide

theorem balanced : ∀ x : ZMod 14,
    (univ.filter (arc x)).card = (univ.filter (fun y => arc y x)).card := by decide

def edges : Finset (ZMod 14 × ZMod 14) := univ.filter (fun e => arc e.1 e.2)

theorem card_edges : edges.card = 37 := by decide

private theorem weight_positive : ∀ x y : ZMod 14, arc x y → 0 < weight (x,y) := by decide

private theorem total_weight : (∑ e ∈ edges, weight e) = 70 := by decide

private theorem cycle_weight_multiple {m : ℕ} (c : Fin m → ZMod 14) :
    14 ∣ ∑ j : Fin m, weight (c j,c (finRotate m j)) := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_sum]
  simp only [weight,ZMod.natCast_zmod_val,Finset.sum_sub_distrib]
  rw [Equiv.sum_comp (finRotate m) c,sub_self]

private theorem cycle_weight_lower {m : ℕ} (c : Fin m → ZMod 14) (hm : 0 < m)
    (h : ∀ j, arc (c j) (c (finRotate m j))) :
    14 ≤ ∑ j : Fin m, weight (c j,c (finRotate m j)) := by
  apply Nat.le_of_dvd _ (cycle_weight_multiple c)
  let j : Fin m := ⟨0,hm⟩
  exact (weight_positive _ _ (h j)).trans_le
    (single_le_sum (f := fun i => weight (c i,c (finRotate m i)))
      (fun _ _ => Nat.zero_le _) (mem_univ j))

theorem packing_upper (r : ℕ) (h : PacksDirectedCycles arc r) : r ≤ 5 := by
  classical
  obtain ⟨m,c,hC,hDis⟩ := h
  let I := Σ i : Fin r, Fin (m i)
  let edge (p : I) : ZMod 14 × ZMod 14 := (c p.1 p.2,c p.1 (finRotate (m p.1) p.2))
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
  have hSub : (univ : Finset I).image edge ⊆ edges := by
    intro a ha
    obtain ⟨p,_,rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨mem_univ _,(hC p.1).2.2 p.2⟩
  have hUpper := sum_le_sum_of_subset_of_nonneg (f := weight) hSub (fun _ _ _ => Nat.zero_le _)
  rw [sum_image hInj.injOn,total_weight,Fintype.sum_sigma] at hUpper
  have hLower : (∑ _i : Fin r, 14) ≤ ∑ i : Fin r, ∑ j : Fin (m i), weight (edge ⟨i,j⟩) :=
    sum_le_sum (fun i _ => cycle_weight_lower (c i) (hC i).1 (hC i).2.2)
  have hBound := hLower.trans hUpper
  rw [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at hBound
  omega

theorem excludes_six : ¬ PacksDirectedCycles arc 6 := by
  intro h
  have := packing_upper 6 h
  omega

private def length : Fin 5 → ℕ := ![11, 8, 7, 5, 6]

private def nodes (i : Fin 5) (j : Fin (length i)) : ZMod 14 :=
  match i.val with
  | 0 => j.val
  | 1 => ([0, 2, 4, 6, 8, 10, 11, 12] : List (ZMod 14))[j.val]!
  | 2 => ([0, 3, 5, 7, 9, 11, 13] : List (ZMod 14))[j.val]!
  | 3 => ([1, 3, 6, 9, 12] : List (ZMod 14))[j.val]!
  | _ => ([1, 4, 7, 10, 12, 13] : List (ZMod 14))[j.val]!

theorem packs_five : PacksDirectedCycles arc 5 := by
  refine ⟨length, nodes, ?_, ?_⟩
  · have h : ∀ i : Fin 5,
        0 < length i ∧ (∀ a b, nodes i a = nodes i b → a = b) ∧
        ∀ j, arc (nodes i j) (nodes i (finRotate (length i) j)) := by decide
    intro i
    exact ⟨(h i).1, fun _ _ => (h i).2.1 _ _, (h i).2.2⟩
  · have h : ∀ i j : Fin 5, i ≠ j → ∀ a : Fin (length i), ∀ b : Fin (length j),
        (nodes i a, nodes i (finRotate (length i) a)) ≠
          (nodes j b, nodes j (finRotate (length j) b)) := by decide
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨a,rfl⟩ ⟨b,he⟩
    exact h i j hij a b he.symm

theorem packing_maximum : IsGreatest {r : ℕ | PacksDirectedCycles arc r} 5 :=
  ⟨packs_five, fun _ h => packing_upper _ h⟩

end DirectedPacking.Packing37

#print axioms DirectedPacking.Packing37.card_edges
#print axioms DirectedPacking.Packing37.balanced
#print axioms DirectedPacking.Packing37.oriented
#print axioms DirectedPacking.Packing37.excludes_six
#print axioms DirectedPacking.Packing37.packing_maximum
