import Mathlib.Tactic

namespace DirectedPacking.ExteriorShortCycle

theorem separate_two_step_neighborhoods {V : Type} [DecidableEq V]
    (outside left right : Finset V) (dx du dv dy lossLeft lossRight : ℕ)
    (hLeftSubset : left ⊆ outside) (hRightSubset : right ⊆ outside)
    (hDisjoint : Disjoint left right)
    (hDx : dx ≤ 6) (hDu : du ≤ 6) (hDv : dv ≤ 6) (hDy : dy ≤ 6)
    (hDegree : 21 ≤ dx + du + dv + dy)
    (hLossLeft : lossLeft ≤ 4 - dx) (hLossRight : lossRight ≤ 4 - dy)
    (hLeft : 1 + dx + du ≤ left.card + lossLeft)
    (hRight : 1 + dy + dv ≤ right.card + lossRight) :
    22 ≤ outside.card := by
  have hCard : left.card + right.card ≤ outside.card := by
    rw [← Finset.card_union_of_disjoint hDisjoint]
    exact Finset.card_le_card (Finset.union_subset hLeftSubset hRightSubset)
  omega

theorem exterior_deficit (m g p crossings internal : ℕ)
    (hCross : 38 * crossings ≤ 63 * p)
    (hArcs : m = g + internal + 2 * crossings)
    (hMax : internal + crossings ≤ 6 * p)
    (hSlack : g + 6 * p + (63 * p) / 38 ≤ m + 3) :
    6 * p - (internal + crossings) ≤ 3 := by
  omega

theorem b8_digons_intersect (r k : ℕ) (hEnds : r ≤ 15)
    (hWeighted : 82 ≤ 48 + 2 * r + k) : 4 ≤ k := by
  omega

theorem b8_one_direction (left right k1 k2 : ℕ)
    (hOrder : left + right = 25)
    (hLeft : 2 * left ≤ 24 + k1) (hRight : 2 * right ≤ 24 + k2) :
    2 ≤ k1 ∨ 2 ≤ k2 := by
  omega

theorem b9_small_end_set (r left right : ℕ) (hEnds : r ≤ 16)
    (hLeft : 2 * left + 2 ≤ 27) (hRight : 2 * right + 2 ≤ 27) :
    r + left + right ≤ 40 := by
  omega

def density (arcs : ℕ) : ℕ := (291 * 41 - 38 * arcs) / 253

def boundBeforeRefinement (arcs step : ℕ) (degreeBounds : Bool) : ℕ :=
  if degreeBounds && step = 0 then (41 + 3) / 4
  else if degreeBounds && step = 1 then (41 + 2) / 3
  else density arcs

def shortBound (arcs step : ℕ) (degreeBounds : Bool) : ℕ :=
  let g := boundBeforeRefinement arcs step degreeBounds
  let p := 41 - g
  if 7 ≤ g ∧ 0 < p ∧ p < g ∧ p ≤ 21 ∧ g + 6 * p + (63 * p) / 38 ≤ arcs + 3
  then g - 1
  else g

def lower (initial : ℕ) (degreeBounds : Bool) : ℕ → ℕ
  | 0 => initial
  | t + 1 => lower initial degreeBounds t - shortBound (lower initial degreeBounds t) t degreeBounds

theorem order_41_schedules :
    lower (6 * 41 - 14 - 16) false 6 ≥ 83 ∧ 7 + 4 + 6 + 4 = 21 ∧
    lower (6 * 41 - 16 - 12) false 6 ≥ 83 ∧ 8 + 3 + 6 + 4 = 21 ∧
    lower (6 * 41 - 16 - 8) true 7 = 84 ∧ 8 + 2 + 7 + 4 = 21 ∧
    lower (5 * 41 - 18) true 5 ≥ 83 ∧ 9 + 3 + 5 + 4 = 21 ∧
    lower (6 * 41 - 18 - 4) false 7 = 83 ∧ 9 + 1 + 7 + 4 = 21 := by
  decide

end DirectedPacking.ExteriorShortCycle

#print axioms DirectedPacking.ExteriorShortCycle.separate_two_step_neighborhoods
#print axioms DirectedPacking.ExteriorShortCycle.exterior_deficit
#print axioms DirectedPacking.ExteriorShortCycle.b8_digons_intersect
#print axioms DirectedPacking.ExteriorShortCycle.b8_one_direction
#print axioms DirectedPacking.ExteriorShortCycle.b9_small_end_set
#print axioms DirectedPacking.ExteriorShortCycle.order_41_schedules
