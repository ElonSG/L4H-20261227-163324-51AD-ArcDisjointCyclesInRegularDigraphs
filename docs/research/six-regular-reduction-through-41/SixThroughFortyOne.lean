import Mathlib.Tactic

namespace DirectedPacking.SixThroughFortyOne

theorem disjoint_deletion_degree (before after removed : ℕ) (minimum : ℕ)
    (hBefore : minimum + 1 ≤ before)
    (hRemoved : removed ≤ 1)
    (hAfter : after + removed = before) : minimum ≤ after := by
  omega

theorem split_or_many_four_cycles (n b r k : ℕ)
    (hLow : 42 ≤ n) (hHigh : n ≤ 44) (hEnds : r ≤ 2 * b) (hCount : k ≤ 2 * b)
    (hWeighted : 2 * n ≤ 6 * b + 2 * r + k) :
    (7 ≤ b) ∧ (b = 7 → 4 ≤ k) ∧ (b = 8 → 3 ≤ k) := by
  omega

theorem intersecting_no_cycle (r left right : ℕ) (hEnds : r ≤ 17)
    (hLeft : 2 * left + 2 ≤ 27) (hRight : 2 * right + 2 ≤ 27) :
    r + left + right ≤ 41 := by
  omega

theorem intersecting_degree_forty_three_small_end_set (r left right : ℕ)
    (hEnds : r ≤ 16) (hLeft : 2 * left + 2 ≤ 27)
    (hRight : 2 * right ≤ 28) : r + left + right ≤ 42 := by
  omega

theorem single_two_edge_star (left right : ℕ)
    (hLeft : 2 * left + 2 ≤ 27)
    (hRight : 2 * right ≤ 27 ∨ 2 * right + 2 ≤ 28) :
    17 + left + right ≤ 42 := by
  omega

def densityLen (n arcs : ℕ) : ℕ := (291 * n - 38 * arcs) / 253

def degreeLen (n arcs step : ℕ) : ℕ :=
  if step = 0 then (n + 3) / 4
  else if step = 1 then (n + 2) / 3
  else densityLen n arcs

def densityLower (n arcs : ℕ) : ℕ → ℕ
  | 0 => arcs
  | t + 1 => densityLower n arcs t - densityLen n (densityLower n arcs t)

def disjointLower (n : ℕ) : ℕ → ℕ
  | 0 => 5 * n - 18
  | t + 1 => disjointLower n t - degreeLen n (disjointLower n t) t

theorem disjoint_schedule (n : ℕ) (hLow : 42 ≤ n) (hHigh : n ≤ 44) :
    2 * n + 1 ≤ disjointLower n 5 ∧
      (∀ t < 5, 0 < disjointLower n t) ∧
      9 + 3 + 5 + 4 = 21 := by
  interval_cases n <;> decide

def fourCycles (n b : ℕ) : ℕ :=
  if b = 7 then 4 else if b = 8 then 3 else if n = 43 then 2 else 1

theorem four_cycle_schedule (n b : ℕ) (hLow : 42 ≤ n) (hHigh : n ≤ 44)
    (hMin : 7 ≤ b) (hMax : b ≤ 9) :
    let k := fourCycles n b
    2 * n + 1 ≤ densityLower n (6 * n - 2 * b - 4 * k) (17 - b - k) ∧
      (∀ t < 17 - b - k, 0 < densityLower n (6 * n - 2 * b - 4 * k) t) ∧
      b + k + (17 - b - k) + 4 = 21 := by
  interval_cases n <;> interval_cases b <;> decide

end DirectedPacking.SixThroughFortyOne

#print axioms DirectedPacking.SixThroughFortyOne.disjoint_deletion_degree
#print axioms DirectedPacking.SixThroughFortyOne.split_or_many_four_cycles
#print axioms DirectedPacking.SixThroughFortyOne.intersecting_no_cycle
#print axioms DirectedPacking.SixThroughFortyOne.intersecting_degree_forty_three_small_end_set
#print axioms DirectedPacking.SixThroughFortyOne.single_two_edge_star
#print axioms DirectedPacking.SixThroughFortyOne.disjoint_schedule
#print axioms DirectedPacking.SixThroughFortyOne.four_cycle_schedule
