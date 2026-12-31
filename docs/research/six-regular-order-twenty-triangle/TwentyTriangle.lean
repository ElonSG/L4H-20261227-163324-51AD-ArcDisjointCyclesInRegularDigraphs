import Mathlib.Tactic

namespace DirectedPacking.TwentyTriangle

def shortLength (arcs : ℕ) : ℕ :=
  if 99 ≤ arcs then 4
  else if 79 ≤ arcs then 5
  else if 63 ≤ arcs then 6
  else if 56 ≤ arcs then 7
  else 8

def lower (arcs : ℕ) : ℕ → ℕ
  | 0 => arcs
  | k + 1 => lower arcs k - shortLength (lower arcs k)

theorem thirteen_deletions :
    lower 111 13 = 42 ∧ ∀ step < 13, lower 111 step ≥ 50 := by
  decide

end DirectedPacking.TwentyTriangle

#print axioms DirectedPacking.TwentyTriangle.thirteen_deletions
