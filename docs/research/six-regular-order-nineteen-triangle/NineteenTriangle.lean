import Mathlib.Tactic

namespace DirectedPacking.NineteenTriangle

def shortLength (arcs : ℕ) : ℕ :=
  if 86 ≤ arcs then 4
  else if 69 ≤ arcs then 5
  else if 58 ≤ arcs then 6
  else 7

def lower (arcs : ℕ) : ℕ → ℕ
  | 0 => arcs
  | k + 1 => lower arcs k - shortLength (lower arcs k)

theorem thirteen_deletions :
    lower 105 13 = 39 ∧ ∀ step < 13, lower 105 step ≥ 46 := by
  decide

end DirectedPacking.NineteenTriangle

#print axioms DirectedPacking.NineteenTriangle.thirteen_deletions
