import Mathlib.Tactic

namespace DirectedPacking.TwentyOneManyDigons

theorem smaller_side_bound (degree p q : ℕ) (hPQ : p ≤ q)
    (hPartition : p + q + 2 * degree + 1 ≤ 21) : p + degree ≤ 10 := by
  omega

theorem outgoing_cut (degree width crossing incoming outgoing : ℕ)
    (hIncoming : degree + crossing ≤ incoming) (hBalance : incoming = outgoing)
    (hOutgoing : outgoing ≤ degree * width) : crossing ≤ degree * width - degree := by
  omega

def shortLength (arcs : ℕ) : ℕ :=
  if 89 ≤ arcs then 5
  else if 80 ≤ arcs then 6
  else if 79 ≤ arcs then 8
  else (291 * 21 - 38 * arcs) / 253

def lower (arcs : ℕ) : ℕ → ℕ
  | 0 => arcs
  | k + 1 => lower arcs k - shortLength (lower arcs k)

theorem deletion_schedule (digons : ℕ) (hMin : 8 ≤ digons) (hMax : digons ≤ 11) :
    lower (126 - 2 * digons) (17 - digons) ≥ 43 ∧
      ∀ step < 17 - digons, lower (126 - 2 * digons) step ≥ 53 := by
  interval_cases digons <;> decide

end DirectedPacking.TwentyOneManyDigons

#print axioms DirectedPacking.TwentyOneManyDigons.smaller_side_bound
#print axioms DirectedPacking.TwentyOneManyDigons.outgoing_cut
#print axioms DirectedPacking.TwentyOneManyDigons.deletion_schedule
