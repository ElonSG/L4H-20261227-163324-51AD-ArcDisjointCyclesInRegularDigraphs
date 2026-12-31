import Mathlib.Tactic

namespace DirectedPacking.NineteenExceptThree

theorem smaller_side_nonempty (d width : ℕ)
    (hPositive : 0 < d) (hIncomingCut : d ≤ d * width) : 1 ≤ width := by
  by_contra h
  have : width = 0 := by omega
  simp_all

theorem smaller_side_bound (d p q : ℕ) (hPQ : p ≤ q)
    (hPartition : p + q + 2 * d + 1 ≤ 19) : p + d ≤ 9 := by
  omega

theorem crossing_bound (d p crossing incoming outgoing : ℕ)
    (hIncoming : d + crossing ≤ incoming) (hBalance : incoming = outgoing)
    (hOutgoing : outgoing ≤ d * p) : crossing ≤ d * p - d := by
  omega

def shortLength (arcs : ℕ) : ℕ :=
  if 86 ≤ arcs then 4
  else if 69 ≤ arcs then 5
  else if 58 ≤ arcs then 6
  else if 51 ≤ arcs then 7
  else 8

def lower (arcs : ℕ) : ℕ → ℕ
  | 0 => arcs
  | k + 1 => lower arcs k - shortLength (lower arcs k)

theorem deletion_schedule (digons : ℕ) (hMin : 4 ≤ digons) (hMax : digons ≤ 17) :
    lower (114 - 2 * digons) (17 - digons) ≥ 39 ∧
      ∀ step < 17 - digons, lower (114 - 2 * digons) step ≥ 46 := by
  interval_cases digons <;> decide

theorem initial_remainder (digons : ℕ) (hMin : 18 ≤ digons) (hMax : digons ≤ 20) :
    39 ≤ 114 - 2 * digons := by
  omega

end DirectedPacking.NineteenExceptThree

#print axioms DirectedPacking.NineteenExceptThree.smaller_side_nonempty
#print axioms DirectedPacking.NineteenExceptThree.smaller_side_bound
#print axioms DirectedPacking.NineteenExceptThree.crossing_bound
#print axioms DirectedPacking.NineteenExceptThree.deletion_schedule
#print axioms DirectedPacking.NineteenExceptThree.initial_remainder
