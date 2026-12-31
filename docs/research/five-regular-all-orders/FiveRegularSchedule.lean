import Mathlib.Tactic

namespace DirectedPacking.FiveRegularSchedule

theorem seventy_one_arcs {g m : ℕ} (hDensity : 236 * m + 1319 * g ≤ 1555 * 20)
    (hArcs : 71 ≤ m) : g ≤ 10 := by
  omega

theorem schedule :
    5 * 20 - 2 * 5 - 4 = (86 : ℕ) ∧
    86 - 7 = (79 : ℕ) ∧ 79 - 8 = (71 : ℕ) ∧ 71 - 10 = (61 : ℕ) ∧
    61 - 10 = (51 : ℕ) ∧ 51 - 10 = (41 : ℕ) ∧
    41 ≥ 2 * 20 + 1 ∧ 5 + 1 + 5 + 4 = (15 : ℕ) := by decide

end DirectedPacking.FiveRegularSchedule

#print axioms DirectedPacking.FiveRegularSchedule.seventy_one_arcs
#print axioms DirectedPacking.FiveRegularSchedule.schedule
