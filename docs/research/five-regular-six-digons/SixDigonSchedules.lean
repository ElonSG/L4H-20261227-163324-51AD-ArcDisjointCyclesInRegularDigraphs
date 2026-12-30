import Mathlib.Tactic

namespace DirectedPacking.SixDigonSchedules

def ShortCycle (n m : ℕ) : ℕ :=
  let general := (1555 * n - 236 * m) / 1319
  let exterior := if n + 33 ≤ m then min general (n - 9) else general
  match n with
  | 16 => if 63 ≤ m then min exterior 5 else if 42 ≤ m then min exterior 8 else exterior
  | 17 => if 67 ≤ m then min exterior 6 else if 44 ≤ m then min exterior 9 else exterior
  | 18 => if 72 ≤ m then min exterior 6 else if 47 ≤ m then min exterior 10 else exterior
  | 19 => if 77 ≤ m then min exterior 6 else exterior
  | 20 => if 88 ≤ m then min exterior 6 else exterior
  | _ => exterior

def after (n : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | k + 1, m => let previous := after n k m; previous - ShortCycle n previous

theorem run_rows :
    after 16 5 (5 * 16 - 12) = 36 ∧
    after 17 5 (5 * 17 - 12) = 36 ∧
    after 18 5 (5 * 18 - 12) = 38 ∧
    after 19 5 (5 * 19 - 12) = 42 ∧
    after 20 5 (5 * 20 - 12) = 42 ∧
    after 23 5 (5 * 23 - 12) = 47 ∧
    after 24 5 (5 * 24 - 12) = 49 ∧
    after 25 5 (5 * 25 - 12) = 52 ∧
    after 26 5 (5 * 26 - 12) = 53 := by decide

end DirectedPacking.SixDigonSchedules

#print axioms DirectedPacking.SixDigonSchedules.run_rows
