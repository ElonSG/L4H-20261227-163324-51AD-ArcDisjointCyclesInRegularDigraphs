import Mathlib.Tactic

namespace DirectedPacking.EighteenSixDigons

def cutoff (m : ℤ) : ℤ :=
  if 73 ≤ m then 4 else if 64 ≤ m then 5 else if 54 ≤ m then 6 else 7

def lower : ℕ → ℤ → ℤ
  | 0, m => m
  | k + 1, m => lower k (m - cutoff m)

theorem schedule (b : ℕ) (h₁ : 5 ≤ b) (h₂ : b ≤ 17) :
    lower (17 - b) (108 - 2 * b) ≥ 37 := by
  interval_cases b <;> decide

theorem steps_available (b k : ℕ) (h₁ : 5 ≤ b) (h₂ : b ≤ 17)
    (hStep : k < 17 - b) : lower k (108 - 2 * b) ≥ 48 := by
  interval_cases b <;> interval_cases k <;> decide

theorem monotone_step (m m' : ℤ) (h : m ≤ m') :
    m - cutoff m ≤ m' - cutoff m' := by
  unfold cutoff
  split_ifs <;> omega

end DirectedPacking.EighteenSixDigons

#print axioms DirectedPacking.EighteenSixDigons.schedule
#print axioms DirectedPacking.EighteenSixDigons.steps_available
#print axioms DirectedPacking.EighteenSixDigons.monotone_step
