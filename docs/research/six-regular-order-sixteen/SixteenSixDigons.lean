import Mathlib.Tactic

namespace DirectedPacking.SixteenSixDigons

def cutoff (m : ℤ) : ℤ :=
  if 81 ≤ m then 3 else if 58 ≤ m then 4 else if 51 ≤ m then 5 else if 46 ≤ m then 6 else 7

def lower : ℕ → ℤ → ℤ
  | 0, m => m
  | k + 1, m => lower k (m - cutoff m)

theorem schedule (b : ℕ) (h₁ : 5 ≤ b) (h₂ : b ≤ 17) :
    lower (17 - b) (96 - 2 * b) ≥ 33 := by
  interval_cases b <;> decide

theorem steps_available (b k : ℕ) (h₁ : 5 ≤ b) (h₂ : b ≤ 17)
    (hStep : k < 17 - b) : lower k (96 - 2 * b) ≥ 40 := by
  interval_cases b <;> interval_cases k <;> decide

theorem four_digons :
    88 - 4 * 3 = (76 : ℤ) ∧ lower 9 76 ≥ 33 ∧
    ∀ k : Fin 9, lower k.val 76 ≥ 40 := by
  decide

theorem three_digons :
    90 - 5 * 3 = (75 : ℤ) ∧ lower 5 75 = 55 ∧
    lower 3 51 ≥ 33 ∧ ∀ k : Fin 3, lower k.val 51 ≥ 40 := by
  decide

theorem low_degree_tail (m : ℤ) (hm : 55 ≤ m) :
    51 ≤ m ∧ 50 ≤ m - 5 ∧ 45 ≤ m - 5 - 5 ∧
    39 ≤ m - 5 - 5 - 6 ∧ 33 ≤ m - 5 - 5 - 6 - 6 := by
  omega

theorem monotone_step (m m' : ℤ) (h : m ≤ m') :
    m - cutoff m ≤ m' - cutoff m' := by
  unfold cutoff
  split_ifs <;> omega

end DirectedPacking.SixteenSixDigons

#print axioms DirectedPacking.SixteenSixDigons.schedule
#print axioms DirectedPacking.SixteenSixDigons.steps_available
#print axioms DirectedPacking.SixteenSixDigons.four_digons
#print axioms DirectedPacking.SixteenSixDigons.three_digons
#print axioms DirectedPacking.SixteenSixDigons.low_degree_tail
#print axioms DirectedPacking.SixteenSixDigons.monotone_step
