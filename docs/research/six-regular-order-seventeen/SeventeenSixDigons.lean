import Mathlib.Tactic

namespace DirectedPacking.SeventeenSixDigons

def cutoff (m : ℤ) : ℤ :=
  if 69 ≤ m then 4 else if 53 ≤ m then 5 else if 48 ≤ m then 6 else 7

def lower : ℕ → ℤ → ℤ
  | 0, m => m
  | k + 1, m => lower k (m - cutoff m)

theorem schedule (b : ℕ) (h₁ : 5 ≤ b) (h₂ : b ≤ 17) :
    lower (17 - b) (102 - 2 * b) ≥ 35 := by
  interval_cases b <;> decide

theorem steps_available (b k : ℕ) (h₁ : 5 ≤ b) (h₂ : b ≤ 17)
    (hStep : k < 17 - b) : lower k (102 - 2 * b) ≥ 42 := by
  interval_cases b <;> interval_cases k <;> decide

theorem four_digons :
    94 - 2 * 3 = (88 : ℤ) ∧ lower 11 88 ≥ 35 ∧
    ∀ k : Fin 11, lower k.val 88 ≥ 42 := by
  decide

theorem three_digons :
    96 - 3 * 3 = (87 : ℤ) ∧ lower 5 87 = 67 ∧
    lower 5 63 ≥ 35 ∧ ∀ k : Fin 5, lower k.val 63 ≥ 42 := by
  decide

theorem last_quad (m d : ℕ) (hm : 67 ≤ m) (hd : d ≤ 6)
    (hcap : m ≤ 17 * d) :
    (d = 4 ∧ m = 67) ∨ (d = 4 ∧ m = 68) ∨
    (d = 5 ∧ 65 ≤ m) ∨ (d = 6 ∧ 61 ≤ m) := by
  omega

theorem monotone_step (m m' : ℤ) (h : m ≤ m') :
    m - cutoff m ≤ m' - cutoff m' := by
  unfold cutoff
  split_ifs <;> omega

end DirectedPacking.SeventeenSixDigons

#print axioms DirectedPacking.SeventeenSixDigons.schedule
#print axioms DirectedPacking.SeventeenSixDigons.steps_available
#print axioms DirectedPacking.SeventeenSixDigons.four_digons
#print axioms DirectedPacking.SeventeenSixDigons.three_digons
#print axioms DirectedPacking.SeventeenSixDigons.last_quad
#print axioms DirectedPacking.SeventeenSixDigons.monotone_step
