import Mathlib.Tactic

namespace DirectedPacking.LowOrderFiveDigons

def bound (n m : ℕ) : ℕ :=
  let general := (1555*n - 236*m)/1319
  let exterior := if n+33 ≤ m then min general (n-9) else general
  let exterior := if n+27 ≤ m then min exterior (n-8) else exterior
  match n with
  | 16 => if 55 ≤ m then min exterior 5 else if 42 ≤ m then min exterior 8 else exterior
  | 17 => if 60 ≤ m then min exterior 5 else if 44 ≤ m then min exterior 9 else exterior
  | 18 => if 70 ≤ m then min exterior 5 else if 47 ≤ m then min exterior 10 else exterior
  | 19 => if 67 ≤ m then min exterior 6 else exterior
  | _ => exterior

def residual (n : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | k+1, m => let prior := residual n k m; prior - bound n prior

theorem schedules :
    residual 16 6 70 = 35 ∧ residual 17 6 75 = 38 ∧ residual 18 6 80 = 37 ∧ residual 19 6 85 = 40 := by decide

end DirectedPacking.LowOrderFiveDigons

#print axioms DirectedPacking.LowOrderFiveDigons.schedules
