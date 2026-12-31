import Mathlib.Tactic

namespace DirectedPacking.TwentyThree

theorem weighted_distance_bound (forward shortBackward longBackward capacity farWeight
    internal internalCapacity d : ℕ)
    (hInternal : internal ≤ internalCapacity)
    (hAdjacent : forward + shortBackward ≤ capacity)
    (hBalance : farWeight + shortBackward + 2 * longBackward ≤ forward) :
    internal + forward + d + shortBackward + longBackward ≤
      internalCapacity + capacity + d + (capacity - farWeight) / 2 := by
  omega

def remainingWidths (degree : ℕ) : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, budget, _ => if budget = 0 then [[]] else []
  | steps + 1, budget, previous =>
    (List.range' 1 (budget - steps)).flatMap fun width =>
      if degree ≤ previous * width ∧ (steps ≠ 0 ∨ degree ≤ width) then
        (remainingWidths degree steps (budget - width) width).map (width :: ·)
      else []

def capacity : List ℕ → ℕ
  | first :: second :: tail => first * second + capacity (second :: tail)
  | _ => 0

def interior (widths : List ℕ) : ℕ :=
  (widths.map (fun width => width * (width - 1) / 2)).sum

def profileBound (degree lastLayer : ℕ) (widths : List ℕ) : ℕ :=
  interior widths + capacity widths + degree + (capacity widths - degree * lastLayer) / 2

def profiles (threshold degree lastLayer : ℕ) : List (List ℕ) :=
  ((remainingWidths degree (lastLayer - 1) (22 - degree) degree).map
    (fun widths => 1 :: degree :: widths)).filter
      (fun widths => threshold ≤ profileBound degree lastLayer widths)

def shortCycleBounds : List (ℕ × ℕ) :=
  [(110, 5), (87, 6), (80, 7), (56, 9)]

def verifiedProfiles : List (ℕ × ℕ × ℕ × List ℕ) :=
  shortCycleBounds.flatMap fun (threshold, lastLayer) =>
    ([3, 4, 5, 6].filter fun d => threshold ≤ 23 * d).flatMap fun degree =>
      (profiles threshold degree lastLayer).map fun widths =>
        (threshold, degree, lastLayer, widths)

set_option maxRecDepth 8192 in
theorem profile_counts :
    (profiles 110 5 5).length = 103 ∧ (profiles 110 6 5).length = 30 ∧
    (profiles 87 4 6).length = 407 ∧ (profiles 87 5 6).length = 52 ∧
    (profiles 87 6 6).length = 3 ∧ (profiles 80 4 7).length = 246 ∧
    (profiles 80 5 7).length = 1 ∧ profiles 80 6 7 = [] ∧
    (profiles 56 3 9).length = 357 ∧ (profiles 56 4 9).length = 1 ∧
    profiles 56 5 9 = [] ∧ profiles 56 6 9 = [] := by
  decide

def shortLength (arcs : ℕ) : ℕ :=
  if 110 ≤ arcs then 5
  else if 87 ≤ arcs then 6
  else if 80 ≤ arcs then 7
  else 9

def lower (arcs : ℕ) : ℕ → ℕ
  | 0 => arcs
  | k + 1 => lower arcs k - shortLength (lower arcs k)

theorem deletion_schedule (digons : ℕ) (hMin : 4 ≤ digons) (hMax : digons ≤ 17) :
    lower (138 - 2 * digons) (17 - digons) ≥ 47 ∧
      (∀ step < 17 - digons, lower (138 - 2 * digons) step ≥ 56) ∧
      digons + (17 - digons) + 4 = 21 := by
  interval_cases digons <;> decide

end DirectedPacking.TwentyThree

def main : IO Unit := do
  for (threshold, degree, lastLayer, widths) in DirectedPacking.TwentyThree.verifiedProfiles do
    IO.println (String.intercalate " " ((threshold :: degree :: lastLayer :: widths).map toString))

#print axioms DirectedPacking.TwentyThree.weighted_distance_bound
#print axioms DirectedPacking.TwentyThree.profile_counts
#print axioms DirectedPacking.TwentyThree.deletion_schedule
