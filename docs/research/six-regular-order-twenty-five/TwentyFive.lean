import Mathlib.Tactic

namespace DirectedPacking.TwentyFive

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
  ((remainingWidths degree (lastLayer - 1) (24 - degree) degree).map
    (fun widths => 1 :: degree :: widths)).filter
      (fun widths => threshold ≤ profileBound degree lastLayer widths)

theorem five_digons_without_four_cycles (n r left right : ℕ)
    (hOrder : n = r + left + right) (hR : r ≤ 10)
    (hL : 2 * left ≤ 15) (hD : 2 * right ≤ 15) : n ≤ 24 := by
  omega

def shortCycleBounds : List (ℕ × ℕ) :=
  [(111, 6), (98, 7), (61, 10)]

def verifiedProfiles : List (ℕ × ℕ × ℕ × List ℕ) :=
  shortCycleBounds.flatMap fun (threshold, lastLayer) =>
    ([3, 4, 5, 6].filter fun d => threshold ≤ 25 * d).flatMap fun degree =>
      (profiles threshold degree lastLayer).map fun widths =>
        (threshold, degree, lastLayer, widths)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2400000 in
theorem profile_counts :
    (profiles 111 5 6).length = 226 ∧ (profiles 111 6 6).length = 39 ∧
    (profiles 98 4 7).length = 948 ∧ (profiles 98 5 7).length = 47 ∧
    (profiles 98 6 7).length = 1 ∧
    (profiles 61 3 10).length = 574 ∧ (profiles 61 4 10).length = 1 ∧
    profiles 61 5 10 = [] ∧ profiles 61 6 10 = [] := by
  decide

def shortLength (arcs : ℕ) : ℕ :=
  if 111 ≤ arcs then 6
  else if 98 ≤ arcs then 7
  else 10

def lower (arcs : ℕ) : ℕ → ℕ
  | 0 => arcs
  | k + 1 => lower arcs k - shortLength (lower arcs k)

theorem deletion_schedule (digons : ℕ) (hMin : 6 ≤ digons) (hMax : digons ≤ 17) :
    lower (150 - 2 * digons) (17 - digons) ≥ 51 ∧
      (∀ step < 17 - digons, lower (150 - 2 * digons) step ≥ 61) ∧
      digons + (17 - digons) + 4 = 21 := by
  interval_cases digons <;> decide

theorem five_digon_schedule :
    lower 136 11 = 52 ∧ (∀ step < 11, lower 136 step ≥ 61) ∧
      5 + 1 + 11 + 4 = 21 := by
  decide

end DirectedPacking.TwentyFive

def main : IO Unit := do
  for (threshold, degree, lastLayer, widths) in DirectedPacking.TwentyFive.verifiedProfiles do
    IO.println (String.intercalate " " ((threshold :: degree :: lastLayer :: widths).map toString))

#print axioms DirectedPacking.TwentyFive.weighted_distance_bound
#print axioms DirectedPacking.TwentyFive.five_digons_without_four_cycles
#print axioms DirectedPacking.TwentyFive.profile_counts
#print axioms DirectedPacking.TwentyFive.deletion_schedule
#print axioms DirectedPacking.TwentyFive.five_digon_schedule
