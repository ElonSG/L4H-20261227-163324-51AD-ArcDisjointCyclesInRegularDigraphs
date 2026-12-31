import Mathlib.Tactic

namespace DirectedPacking.TwentyTwo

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
  ((remainingWidths degree (lastLayer - 1) (21 - degree) degree).map
    (fun widths => 1 :: degree :: widths)).filter
      (fun widths => threshold ≤ profileBound degree lastLayer widths)

def shortCycleBounds : List (ℕ × ℕ) :=
  [(100, 5), (80, 6), (70, 7), (51, 9)]

def verifiedProfiles : List (ℕ × ℕ × ℕ × List ℕ) :=
  shortCycleBounds.flatMap fun (threshold, lastLayer) =>
    ([3, 4, 5, 6].filter fun d => threshold ≤ 22 * d).flatMap fun degree =>
      (profiles threshold degree lastLayer).map fun widths =>
        (threshold, degree, lastLayer, widths)

set_option maxRecDepth 8192 in
theorem adjacent_profile_counts :
    (profiles 100 5 5).length = 64 ∧ (profiles 100 6 5).length = 15 ∧
    (profiles 80 4 6).length = 246 ∧ (profiles 80 5 6).length = 17 ∧
    profiles 80 6 6 = [] ∧ (profiles 70 4 7).length = 104 ∧
    profiles 70 5 7 = [] ∧ profiles 70 6 7 = [] ∧
    (profiles 51 3 9).length = 90 ∧ profiles 51 4 9 = [] ∧
    profiles 51 5 9 = [] ∧ profiles 51 6 9 = [] := by
  decide

theorem root_degree_and_shore (degree p q : ℕ)
    (hCap : degree ≤ 6) (hArcs : 124 ≤ 22 * degree)
    (hPQ : p ≤ q) (hPartition : p + q + 2 * degree + 1 ≤ 22) (hP : 1 ≤ p) :
    degree = 6 ∧ 1 ≤ p ∧ p ≤ 4 := by
  omega

def shortLength (arcs : ℕ) : ℕ :=
  if 124 ≤ arcs then 4
  else if 100 ≤ arcs then 5
  else if 80 ≤ arcs then 6
  else if 70 ≤ arcs then 7
  else 9

def lower (arcs : ℕ) : ℕ → ℕ
  | 0 => arcs
  | k + 1 => lower arcs k - shortLength (lower arcs k)

theorem deletion_schedule (digons : ℕ) (hMin : 4 ≤ digons) (hMax : digons ≤ 17) :
    lower (132 - 2 * digons) (17 - digons) ≥ 45 ∧
      (∀ step < 17 - digons, lower (132 - 2 * digons) step ≥ 51) ∧
      digons + (17 - digons) + 4 = 21 := by
  interval_cases digons <;> decide

end DirectedPacking.TwentyTwo

def main : IO Unit := do
  for (threshold, degree, lastLayer, widths) in DirectedPacking.TwentyTwo.verifiedProfiles do
    IO.println (String.intercalate " " ((threshold :: degree :: lastLayer :: widths).map toString))

#print axioms DirectedPacking.TwentyTwo.weighted_distance_bound
#print axioms DirectedPacking.TwentyTwo.adjacent_profile_counts
#print axioms DirectedPacking.TwentyTwo.root_degree_and_shore
#print axioms DirectedPacking.TwentyTwo.deletion_schedule
