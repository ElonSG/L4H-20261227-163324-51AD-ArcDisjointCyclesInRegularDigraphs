import Mathlib.Tactic

namespace DirectedPacking.TwentyOneFiveDigons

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
  ((remainingWidths degree (lastLayer - 1) (20 - degree) degree).map
    (fun widths => 1 :: degree :: widths)).filter
      (fun widths => threshold ≤ profileBound degree lastLayer widths)

theorem absent_large_degree_profiles :
    profiles 52 4 9 = [] ∧ profiles 52 5 9 = [] ∧ profiles 52 6 9 = [] := by
  decide

theorem degree_three_profile_count : (profiles 52 3 9).length = 10 := by
  decide

def shortLength (arcs : ℕ) : ℕ :=
  if 89 ≤ arcs then 5
  else if 72 ≤ arcs then 6
  else if 66 ≤ arcs then 7
  else 9

def lower (arcs : ℕ) : ℕ → ℕ
  | 0 => arcs
  | k + 1 => lower arcs k - shortLength (lower arcs k)

theorem deletion_schedule :
    lower 116 12 = 43 ∧ (∀ step < 12, lower 116 step ≥ 52) ∧ 5 + 12 + 4 = 21 := by
  decide

end DirectedPacking.TwentyOneFiveDigons

def main : IO Unit := do
  for widths in DirectedPacking.TwentyOneFiveDigons.profiles 52 3 9 do
    IO.println (String.intercalate " " (widths.map toString))

#print axioms DirectedPacking.TwentyOneFiveDigons.weighted_distance_bound
#print axioms DirectedPacking.TwentyOneFiveDigons.absent_large_degree_profiles
#print axioms DirectedPacking.TwentyOneFiveDigons.degree_three_profile_count
#print axioms DirectedPacking.TwentyOneFiveDigons.deletion_schedule
