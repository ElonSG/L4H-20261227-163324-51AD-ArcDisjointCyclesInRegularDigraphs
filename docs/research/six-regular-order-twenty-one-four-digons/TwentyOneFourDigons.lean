import Mathlib.Tactic

namespace DirectedPacking.TwentyOneFourDigons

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
    profiles 51 5 8 = [] ∧ profiles 51 6 8 = [] := by
  decide

set_option maxRecDepth 4096 in
theorem degree_three_profile_count : (profiles 51 3 8).length = 210 := by
  decide

theorem degree_four_profile : profiles 51 4 8 = [[1,4,2,2,2,2,2,2,4]] := by
  decide

theorem root_degree_and_shore (degree p q : ℕ)
    (hCap : degree ≤ 6) (hArcs : 118 ≤ 21 * degree)
    (hPQ : p ≤ q) (hPartition : p + q + 2 * degree + 1 ≤ 21) (hP : 1 ≤ p) :
    degree = 6 ∧ 1 ≤ p ∧ p ≤ 4 := by
  omega

def shortLength (arcs : ℕ) : ℕ :=
  if 118 ≤ arcs then 4
  else if 89 ≤ arcs then 5
  else if 72 ≤ arcs then 6
  else if 66 ≤ arcs then 7
  else 8

def lower (arcs : ℕ) : ℕ → ℕ
  | 0 => arcs
  | k + 1 => lower arcs k - shortLength (lower arcs k)

theorem deletion_schedule :
    lower 118 13 = 43 ∧ (∀ step < 13, lower 118 step ≥ 51) ∧ 4 + 13 + 4 = 21 := by
  decide

end DirectedPacking.TwentyOneFourDigons

def main : IO Unit := do
  for degree in [3, 4] do
    for widths in DirectedPacking.TwentyOneFourDigons.profiles 51 degree 8 do
      IO.println (String.intercalate " " ((degree :: widths).map toString))

#print axioms DirectedPacking.TwentyOneFourDigons.weighted_distance_bound
#print axioms DirectedPacking.TwentyOneFourDigons.absent_large_degree_profiles
#print axioms DirectedPacking.TwentyOneFourDigons.degree_three_profile_count
#print axioms DirectedPacking.TwentyOneFourDigons.degree_four_profile
#print axioms DirectedPacking.TwentyOneFourDigons.root_degree_and_shore
#print axioms DirectedPacking.TwentyOneFourDigons.deletion_schedule
