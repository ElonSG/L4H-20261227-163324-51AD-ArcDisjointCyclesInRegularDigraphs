import Mathlib.Tactic

namespace DirectedPacking.TwentyFour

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
  ((remainingWidths degree (lastLayer - 1) (23 - degree) degree).map
    (fun widths => 1 :: degree :: widths)).filter
      (fun widths => threshold ≤ profileBound degree lastLayer widths)

def shortCycleBounds : List (ℕ × ℕ) :=
  [(98, 6), (92, 7), (58, 9)]

def verifiedProfiles : List (ℕ × ℕ × ℕ × List ℕ) :=
  shortCycleBounds.flatMap fun (threshold, lastLayer) =>
    ([3, 4, 5, 6].filter fun d => threshold ≤ 24 * d).flatMap fun degree =>
      (profiles threshold degree lastLayer).map fun widths =>
        (threshold, degree, lastLayer, widths)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem profile_counts :
    (profiles 98 5 6).length = 118 ∧ (profiles 98 6 6).length = 13 ∧
    (profiles 92 4 7).length = 497 ∧ (profiles 92 5 7).length = 11 ∧
    profiles 92 6 7 = [] ∧
    (profiles 58 3 9).length = 1068 ∧ (profiles 58 4 9).length = 10 ∧
    profiles 58 5 9 = [] ∧ profiles 58 6 9 = [] := by
  decide

theorem no_disjoint_boundary (a c w u p k : ℕ)
    (hk : k ≤ 1) (hA : 3 * a ≤ 2 * (w + u)) (hU : u ≤ c)
    (hBalance : p = w + 2 * c + u) (hP : p ≤ 12 + k) (hW : w ≤ 4 + k) :
    a + c ≤ 7 := by
  omega

theorem two_leaf_star_side (a c w u e p k : ℕ)
    (hk : k ≤ 1) (hA : 3 * a ≤ 2 * (w + u)) (hU : u ≤ c) (hE : e ≤ u)
    (hBalance : p + e = w + 2 * c + u)
    (hP : p ≤ 10 + 2 * k) (hArc : 2 * p + e ≤ 24 + 4 * k)
    (hCap : e ≤ 4) (hW : w ≤ 4 + k) :
    a + c ≤ 8 + k ∧ (8 + k ≤ a + c → e = 4 ∧ p = 10 + 2 * k) := by
  interval_cases k <;> omega

def shortLength (arcs : ℕ) : ℕ :=
  if 98 ≤ arcs then 6
  else if 92 ≤ arcs then 7
  else 9

def lower (arcs : ℕ) : ℕ → ℕ
  | 0 => arcs
  | k + 1 => lower arcs k - shortLength (lower arcs k)

theorem deletion_schedule (digons : ℕ) (hMin : 5 ≤ digons) (hMax : digons ≤ 17) :
    lower (144 - 2 * digons) (17 - digons) ≥ 49 ∧
      (∀ step < 17 - digons, lower (144 - 2 * digons) step ≥ 58) ∧
      digons + (17 - digons) + 4 = 21 := by
  interval_cases digons <;> decide

theorem four_digon_schedule :
    lower 128 11 = 49 ∧ (∀ step < 11, lower 128 step ≥ 58) ∧
      4 + 2 + 11 + 4 = 21 := by
  decide

end DirectedPacking.TwentyFour

def main : IO Unit := do
  for (threshold, degree, lastLayer, widths) in DirectedPacking.TwentyFour.verifiedProfiles do
    IO.println (String.intercalate " " ((threshold :: degree :: lastLayer :: widths).map toString))

#print axioms DirectedPacking.TwentyFour.weighted_distance_bound
#print axioms DirectedPacking.TwentyFour.profile_counts
#print axioms DirectedPacking.TwentyFour.no_disjoint_boundary
#print axioms DirectedPacking.TwentyFour.two_leaf_star_side
#print axioms DirectedPacking.TwentyFour.deletion_schedule
#print axioms DirectedPacking.TwentyFour.four_digon_schedule
