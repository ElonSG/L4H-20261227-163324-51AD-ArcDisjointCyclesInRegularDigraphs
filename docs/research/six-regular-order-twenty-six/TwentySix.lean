import Mathlib.Tactic

namespace DirectedPacking.TwentySix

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
  ((remainingWidths degree (lastLayer - 1) (25 - degree) degree).map
    (fun widths => 1 :: degree :: widths)).filter
      (fun widths => threshold ≤ profileBound degree lastLayer widths)

theorem five_digons_supply_two_four_cycles (n r k : ℕ)
    (hOrder : n = 26) (hR : r ≤ 10) (hWeighted : 2 * n ≤ 30 + 2 * r + k) :
    2 ≤ k := by
  omega

def shortCycleBounds : List (ℕ × ℕ) :=
  [(92, 7), (64, 11)]

def verifiedProfiles : List (ℕ × ℕ × ℕ × List ℕ) :=
  shortCycleBounds.flatMap fun (threshold, lastLayer) =>
    ([3, 4, 5, 6].filter fun d => threshold ≤ 26 * d).flatMap fun degree =>
      (profiles threshold degree lastLayer).map fun widths =>
        (threshold, degree, lastLayer, widths)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem profile_counts :
    (profiles 92 4 7).length = 1678 ∧ (profiles 92 5 7).length = 153 ∧
    (profiles 92 6 7).length = 9 ∧ (profiles 64 3 11).length = 175 ∧
    profiles 64 4 11 = [] ∧ profiles 64 5 11 = [] ∧ profiles 64 6 11 = [] := by
  decide

def shortLength (arcs : ℕ) : ℕ :=
  if 92 ≤ arcs then 7 else 11

def lower (arcs : ℕ) : ℕ → ℕ
  | 0 => arcs
  | k + 1 => lower arcs k - shortLength (lower arcs k)

theorem deletion_schedule (digons : ℕ) (hMin : 6 ≤ digons)
    (hDigons : digons ≤ 17) :
    lower (156 - 2 * digons) (17 - digons) ≥ 53 ∧
      (∀ step < 17 - digons, lower (156 - 2 * digons) step ≥ 64) ∧
      digons + (17 - digons) + 4 = 21 := by
  interval_cases digons <;> decide

theorem five_digon_schedule :
    lower 138 10 = 56 ∧ (∀ step < 10, lower 138 step ≥ 64) ∧
      5 + 2 + 10 + 4 = 21 := by
  decide

end DirectedPacking.TwentySix

def main : IO Unit := do
  for (threshold, degree, lastLayer, widths) in DirectedPacking.TwentySix.verifiedProfiles do
    IO.println (String.intercalate " " ((threshold :: degree :: lastLayer :: widths).map toString))

#print axioms DirectedPacking.TwentySix.weighted_distance_bound
#print axioms DirectedPacking.TwentySix.five_digons_supply_two_four_cycles
#print axioms DirectedPacking.TwentySix.profile_counts
#print axioms DirectedPacking.TwentySix.deletion_schedule
#print axioms DirectedPacking.TwentySix.five_digon_schedule
