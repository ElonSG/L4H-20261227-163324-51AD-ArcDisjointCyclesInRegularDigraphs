import Mathlib.Tactic

namespace DirectedPacking.TwentySeven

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
  ((remainingWidths degree (lastLayer - 1) (26 - degree) degree).map
    (fun widths => 1 :: degree :: widths)).filter
      (fun widths => threshold ≤ profileBound degree lastLayer widths)

theorem five_digons_supply_four_cycles (n r k : ℕ)
    (hOrder : n = 27) (hR : r ≤ 10) (hWeighted : 2 * n ≤ 30 + 2 * r + k) :
    4 ≤ k := by
  omega

theorem degree_four_uniform {V : Type} (vertices : Finset V) (d : V → ℕ)
    (hOrder : vertices.card = 27) (hCap : ∀ v ∈ vertices, d v ≤ 4)
    (hArcs : 108 ≤ ∑ v ∈ vertices, d v) :
    ∀ v ∈ vertices, d v = 4 := by
  classical
  intro v hv
  have hOthers : (∑ u ∈ vertices.erase v, d u) ≤ 4 * (vertices.erase v).card := by
    calc
      _ ≤ ∑ u ∈ vertices.erase v, 4 :=
        Finset.sum_le_sum fun u hu => hCap u (Finset.mem_of_mem_erase hu)
      _ = _ := by simp [Nat.mul_comm]
  have hCard := Finset.card_erase_of_mem hv
  have hSum := Finset.sum_erase_add _ d hv
  have hVertex := hCap v hv
  omega

def shortCycleBounds : List (ℕ × ℕ) :=
  [(138, 6), (108, 8), (100, 10), (82, 11), (67, 12)]

def certifiedProfiles : List (ℕ × ℕ × ℕ × List ℕ) :=
  shortCycleBounds.flatMap fun (threshold, lastLayer) =>
    ([3, 4, 5, 6].filter fun d => threshold ≤ 27 * d ∧ (threshold ≠ 108 ∨ d ≠ 4)).flatMap
      fun degree => (profiles threshold degree lastLayer).map fun widths =>
        (threshold, degree, lastLayer, widths)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem profile_counts :
    (profiles 138 6 6).length = 170 ∧
    (profiles 108 5 8).length = 30 ∧ profiles 108 6 8 = [] ∧
    profiles 100 4 10 = [] ∧ profiles 100 5 10 = [] ∧ profiles 100 6 10 = [] ∧
    profiles 82 4 11 = [] ∧ profiles 82 5 11 = [] ∧ profiles 82 6 11 = [] ∧
    (profiles 67 3 12).length = 21 ∧
    profiles 67 4 12 = [] ∧ profiles 67 5 12 = [] ∧ profiles 67 6 12 = [] := by
  decide

def shortLength (arcs : ℕ) : ℕ :=
  if 138 ≤ arcs then 6
  else if 108 ≤ arcs then 8
  else if 100 ≤ arcs then 10
  else if 82 ≤ arcs then 11
  else 12

def lower (arcs : ℕ) : ℕ → ℕ
  | 0 => arcs
  | k + 1 => lower arcs k - shortLength (lower arcs k)

theorem deletion_schedule (digons : ℕ) (hMin : 6 ≤ digons)
    (hDigons : digons ≤ 17) :
    lower (162 - 2 * digons) (17 - digons) ≥ 55 ∧
      (∀ step < 17 - digons, lower (162 - 2 * digons) step ≥ 67) ∧
      digons + (17 - digons) + 4 = 21 := by
  interval_cases digons <;> decide

theorem five_digon_schedule :
    lower 136 8 = 60 ∧ (∀ step < 8, lower 136 step ≥ 67) ∧
      5 + 4 + 8 + 4 = 21 := by
  decide

end DirectedPacking.TwentySeven

def main : IO Unit := do
  for (threshold, degree, lastLayer, widths) in DirectedPacking.TwentySeven.certifiedProfiles do
    IO.println (String.intercalate " " ((threshold :: degree :: lastLayer :: widths).map toString))

#print axioms DirectedPacking.TwentySeven.weighted_distance_bound
#print axioms DirectedPacking.TwentySeven.five_digons_supply_four_cycles
#print axioms DirectedPacking.TwentySeven.degree_four_uniform
#print axioms DirectedPacking.TwentySeven.profile_counts
#print axioms DirectedPacking.TwentySeven.deletion_schedule
#print axioms DirectedPacking.TwentySeven.five_digon_schedule
