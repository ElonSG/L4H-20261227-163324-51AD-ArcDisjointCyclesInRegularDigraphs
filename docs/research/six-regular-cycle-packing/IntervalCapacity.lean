import Mathlib.Tactic

namespace DirectedPacking.IntervalCapacity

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

def validTail (d previous : ℕ) : List ℕ → Prop
  | [] => True
  | width :: tail =>
      0 < width ∧ d ≤ previous * width ∧ (tail = [] → d ≤ width) ∧ validTail d width tail

private theorem validTail_length_le_sum {d previous : ℕ} {widths : List ℕ}
    (h : validTail d previous widths) : widths.length ≤ widths.sum := by
  induction widths generalizing previous with
  | nil => simp
  | cons width tail ih =>
    obtain ⟨hPositive, _, _, hTail⟩ := h
    have hLength := ih hTail
    simp only [List.length_cons, List.sum_cons]
    omega

theorem remainingWidths_complete {d previous : ℕ} {widths : List ℕ}
    (h : validTail d previous widths) :
    widths ∈ remainingWidths d widths.length widths.sum previous := by
  induction widths generalizing previous with
  | nil => simp [remainingWidths]
  | cons width tail ih =>
    obtain ⟨hPositive, hPair, hLast, hTail⟩ := h
    have hLength := validTail_length_le_sum hTail
    have hRange : width ∈ List.range' 1 (width + tail.sum - tail.length) := by
      apply List.mem_range'.mpr
      refine ⟨width - 1, by omega, ?_⟩
      simp
      omega
    have hFinal : tail.length ≠ 0 ∨ d ≤ width := by
      by_cases hz : tail.length = 0
      · exact Or.inr (hLast (List.length_eq_zero_iff.mp hz))
      · exact Or.inl hz
    simp only [List.length_cons, List.sum_cons, remainingWidths, List.mem_flatMap]
    refine ⟨width, hRange, ?_⟩
    simp only [Nat.add_sub_cancel_left]
    split
    · exact List.mem_map.mpr ⟨tail, ih hTail, rfl⟩
    · rename_i hGuard
      exact False.elim (hGuard ⟨hPair, hFinal⟩)

def capacity : List ℕ → ℕ
  | first :: second :: tail => first * second + capacity (second :: tail)
  | _ => 0

def interior (widths : List ℕ) : ℕ :=
  (widths.map (fun width => width * (width - 1) / 2)).sum

def intervalDebit (d g : ℕ) (widths : Array ℕ) (left right : ℕ) : ℕ :=
  let size := ((List.range (right - left)).map fun i => widths[(left + i)]!).sum
  let inside := size * (size - 1) / 2
  let insideCap :=
    if size ≤ g ∧ d < size then min inside (d * size - d * (d + 1) / 2) else inside
  let toHigher := if right < widths.size then widths[right - 1]! * widths[right]! else 0
  let toLower :=
    if left = 0 then 0
    else widths[left - 1]! * widths[left]! - if right < widths.size then d else 0
  d * size - (insideCap + toHigher + toLower)

def debitSteps (debit : ℕ → ℕ → ℕ) : ℕ → Array ℕ
  | 0 => #[0]
  | r + 1 =>
    let earlier := debitSteps debit r
    let values := (List.range (r + 1)).map fun l => earlier[l]! + debit l (r + 1)
    earlier.push (values.foldl max 0)

private theorem foldl_max_le (scores : List ℕ) (initial bound : ℕ)
    (hInitial : initial ≤ bound) (hScores : ∀ v ∈ scores, v ≤ bound) :
    scores.foldl max initial ≤ bound := by
  induction scores generalizing initial with
  | nil => exact hInitial
  | cons first rest ih =>
    apply ih
    · exact max_le hInitial (hScores first (by simp))
    · intro v hv
      exact hScores v (by simp [hv])

theorem debitSteps_size (debit : ℕ → ℕ → ℕ) (r : ℕ) :
    (debitSteps debit r).size = r + 1 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [debitSteps, ih]

private theorem push_last (xs : Array ℕ) (x : ℕ) : (xs.push x)[xs.size]! = x := by
  have h : xs.size < (xs.push x).size := by simp
  rw [getElem!_pos (xs.push x) xs.size h, Array.getElem_push_eq]

private theorem push_earlier (xs : Array ℕ) (x i : ℕ) (hi : i < xs.size) :
    (xs.push x)[i]! = xs[i]! := by
  have h : i < (xs.push x).size := by simp; omega
  rw [getElem!_pos (xs.push x) i h, getElem!_pos xs i hi, Array.getElem_push_lt hi]

theorem debitSteps_upper (debit : ℕ → ℕ → ℕ) (actual : ℕ → ℕ)
    (hLocal : ∀ l r, l < r → actual l + debit l r ≤ actual r) (r i : ℕ) (hi : i ≤ r) :
    (debitSteps debit r)[i]! ≤ actual i := by
  induction r generalizing i with
  | zero =>
    have : i = 0 := by omega
    subst i
    simp [debitSteps]
  | succ r ih =>
    by_cases hLast : i = r + 1
    · subst i
      have hSize := debitSteps_size debit r
      let values := (List.range (r + 1)).map fun l => (debitSteps debit r)[l]! + debit l (r + 1)
      have hGet := push_last (debitSteps debit r) (values.foldl max 0)
      rw [hSize] at hGet
      change ((debitSteps debit r).push (values.foldl max 0))[r + 1]! ≤ actual (r + 1)
      rw [hGet]
      apply foldl_max_le _ _ _ (Nat.zero_le _)
      intro value hValue
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hValue
      have hL : l < r + 1 := List.mem_range.mp hl
      exact (Nat.add_le_add_right (ih l (by omega)) _).trans (hLocal l (r + 1) hL)
    · have hEarlier : i < (debitSteps debit r).size := by
        rw [debitSteps_size]
        omega
      simp only [debitSteps]
      rw [push_earlier _ _ _ hEarlier]
      exact ih i (by omega)

theorem interval_deficit_sound (d size internal internalCap outgoing outgoingCap actual : ℕ)
    (hDegree : d * size = internal + outgoing + actual)
    (hInternal : internal ≤ internalCap) (hOutgoing : outgoing ≤ outgoingCap) :
    d * size - (internalCap + outgoingCap) ≤ actual := by omega

def firstBound (d g : ℕ) (widths : List ℕ) : ℕ :=
  let C := capacity widths
  interior widths + C + d + (C - d * g) / 2

def profileBound (n d g : ℕ) (widths : List ℕ) : ℕ :=
  let byIntervals := (debitSteps (intervalDebit d g widths.toArray) widths.length)[widths.length]!
  min (firstBound d g widths) (n * d - byIntervals)

def relevantProfiles (n d g threshold : ℕ) : List (List ℕ) :=
  ((remainingWidths d (g - 1) (n - 1 - d) d).map (fun tail => 1 :: d :: tail)).filter
    fun widths => threshold ≤ firstBound d g widths

def admissibleProfiles (n d g threshold : ℕ) : List (List ℕ) :=
  (relevantProfiles n d g threshold).filter fun widths => threshold ≤ profileBound n d g widths

def degreeSixCases : List (ℕ × ℕ × ℕ × ℕ) :=
  [(28, 120, 5, 8), (29, 156, 6, 7), (30, 99, 4, 11)]

def cases : List (ℕ × ℕ × ℕ × ℕ × List ℕ) :=
  degreeSixCases.flatMap fun (n, arcs, d, g) =>
    (admissibleProfiles n d g arcs).map (n, arcs, d, g, ·)

def profileThresholds : List (ℕ × List ℕ) :=
  [ (27, [163, 163, 163, 155, 136, 112, 102, 87, 79, 74, 55, 55])
  , (28, [169, 169, 169, 167, 143, 123, 109, 96, 85, 78, 64, 57])
  , (29, [175, 175, 175, 175, 158, 137, 115, 104, 92, 84, 80, 59, 59])
  , (30, [181, 181, 181, 181, 170, 146, 124, 112, 101, 89, 84, 61, 61]) ]

def degreeSixThresholds : List (ℕ × ℕ × ℕ) :=
  [(28, 143, 7), (28, 120, 8), (28, 112, 9), (28, 103, 10), (28, 93, 11),
    (28, 82, 12), (28, 70, 13),
    (29, 156, 7), (29, 141, 8), (29, 115, 9), (29, 106, 10), (29, 96, 11),
    (29, 85, 12), (29, 73, 14),
    (30, 146, 8), (30, 129, 9), (30, 120, 10), (30, 99, 11), (30, 88, 13), (30, 75, 14)]

def thresholdChecks (n threshold g : ℕ) : List (ℕ × ℕ) :=
  ([3,4,5,6].filter fun d => threshold ≤ n * d).map fun d =>
    (d, (admissibleProfiles n d g threshold).length)

def boundAt (cutoffs : List ℕ) (arcs : ℕ) : ℕ :=
  match cutoffs.findIdx? (fun lower => lower ≤ arcs) with
  | some i => i + 3
  | none => arcs + 1

def afterDeletions (cutoffs : List ℕ) (arcs : ℕ) : ℕ → ℕ
  | 0 => arcs
  | t + 1 => afterDeletions cutoffs (arcs - boundAt cutoffs arcs) t

def supplementalBound (n arcs : ℕ) (cutoffs : List ℕ) : ℕ :=
  degreeSixThresholds.foldl (fun best (order, threshold, length) =>
    if n = order ∧ threshold ≤ arcs then min best length else best) (boundAt cutoffs arcs)

def afterSupplementalDeletions (n : ℕ) (cutoffs : List ℕ) (arcs : ℕ) : ℕ → ℕ
  | 0 => arcs
  | t + 1 =>
    afterSupplementalDeletions n cutoffs (arcs - supplementalBound n arcs cutoffs) t

theorem disjoint_six_digon_schedules :
    (profileThresholds.drop 1).map (fun (n, cutoffs) =>
      afterSupplementalDeletions n cutoffs (6 * n - 12 - 6) 10) = [57, 59, 61] := by decide

theorem checked_schedules :
    profileThresholds.all (fun (n, cutoffs) =>
      decide (2 * n + 1 ≤ afterDeletions cutoffs (6 * n - 14) 10 ∧
        2 * n + 1 ≤ afterDeletions cutoffs (6 * n - 16) 10)) = true := by decide

theorem conditional_27_capacity (n r left right : ℕ)
    (hOrder : n = r + left + right) (hMin : 27 ≤ n) (hEnds : r ≤ 11)
    (hLeft : 2 * left + 2 ≤ 18) (hRight : 2 * right + 2 ≤ 18) :
    n = 27 ∧ r = 11 := by omega

end DirectedPacking.IntervalCapacity

open DirectedPacking.IntervalCapacity

def main : IO Unit := do
  for (n, cutoffs) in profileThresholds do
    for (m, index) in cutoffs.zipIdx do
      if m ≤ 6 * n then
        let checks := thresholdChecks n m (index + 3)
        IO.println (String.intercalate " " ((n :: m :: (index + 3) :: checks.flatMap (fun (d,c) => [d,c])).map toString))
  for (n, m, g) in degreeSixThresholds do
    let checks := thresholdChecks n m g
    IO.println (String.intercalate " " ((n :: m :: g :: checks.flatMap (fun (d,c) => [d,c])).map toString))
  for (n, m, d, g, widths) in cases do
    IO.println (String.intercalate " " ((n :: m :: d :: g :: widths).map toString))

#print axioms DirectedPacking.IntervalCapacity.debitSteps_upper
#print axioms DirectedPacking.IntervalCapacity.remainingWidths_complete
#print axioms DirectedPacking.IntervalCapacity.interval_deficit_sound
#print axioms DirectedPacking.IntervalCapacity.checked_schedules
#print axioms DirectedPacking.IntervalCapacity.disjoint_six_digon_schedules
