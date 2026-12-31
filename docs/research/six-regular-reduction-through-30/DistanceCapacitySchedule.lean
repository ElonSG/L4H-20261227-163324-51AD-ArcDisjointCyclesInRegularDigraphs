import Mathlib.Tactic

namespace DirectedPacking.DistanceCapacitySchedule

private theorem foldl_max_ge_initial (scores : List ℕ) (initial : ℕ) :
    initial ≤ scores.foldl max initial := by
  induction scores generalizing initial with
  | nil => exact le_rfl
  | cons first rest ih => exact (le_max_left initial first).trans (ih (max initial first))

private theorem foldl_max_ge_of_mem (scores : List ℕ) (initial score : ℕ)
    (h : score ∈ scores) : score ≤ scores.foldl max initial := by
  induction scores generalizing initial with
  | nil => simp at h
  | cons first rest ih =>
    simp only [List.mem_cons] at h
    change score ≤ rest.foldl max (max initial first)
    rcases h with rfl | h
    · exact (le_max_right _ _).trans (foldl_max_ge_initial rest _)
    · exact ih _ h

def admissible (d : ℕ) : ℕ → ℕ → ℕ → List ℕ → Prop
  | 0, budget, _, widths => budget = 0 ∧ widths = []
  | steps + 1, budget, prev, widths =>
      ∃ w tail, widths = w :: tail ∧ 0 < w ∧ w + steps ≤ budget ∧ d ≤ prev * w ∧
        (steps = 0 → d ≤ w) ∧ admissible d steps (budget - w) w tail

def extensionScore (prev : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: tail => w * (w - 1) + 3 * prev * w + extensionScore w tail

def rowIndex (n budget prev : ℕ) : ℕ := budget * (n + 1) + prev

def capacityRow (n d steps : ℕ) (previous : Array ℕ) : Array ℕ :=
  (Array.range ((n + 1) * (n + 1))).map fun i =>
    let budget := i / (n + 1)
    let prev := i % (n + 1)
    let scores := (List.range' 1 (budget - steps)).map fun w =>
      let score := previous[(rowIndex n (budget - w) w)]!

      if d ≤ prev * w ∧ (steps ≠ 0 ∨ d ≤ w) ∧ 0 < score then
        w * (w - 1) + 3 * prev * w + score
      else 0
    scores.foldl max 0

def maxExtension (n d : ℕ) : ℕ → Array ℕ
  | 0 => (Array.range ((n + 1) * (n + 1))).map fun i => if i < n + 1 then 1 else 0
  | steps + 1 => capacityRow n d steps (maxExtension n d steps)

theorem maxExtension_upper (n d steps budget prev : ℕ) (widths : List ℕ)
    (hBudget : budget ≤ n) (hPrevious : prev ≤ n)
    (hPath : admissible d steps budget prev widths) :
    extensionScore prev widths + 1 ≤ (maxExtension n d steps)[(rowIndex n budget prev)]! := by
  induction steps generalizing budget prev widths with
  | zero =>
    obtain ⟨rfl, rfl⟩ := hPath
    have hPrev : prev < n + 1 := by omega
    have hSize : n + 1 ≤ (n + 1) * (n + 1) := by nlinarith
    have hIndex : prev < (n + 1) * (n + 1) := hPrev.trans_le hSize
    simp [extensionScore, maxExtension, rowIndex, getElem!_pos, hIndex, hPrevious]
  | succ steps ih =>
    obtain ⟨w, tail, rfl, hw, hFits, hProduct, hLast, hRest⟩ := hPath
    have hwBound : w ≤ n := by omega
    have hRec := ih (budget - w) w tail (by omega) hwBound hRest
    have hDiv : rowIndex n budget prev / (n + 1) = budget := by
      unfold rowIndex
      rw [Nat.mul_comm budget, Nat.mul_add_div (by omega : 0 < n + 1)]
      rw [Nat.div_eq_of_lt (by omega : prev < n + 1), Nat.add_zero]
    have hMod : rowIndex n budget prev % (n + 1) = prev := by
      unfold rowIndex
      rw [Nat.mul_comm budget, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : prev < n + 1)]
    have hIndex : rowIndex n budget prev < (n + 1) * (n + 1) := by
      unfold rowIndex
      calc
        _ < (budget + 1) * (n + 1) := by rw [Nat.add_mul]; omega
        _ ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right _ (by omega)
    have hMem : w ∈ List.range' 1 (budget - steps) := by
      simp only [List.mem_range'_1]
      omega
    have hCond : d ≤ prev * w ∧ (steps ≠ 0 ∨ d ≤ w) ∧ 0 < (maxExtension n d steps)[(rowIndex n (budget - w) w)]! := by
      constructor
      · exact hProduct
      have hPos : 0 < (maxExtension n d steps)[(rowIndex n (budget - w) w)]! := by omega
      refine ⟨?_, hPos⟩
      · by_cases hs : steps = 0
        · exact Or.inr (hLast hs)
        · exact Or.inl hs
    let scores := (List.range' 1 (budget - steps)).map fun width =>
      if d ≤ prev * width ∧ (steps ≠ 0 ∨ d ≤ width) ∧ 0 < (maxExtension n d steps)[(rowIndex n (budget - width) width)]! then
        width * (width - 1) + 3 * prev * width +
          (maxExtension n d steps)[(rowIndex n (budget - width) width)]!
      else 0
    have hScore : w * (w - 1) + 3 * prev * w +
        (maxExtension n d steps)[(rowIndex n (budget - w) w)]! ∈ scores := by
      unfold scores
      exact List.mem_map.mpr ⟨w, hMem, by simp [hCond]⟩
    calc
      extensionScore prev (w :: tail) + 1 ≤
          w * (w - 1) + 3 * prev * w +
            (maxExtension n d steps)[(rowIndex n (budget - w) w)]! := by
        simp only [extensionScore]
        omega
      _ ≤ scores.foldl max 0 := foldl_max_ge_of_mem scores 0 _ hScore
      _ = (maxExtension n d (steps + 1))[(rowIndex n budget prev)]! := by
        simp [maxExtension, capacityRow, getElem!_pos, hIndex, hDiv, hMod, scores]

def boundFromRow (n g d : ℕ) (row : Array ℕ) : ℕ :=
  let s := row[(rowIndex n (n - 1 - d) d)]!
  min (n * d) ((d * (d - 1) + 5 * d + (s - 1) - g * d) / 2)

def arcCapacity (n g d : ℕ) : ℕ :=
  boundFromRow n g d (maxExtension n d (g - 1))
theorem arcCapacity_upper (n g d arcs : ℕ) (hD : d ≤ n) (hDegreeBound : arcs ≤ n * d)
    (tail : List ℕ) (hPath : admissible d (g - 1) (n - 1 - d) d tail)
    (hWeightBound : 2 * arcs + g * d ≤ d * (d - 1) + 5 * d + extensionScore d tail) :
    arcs ≤ arcCapacity n g d := by
  have hScore := maxExtension_upper n d (g - 1) (n - 1 - d) d tail (by omega) hD hPath
  simp only [arcCapacity, boundFromRow, le_min_iff]
  constructor
  · exact hDegreeBound
  · omega

theorem component_loss (n r left right : ℕ) (hOrder : n = r + left + right)
    (hMin : 31 ≤ n) (hDeficit : r ≤ 12)
    (hLeft : 2 * left + 2 ≤ 21) (hRight : 2 * right + 2 ≤ 21) : False := by
  omega


def threshold (n g : ℕ) : ℕ :=
  1 + ([1, 2, 3, 4, 5, 6].map (arcCapacity n g)).foldl max 0

theorem threshold_upper (n g d arcs : ℕ)
    (hDegree : 1 ≤ d ∧ d ≤ 6) (hCap : arcs ≤ arcCapacity n g d) :
    arcs < threshold n g := by
  have hMem : arcCapacity n g d ∈ [1, 2, 3, 4, 5, 6].map (arcCapacity n g) := by
    apply List.mem_map.mpr
    refine ⟨d, ?_, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hBound := foldl_max_ge_of_mem _ 0 _ hMem
  unfold threshold
  omega

def thresholdTable : List (ℕ × List ℕ) := [
  (27, [163, 163, 163, 163, 141, 122, 109, 100, 82, 78, 55, 55]),
  (28, [169, 169, 169, 169, 157, 137, 113, 113, 93, 85, 64, 57]),
  (29, [175, 175, 175, 175, 174, 146, 125, 117, 105, 88, 84, 59, 59]),
  (30, [181, 181, 181, 181, 181, 156, 138, 121, 118, 98, 91, 61, 61]),
  (31, [187, 187, 187, 187, 187, 173, 153, 125, 125, 110, 94, 89, 63, 63]),
  (32, [193, 193, 193, 193, 193, 192, 161, 139, 129, 123, 103, 97, 73, 65]),
  (33, [199, 199, 199, 199, 199, 199, 173, 154, 133, 133, 115, 100, 95, 67, 67]),
  (34, [205, 205, 205, 205, 205, 205, 190, 170, 142, 137, 128, 108, 103, 69, 69]),
  (35, [211, 211, 211, 211, 211, 211, 209, 176, 155, 141, 141, 120, 106, 100, 71, 71]),
  (36, [217, 217, 217, 217, 217, 217, 217, 189, 170, 145, 145, 133, 113, 109, 82, 73]),
  (37, [223, 223, 223, 223, 223, 223, 223, 208, 186, 156, 149, 147, 125, 112, 106, 75, 75]),
  (38, [229, 229, 229, 229, 229, 229, 229, 227, 191, 171, 153, 153, 138, 118, 115, 77, 77]),
  (39, [235, 235, 235, 235, 235, 235, 235, 235, 206, 187, 159, 157, 152, 130, 118, 111, 79, 79]),
  (40, [241, 241, 241, 241, 241, 241, 241, 241, 225, 201, 172, 161, 161, 143, 123, 121, 91, 81])
]

def lengthFor (thresholds : List ℕ) (arcs : ℕ) : ℕ :=
  match thresholds.findIdx? (fun lower => lower ≤ arcs) with
  | some i => i + 3
  | none => arcs + 1

def afterDeletions (thresholds : List ℕ) (arcs : ℕ) : ℕ → ℕ
  | 0 => arcs
  | t + 1 => afterDeletions thresholds (arcs - lengthFor thresholds arcs) t

def fourCycleCount (n b : ℕ) : ℕ := min (17 - b) (2 * n - 10 * b)

theorem available_four_cycles (n b r available : ℕ)
    (hR : r ≤ 2 * b) (hWeighted : 2 * n ≤ 6 * b + 2 * r + available) :
    fourCycleCount n b ≤ available := by
  unfold fourCycleCount
  apply (min_le_right _ _).trans
  omega

def mainSchedulesGood (n : ℕ) (cutoffs : List ℕ) : Bool :=
  (List.range' 5 13).all fun b =>
    if n > 6 * b ∨ (b = 6 ∧ n ≤ 30) ∨ (b = 7 ∧ n ≤ 35) then true
    else
      let k := fourCycleCount n b
      decide (2 * n + 1 ≤ afterDeletions cutoffs (6 * n - 2 * b - 4 * k) (17 - b - k) ∧
        b + k + (17 - b - k) + 4 = 21)

def sevenSchedulesGood (n : ℕ) (cutoffs : List ℕ) : Bool :=
  if n > 35 then true
  else decide (2 * n + 1 ≤ afterDeletions cutoffs (6 * n - 18) 9 ∧
    2 * n + 1 ≤ afterDeletions cutoffs (6 * n - 14 - (n + 5) / 5) 9 ∧
    7 + 1 + 9 + 4 = 21)

theorem capacitySchedules :
    thresholdTable.all (fun (n, cutoffs) =>
      mainSchedulesGood n cutoffs && sevenSchedulesGood n cutoffs) = true := by decide

def thresholdsForOrder (n : ℕ) : List ℕ := Id.run do
  let degrees := [1, 2, 3, 4, 5, 6]
  let mut rows := degrees.map fun d => (d, maxExtension n d 0)
  let mut result := []
  for g in [2:((n + 1) / 2 + 1)] do
    rows := rows.map fun (d, row) => (d, capacityRow n d (g - 2) row)
    if 3 ≤ g then
      let bounds := rows.map fun (d, row) => boundFromRow n g d row
      result := (1 + bounds.foldl max 0) :: result
  return result.reverse

def main : IO Unit := do
  for n in List.range' 27 14 do
    IO.println (String.intercalate " " ((n :: thresholdsForOrder n).map toString))

end DirectedPacking.DistanceCapacitySchedule

def main : IO Unit := DirectedPacking.DistanceCapacitySchedule.main

#print axioms DirectedPacking.DistanceCapacitySchedule.maxExtension_upper
#print axioms DirectedPacking.DistanceCapacitySchedule.arcCapacity_upper
#print axioms DirectedPacking.DistanceCapacitySchedule.threshold_upper
#print axioms DirectedPacking.DistanceCapacitySchedule.available_four_cycles
#print axioms DirectedPacking.DistanceCapacitySchedule.capacitySchedules
