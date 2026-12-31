import Mathlib.Tactic

namespace DirectedPacking.SixThroughFortyFour

theorem improved_witness_count (a w u matching balancedWitnesses : ℕ)
    (hMatching : 2 * matching + balancedWitnesses ≤ a)
    (hWitnesses : 2 * a = w + matching + balancedWitnesses)
    (hTwin : balancedWitnesses ≤ u) :
    3 * a ≤ 2 * w + u := by
  omega

theorem directional_budget (b a c w u e p k : ℕ)
    (hA : 3 * a ≤ 2 * w + u) (hE : e ≤ u)
    (hP : p + e = w + 2 * c + u)
    (hW : w ≤ b + k) (hCap : 2 * p + e ≤ 6 * b + 4 * k) :
    12 * (a + c) ≤ 20 * b + 14 * k + e := by
  omega

theorem combined_budget (n b r left right k1 k2 e1 e2 : ℕ)
    (hOrder : n = r + left + right) (hR : r ≤ 2 * b)
    (hMarks : e1 + e2 ≤ 8 * (2 * b - r))
    (hLeft : 12 * left ≤ 20 * b + 14 * k1 + e1)
    (hRight : 12 * right ≤ 20 * b + 14 * k2 + e2) :
    12 * n ≤ 56 * b + 4 * r + 14 * (k1 + k2) ∧
      12 * n ≤ 64 * b + 14 * (k1 + k2) := by
  omega

theorem direction_without_four_cycle (b a c w u e p singleWitnesses : ℕ)
    (hPaired : 2 * a ≤ w + singleWitnesses)
    (hBudget : p + singleWitnesses ≤ 3 * b)
    (hUses : p + e = w + 2 * c + u) (hException : e ≤ u) :
    2 * (a + c) ≤ 3 * b := by
  omega

theorem nine_digons (n r left right : ℕ)
    (hOrder : n = r + left + right) (hR : r ≤ 18)
    (hLeft : 2 * left ≤ 27) (hRight : 2 * right ≤ 27) :
    n ≤ 44 := by
  omega

theorem eight_digons_at_forty_five (r left right k1 k2 : ℕ)
    (hOrder : 45 = r + left + right) (hR : r ≤ 16)
    (hBudget : 540 ≤ 448 + 4 * r + 14 * (k1 + k2))
    (hDisjointLeft : r = 16 → 6 * left ≤ 80 + 4 * k1)
    (hDisjointRight : r = 16 → 6 * right ≤ 80 + 4 * k2) :
    3 ≤ k1 + k2 := by
  by_contra hk
  have hDisjoint : r = 16 := by omega
  have hl := hDisjointLeft hDisjoint
  have hr := hDisjointRight hDisjoint
  omega

theorem disjoint_budget (b a c w u p k : ℕ)
    (hA : 3 * a ≤ 2 * w + u) (hP : p = w + 2 * c + u)
    (hW : w ≤ b + k) (hCap : p ≤ 3 * b + k) :
    6 * (a + c) ≤ 10 * b + 4 * k := by
  omega

def lower (n : ℤ) : ℕ → ℤ → ℤ
  | 0, m => m
  | k + 1, m => (291 * lower n k m - 291 * n + 252) / 253

theorem cycle_deletion_schedules (n : ℤ) (hMin : 45 ≤ n) (hMax : n ≤ 48) (b : ℕ)
    (hbMin : 7 ≤ b) (hbMax : b ≤ 9) :
    let k := if b = 9 then 1 else 11 - b
    let deletions := 17 - b - k
    lower n deletions (6 * n - 2 * b - 4 * k) ≥ 2 * n + 1 ∧
      b + k + deletions + 4 = 21 := by
  interval_cases n <;> interval_cases b <;> decide

end DirectedPacking.SixThroughFortyFour

#print axioms DirectedPacking.SixThroughFortyFour.improved_witness_count
#print axioms DirectedPacking.SixThroughFortyFour.directional_budget
#print axioms DirectedPacking.SixThroughFortyFour.combined_budget
#print axioms DirectedPacking.SixThroughFortyFour.direction_without_four_cycle
#print axioms DirectedPacking.SixThroughFortyFour.nine_digons
#print axioms DirectedPacking.SixThroughFortyFour.eight_digons_at_forty_five
#print axioms DirectedPacking.SixThroughFortyFour.disjoint_budget
#print axioms DirectedPacking.SixThroughFortyFour.cycle_deletion_schedules
