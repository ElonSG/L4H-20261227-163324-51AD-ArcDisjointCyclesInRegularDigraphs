import Mathlib.Tactic

namespace DirectedPacking.SixThroughFortyNine

structure Direction where
  unbalanced : ℕ
  balanced : ℕ
  witnesses : ℕ
  twins : ℕ
  exceptions : ℕ
  uses : ℕ

def Direction.centers (d : Direction) : ℕ := d.unbalanced + d.balanced

def Direction.Valid (r : ℕ) (d : Direction) : Prop :=
  3 * d.unbalanced ≤ 2 * (d.witnesses + d.twins) ∧
  d.exceptions ≤ d.twins ∧ d.twins ≤ d.balanced ∧
  d.uses + d.exceptions = d.witnesses + 2 * d.balanced + d.twins ∧
  d.uses ≤ 2 * r ∧ d.witnesses ≤ 9 ∧ 2 * d.uses + d.exceptions ≤ 54

theorem nine_without_four_cycles {r : ℕ} (left right : Direction)
    (hL : left.Valid r) (hR : right.Valid r)
    (hVertices : 50 ≤ r + left.centers + right.centers) (hr : r ≤ 17)
    (hUses : left.uses + right.uses ≤ 3 * r)
    (hMarked : left.exceptions + right.exceptions + 4 * r ≤ 72)
    : False := by
  rcases left with ⟨la, lc, lw, lu, le, lp⟩
  rcases right with ⟨ra, rc, rw, ru, re, rp⟩
  simp only [Direction.Valid] at hL hR
  simp only [Direction.centers] at hVertices
  simp only at hUses hMarked
  rcases hL with ⟨hlA, hlE, hlU, hlP, hlCap, hlW, hlC⟩
  rcases hR with ⟨hrA, hrE, hrU, hrP, hrCap, hrW, hrC⟩
  omega

theorem disjoint_incidence_equality {a c w u p : ℕ}
    (hA : 3 * a ≤ 2 * (w + u)) (hU : u ≤ c)
    (hP : p = w + 2 * c + u) (hW : w ≤ 9) (hCapacity : p ≤ 27)
    (hLarge : 16 ≤ a + c) :
    a = 10 ∧ c = 6 ∧ w = 9 ∧ u = 6 ∧ p = 27 := by
  omega

theorem seven_with_disjoint_digons {a c w u p : ℕ}
    (hA : 3 * a ≤ 2 * (w + u)) (hU : u ≤ c) (hW : w ≤ 14)
    (hP : p = w + 2 * c + u) (hCapacity : p ≤ 28) :
    a + c ≤ 17 := by
  omega

theorem seven_with_intersection {a c w u e p : ℕ}
    (hA : 3 * a ≤ 2 * (w + u)) (hU : u ≤ c) (hE₁ : e ≤ u)
    (hP : p + e = w + 2 * c + u) (hCapacity : p ≤ 26) (hE₂ : e ≤ 4) :
    a + c ≤ 18 := by
  omega

theorem disjoint_center_bound {a c w u p : ℕ}
    (hA : 3 * a ≤ 2 * (w + u)) (hU : u ≤ c)
    (hP : p = w + 2 * c + u) (hW : w ≤ 9) (hCapacity : p ≤ 27) :
    a + c ≤ 16 := by
  omega

theorem fewer_than_two_four_cycles {n b r t k : ℕ}
    (hN : 50 ≤ n) (hB : b = 8) (hR : r ≤ 2 * b)
    (hPart : n = r + t) (hBound : 3 * t ≤ 12 * b + 4 * k) :
    2 ≤ k := by
  omega

def lower (n : ℤ) : ℕ → ℤ → ℤ
  | 0, m => m
  | k + 1, m => (291 * lower n k m - 291 * n + 252) / 253

theorem seven_deletions (n : ℤ) (hn : 50 ≤ n) (hm : n ≤ 72) :
    lower n 7 (6 * n - 24) ≥ 2 * n + 1 ∧
    lower n 7 (6 * n - 22) ≥ 2 * n + 1 := by
  interval_cases n <;> decide

end DirectedPacking.SixThroughFortyNine

#print axioms DirectedPacking.SixThroughFortyNine.nine_without_four_cycles
#print axioms DirectedPacking.SixThroughFortyNine.disjoint_incidence_equality
#print axioms DirectedPacking.SixThroughFortyNine.seven_deletions
#print axioms DirectedPacking.SixThroughFortyNine.seven_with_disjoint_digons
#print axioms DirectedPacking.SixThroughFortyNine.seven_with_intersection
#print axioms DirectedPacking.SixThroughFortyNine.disjoint_center_bound
#print axioms DirectedPacking.SixThroughFortyNine.fewer_than_two_four_cycles
