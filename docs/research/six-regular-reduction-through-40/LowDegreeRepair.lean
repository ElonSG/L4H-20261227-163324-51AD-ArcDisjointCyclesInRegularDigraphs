import Mathlib.Tactic

namespace DirectedPacking.LowDegreeRepair

theorem copied_vertex_bounds :
    (42 + 3) / 4 = 11 ∧ (43 + 3) / 4 = 11 ∧ (43 + 2) / 3 = 15 := by decide

theorem degree_deficit_after_copy_and_project (degree removed : ℕ)
    (hInitial : 4 ≤ degree) (hRemoved : removed ≤ 2)
    (hSingle : degree = 4 → removed ≤ 1) :
    3 ≤ degree - removed := by omega

theorem project_arc_disjoint {V : Type*} [DecidableEq V]
    (w : V) (u v : V) (i j : ℕ) (ownership : V → ℕ → Prop)
    (hNoLoop : u ≠ v)
    (hUnique : ∀ s a b, s ≠ w → ownership s a → ownership s b → a = b)
    (hFirst : ownership u i ∧ ownership v i)
    (hSecond : ownership u j ∧ ownership v j) : i = j := by
  by_cases h : u = w
  · exact hUnique v i j (by intro hv; exact hNoLoop (h.trans hv.symm)) hFirst.2 hSecond.2
  · exact hUnique u i j h hFirst.1 hSecond.1

theorem avoid_low_vertex (n digons : ℕ) (hOrder : n = 41) (hDigons : digons = 9)
    (deletedLength : ℕ) (hLength : deletedLength ≤ n + 1) :
    186 ≤ 6 * n - 2 * digons - deletedLength := by omega

def density (arcs : ℕ) : ℕ := (291 * 41 - 38 * arcs) / 253

def bound (arcs : ℕ) : ℕ :=
  let g := density arcs
  let p := 41 - g
  if 7 ≤ g ∧ 0 < p ∧ p < g ∧ p ≤ 21 ∧ g + 6 * p + (63 * p) / 38 ≤ arcs + 3
  then g - 1
  else g

def lower (arcs : ℕ) : ℕ → ℕ
  | 0 => arcs
  | step + 1 => lower arcs step - bound (lower arcs step)

theorem repaired_nine_digon_schedule :
    lower (186 - 11 - 15) 3 = 84 ∧
      83 ≤ lower (186 - 11 - 15) 3 ∧
      9 + 3 + 2 + 3 + 4 = 21 := by decide

end DirectedPacking.LowDegreeRepair

#print axioms DirectedPacking.LowDegreeRepair.copied_vertex_bounds
#print axioms DirectedPacking.LowDegreeRepair.degree_deficit_after_copy_and_project
#print axioms DirectedPacking.LowDegreeRepair.project_arc_disjoint
#print axioms DirectedPacking.LowDegreeRepair.avoid_low_vertex
#print axioms DirectedPacking.LowDegreeRepair.repaired_nine_digon_schedule
