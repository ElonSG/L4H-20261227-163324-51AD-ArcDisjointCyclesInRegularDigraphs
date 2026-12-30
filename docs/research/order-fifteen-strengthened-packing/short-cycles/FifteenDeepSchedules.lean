import Mathlib.Tactic

namespace DirectedPacking.FifteenDeepSchedules

private def chosen (arcs threshold size : ℕ) : ℕ :=
  (arcs + size - threshold) / size

private def valid (d b : ℕ) : Prop :=
  let arcs := 15 * d - 2 * b
  let triangles := chosen arcs 66 3
  let afterTriangles := arcs - 3 * triangles
  let fours := chosen afterTriangles 51 4
  let afterFours := afterTriangles - 4 * fours
  let fives := chosen afterFours 42 5
  (∀ j : Fin triangles, 66 ≤ arcs - 3 * j.val) ∧
  (∀ j : Fin fours, 51 ≤ afterTriangles - 4 * j.val) ∧
  (∀ j : Fin fives, 40 ≤ afterFours - 5 * j.val) ∧
  37 ≤ afterFours - 5 * fives ∧
  (d + 1).choose 2 ≤ b + triangles + fours + fives + 5

private instance (d b : ℕ) : Decidable (valid d b) := by
  unfold valid
  infer_instance

theorem degree_five : ∀ b : Fin 15, 1 ≤ b.val → valid 5 b.val := by decide

theorem degree_six : ∀ b : Fin 21, 3 ≤ b.val → valid 6 b.val := by decide

theorem degree_seven : ∀ b : Fin 28, 9 ≤ b.val → valid 7 b.val := by decide

end DirectedPacking.FifteenDeepSchedules

#print axioms DirectedPacking.FifteenDeepSchedules.degree_five
#print axioms DirectedPacking.FifteenDeepSchedules.degree_six
#print axioms DirectedPacking.FifteenDeepSchedules.degree_seven
