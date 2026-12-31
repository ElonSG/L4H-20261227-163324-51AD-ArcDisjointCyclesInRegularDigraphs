import Mathlib.Tactic

namespace DirectedPacking.NineteenComplete

theorem multiplicities {n arcs n₀ n₁ n₂ n₃ : ℕ}
    (hVertices : n = n₀ + n₁ + n₂ + n₃)
    (hArcs : arcs = n₁ + 2 * n₂ + 3 * n₃)
    (hSink : n₃ ≤ n₁)
    (hManyArcs : 2 * n ≤ arcs) : n₀ = 0 ∧ n₁ = n₃ := by
  omega

theorem parity {n n₁ n₂ n₃ : ℕ}
    (hOdd : n % 2 = 1) (hVertices : n = n₁ + n₂ + n₃)
    (hSinkEquality : n₁ = n₃) : 1 ≤ n₂ := by
  omega

theorem lower_degree_gap {n : ℕ} (hOrder : 4 ≤ n) :
    3 * (n - 1) < 2 * (2 * n - 3) ∧
      2 * (n - 1) < 2 * n - 1 := by
  omega

theorem nineteen_girth {length : ℕ} (hShort : length ≤ 9) :
    3 * 19 < 2 * (38 - length) := by
  omega

def shortLength (arcs : ℕ) : ℕ :=
  if 86 ≤ arcs then 4
  else if 69 ≤ arcs then 5
  else if 58 ≤ arcs then 6
  else 7

def lower (arcs : ℕ) : ℕ → ℕ
  | 0 => arcs
  | k + 1 => lower arcs k - shortLength (lower arcs k)

theorem thirteen_deletions :
    lower 108 13 = 45 ∧ ∀ step < 13, lower 108 step ≥ 46 := by
  decide

end DirectedPacking.NineteenComplete

#print axioms DirectedPacking.NineteenComplete.multiplicities
#print axioms DirectedPacking.NineteenComplete.parity
#print axioms DirectedPacking.NineteenComplete.lower_degree_gap
#print axioms DirectedPacking.NineteenComplete.nineteen_girth

#print axioms DirectedPacking.NineteenComplete.thirteen_deletions
