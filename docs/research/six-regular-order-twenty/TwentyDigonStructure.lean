import Mathlib.Tactic

namespace DirectedPacking.TwentyDigonStructure

theorem disjoint_side {a c w u p : ℕ}
    (hA : 3 * a ≤ 2 * (w + u))
    (hU : u ≤ c)
    (hP : p = w + 2 * c + u)
    (hCap : p ≤ 12)
    (hW : w ≤ 6)
    (hLarge : 7 ≤ a + c) :
    p = 12 ∧ a + c = 7 := by
  omega

theorem intersecting_side {a c w u selected e p : ℕ}
    (hA : 3 * a ≤ 2 * (w + u))
    (hSelected : u = selected + e)
    (hU : u ≤ c) (hE : e ≤ 4)
    (hP : p = w + 2 * c + selected)
    (hCap : p ≤ 10)
    (hLarge : 8 ≤ a + c) :
    a = 4 ∧ c = 4 ∧ w = 2 ∧ u = 4 ∧ e = 4 ∧ p = 10 := by
  omega

theorem at_most_five_endpoints {n r a₁ a₂ c₁ c₂ : ℕ}
    (hOrder : 20 ≤ n) (hEndpoint : r ≤ 5)
    (hCount : n = r + a₁ + a₂ + c₁ + c₂)
    (hGeneral : 3 * n ≤ 13 * r) :
    r = 5 ∧ (8 ≤ a₁ + c₁ ∨ 8 ≤ a₂ + c₂) := by
  omega

theorem disjoint_order {n a₁ a₂ c₁ c₂ : ℕ}
    (hOrder : 20 ≤ n)
    (hCount : n = 6 + a₁ + a₂ + c₁ + c₂)
    (h₁ : 7 ≤ a₁ + c₁ → a₁ + c₁ = 7)
    (h₂ : 7 ≤ a₂ + c₂ → a₂ + c₂ = 7) :
    n = 20 ∧ a₁ + c₁ = 7 ∧ a₂ + c₂ = 7 := by
  have hb₁ : a₁ + c₁ ≤ 7 := by
    by_contra hn
    have := h₁ (by omega)
    omega
  have hb₂ : a₂ + c₂ ≤ 7 := by
    by_contra hn
    have := h₂ (by omega)
    omega
  omega

def shortLength (arcs : ℕ) : ℕ :=
  if 99 ≤ arcs then 4
  else if 79 ≤ arcs then 5
  else if 63 ≤ arcs then 6
  else if 56 ≤ arcs then 7
  else 8

def lower (arcs : ℕ) : ℕ → ℕ
  | 0 => arcs
  | k + 1 => lower arcs k - shortLength (lower arcs k)

theorem eight_deletions :
    lower 90 8 = 42 ∧ ∀ step < 8, lower 90 step ≥ 50 := by
  decide

end DirectedPacking.TwentyDigonStructure

#print axioms DirectedPacking.TwentyDigonStructure.disjoint_side
#print axioms DirectedPacking.TwentyDigonStructure.intersecting_side
#print axioms DirectedPacking.TwentyDigonStructure.at_most_five_endpoints
#print axioms DirectedPacking.TwentyDigonStructure.disjoint_order
#print axioms DirectedPacking.TwentyDigonStructure.eight_deletions
