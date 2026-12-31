import Mathlib.Tactic

namespace DirectedPacking.SixThroughFifty

theorem nonstar_component {vertices digons matching selections leafSelections cycles : ℕ}
    (hShape : 2 * vertices ≤ 2 * digons + matching)
    (hCapacity : selections + matching ≤ 2 * vertices + cycles)
    (hMarked : leafSelections ≤ selections) :
    2 * selections + leafSelections ≤ 6 * digons + 4 * cycles := by
  omega

theorem star_component {leaves middle selections leafSelections cycles : ℕ}
    (hLeaves : 2 ≤ leaves) (hMiddle : middle ≤ 2)
    (hCapacity : selections ≤ 2 * leaves)
    (hMarked : leafSelections ≤ selections)
    (hMiddleOne : middle = 1 → selections ≤ leaves + 1 + cycles)
    (hMiddleTwo : middle = 2 → selections ≤ leaves + cycles) :
    2 * (middle + selections) + leafSelections ≤ 6 * leaves + 4 * cycles := by
  by_cases hOne : middle = 1
  · have := hMiddleOne hOne
    omega
  · by_cases hTwo : middle = 2
    · have := hMiddleTwo hTwo
      omega
    · omega

theorem nonstar_equality {vertices digons matching selections leafSelections : ℕ}
    (hShape : vertices ≤ digons ∨ (vertices = digons + 1 ∧ 2 ≤ matching))
    (hNonempty : 1 ≤ matching)
    (hCapacity : selections + matching ≤ 2 * vertices)
    (hMarked : leafSelections ≤ selections)
    (hEqual : 2 * selections + leafSelections = 6 * digons) :
    vertices = digons + 1 ∧ selections + 2 = 2 * vertices := by
  rcases hShape with h | h <;> omega

theorem star_equality {leaves middle selections leafSelections : ℕ}
    (hLeaves : 2 ≤ leaves) (hMiddle : middle ≤ 2)
    (hCapacity : selections ≤ 2 * leaves)
    (hMarked : leafSelections ≤ selections)
    (hMiddleOne : middle = 1 → selections ≤ leaves + 1)
    (hMiddleTwo : middle = 2 → selections ≤ leaves)
    (hEqual : 2 * (middle + selections) + leafSelections = 6 * leaves) :
    middle = 0 ∧ selections = 2 * leaves := by
  by_cases hOne : middle = 1
  · have := hMiddleOne hOne
    omega
  · by_cases hTwo : middle = 2
    · have := hMiddleTwo hTwo
      omega
    · omega

theorem marked_capacity {vertices digons marked : ℕ}
    (hShape : vertices + 1 ≤ digons ∨
      (vertices ≤ digons ∧ marked ≤ vertices) ∨
      (4 ≤ vertices ∧ vertices = digons + 1 ∧ marked ≤ vertices) ∨
      (3 ≤ vertices ∧ vertices = digons + 1 ∧ marked + 1 ≤ vertices))
    (hMarked : marked ≤ vertices) : marked + 2 * vertices ≤ 4 * digons := by
  rcases hShape with h | h | h | h <;> omega

theorem side_weight {a c w u selected exceptions p : ℕ}
    (hA : 3 * a ≤ 2 * (w + u)) (hU : u = selected + exceptions)
    (hSelections : p = w + 2 * c + selected) :
    3 * (a + c) + c ≤ 2 * p + 2 * exceptions :=
  by omega

theorem nine_without_cycles {r a c w u selected exceptions p : ℕ}
    (hA : 3 * a ≤ 2 * (w + u)) (hU : u = selected + exceptions)
    (hCenters : u ≤ c) (hSelections : p = w + 2 * c + selected)
    (hWeight : 2 * p + exceptions ≤ 54)
    (hWitness : w ≤ 9)
    (hExceptions : exceptions + 4 * r ≤ 72)
    (hSaturated : exceptions + 4 * r = 72 → w + 36 ≤ 9 + 2 * r) :
    a + c ≤ 18 ∧ (16 ≤ r → a + c ≤ 17) ∧ (17 ≤ r → a + c ≤ 16) := by
  have hSide := side_weight hA hU hSelections
  constructor
  · omega
  · constructor
    · intro hr
      by_contra h
      have he : exceptions + 4 * r = 72 := by omega
      have := hSaturated he
      omega
    · intro hr
      by_contra h
      have he : exceptions + 4 * r = 72 := by omega
      have := hSaturated he
      omega

theorem enough_four_cycles {n b r a₁ a₂ c₁ c₂ k₁ k₂ k : ℕ}
    (hn : 51 ≤ n) (hb : b ≤ 9) (hr : r ≤ 2 * b)
    (hPartition : n = r + a₁ + a₂ + c₁ + c₂)
    (hOrder : 3 * n ≤ 3 * r + 16 * b)
    (hCombined : k₁ + k₂ ≤ k)
    (hDisjoint : r = 2 * b → 3 * (a₁ + c₁) ≤ 4 * r ∧ 3 * (a₂ + c₂) ≤ 4 * r)
    (h₁ : 3 * (a₁ + c₁) ≤ 6 * b + 4 * k₁)
    (h₂ : 3 * (a₂ + c₂) ≤ 6 * b + 4 * k₂)
    (h₁tight : k₁ = 0 → b = 9 → 16 ≤ r → a₁ + c₁ ≤ 17)
    (h₂tight : k₂ = 0 → b = 9 → 16 ≤ r → a₂ + c₂ ≤ 17)
    (hCross : b = 9 → r = 15 → k = 0 → a₁ + a₂ + c₁ + c₂ ≤ 35)
    (h₁tighter : k₁ = 0 → b = 9 → 17 ≤ r → a₁ + c₁ ≤ 16)
    (h₂tighter : k₂ = 0 → b = 9 → 17 ≤ r → a₂ + c₂ ≤ 16) :
    (b = 8 ∧ 2 ≤ k) ∨ (b = 9 ∧ 1 ≤ k) := by
  have hEight : 8 ≤ b := by
    by_contra h
    have hSeven : b = 7 := by omega
    have hFourteen : r = 14 := by omega
    obtain ⟨hd₁, hd₂⟩ := hDisjoint (by omega)
    omega
  by_cases h8 : b = 8
  · left
    omega
  · have h9 : b = 9 := by omega
    right
    by_contra h
    have hk₁ : k₁ = 0 := by omega
    have hk₂ : k₂ = 0 := by omega
    by_cases hSmall : r = 15
    · have := hCross h9 hSmall (by omega)
      omega
    have hlarge : 16 ≤ r := by omega
    have h1 := h₁tight hk₁ h9 hlarge
    have h2 := h₂tight hk₂ h9 hlarge
    have hveryLarge : 17 ≤ r := by omega
    have := h₁tighter hk₁ h9 hveryLarge
    have := h₂tighter hk₂ h9 hveryLarge
    omega

theorem order_bound {n b r a c w u selected exceptions p : ℕ}
    (hPartition : n = r + a + c)
    (hA : 3 * a ≤ 2 * (w + u)) (hU : u = selected + exceptions)
    (hCenters : u ≤ c) (hSelections : p = w + 2 * c + selected)
    (hCapacity : p ≤ 4 * r) (hExceptions : exceptions + 8 * r ≤ 16 * b) :
    3 * n ≤ 3 * r + 16 * b := by
  omega

def lower (n : ℤ) : ℕ → ℤ → ℤ
  | 0, m => m
  | k + 1, m => (291 * lower n k m - 291 * n + 252) / 253

theorem seven_deletions (n : ℤ) (hn : 51 ≤ n) (hm : n ≤ 72) :
    lower n 7 (6 * n - 24) ≥ 2 * n + 1 ∧
    lower n 7 (6 * n - 22) ≥ 2 * n + 1 := by
  interval_cases n <;> decide

end DirectedPacking.SixThroughFifty

#print axioms DirectedPacking.SixThroughFifty.nonstar_component
#print axioms DirectedPacking.SixThroughFifty.star_component
#print axioms DirectedPacking.SixThroughFifty.nonstar_equality
#print axioms DirectedPacking.SixThroughFifty.star_equality
#print axioms DirectedPacking.SixThroughFifty.marked_capacity
#print axioms DirectedPacking.SixThroughFifty.side_weight
#print axioms DirectedPacking.SixThroughFifty.nine_without_cycles
#print axioms DirectedPacking.SixThroughFifty.enough_four_cycles
#print axioms DirectedPacking.SixThroughFifty.order_bound
#print axioms DirectedPacking.SixThroughFifty.seven_deletions
