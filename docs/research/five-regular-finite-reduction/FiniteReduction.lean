import Mathlib.Tactic

namespace DirectedPacking.FiveFiniteReduction

theorem blocked_order_bound
    (n r e b unbalancedOut unbalancedIn balanced withOutTwin withInTwin : ℕ)
    (hPartition : n = r + unbalancedOut + unbalancedIn + balanced)
    (hUnbalancedOut : 2 * unbalancedOut ≤ unbalancedOut + r + withOutTwin)
    (hUnbalancedIn : 2 * unbalancedIn ≤ unbalancedIn + r + withInTwin)
    (hWithOutTwin : withOutTwin ≤ balanced) (hWithInTwin : withInTwin ≤ balanced)
    (hBudgetOut : balanced + withOutTwin + e ≤ 5 * r)
    (hBudgetIn : balanced + withInTwin + e ≤ 5 * r)
    (hSupport : r ≤ 2 * b) (hInternal : 2 * b ≤ e) :
    2 * n + 3 * e ≤ 21 * r ∧ n ≤ 18 * b := by
  omega

theorem order_sixteen_seven_digon_schedule (length₁ length₂ length₃ length₄ : ℕ)
    (h₁ : length₁ ≤ 7) (h₂ : length₂ ≤ 8)
    (h₃ : length₃ ≤ 8) (h₄ : length₄ ≤ 8) :
    42 ≤ 66 - length₁ - length₂ ∧
    42 ≤ 66 - length₁ - length₂ - length₃ ∧
    33 ≤ 66 - length₁ - length₂ - length₃ - length₄ := by
  omega

end DirectedPacking.FiveFiniteReduction

#print axioms DirectedPacking.FiveFiniteReduction.blocked_order_bound
#print axioms DirectedPacking.FiveFiniteReduction.order_sixteen_seven_digon_schedule
