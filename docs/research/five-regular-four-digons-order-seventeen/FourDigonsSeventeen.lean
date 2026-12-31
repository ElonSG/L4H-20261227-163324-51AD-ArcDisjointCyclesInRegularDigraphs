import Mathlib.Tactic

namespace DirectedPacking.FourAtSeventeen

theorem mixed_count (d g e h z k : ℕ)
    (hh : h ≤ g)
    (hPure : d + z ≤ k + h)
    (hRecovered : d ≤ k + z + 2 * e) :
    2 * d ≤ 2 * k + g + 2 * e := by
  omega

theorem enough_cycles (r d a₁ a₂ c t₁ t₂ g₁ g₂ e₁ e₂ k₁ k₂ k₃ k₄ k₅ : ℕ)
    (hSupport : (r = 7 ∧ d = 3) ∨ (r = 8 ∧ d = 4))
    (hPartition : 17 = r + a₁ + a₂ + c)
    (hg₁ : g₁ + 2 * a₁ = r + t₁) (hg₂ : g₂ + 2 * a₂ = r + t₂)
    (he₁ : e₁ + c + a₁ + t₁ = r) (he₂ : e₂ + c + a₂ + t₂ = r)
    (hA : d ≤ k₁ + g₁) (hB : d ≤ k₂ + g₂)
    (hC₁ : d ≤ k₃ + 3 * t₁ + 2 * e₁) (hC₂ : d ≤ k₃ + 3 * t₂ + 2 * e₂)
    (hAC : 2 * d ≤ 2 * k₄ + g₁ + 2 * e₁) (hBC : 2 * d ≤ 2 * k₅ + g₂ + 2 * e₂) :
    2 ≤ k₁ + k₂ + k₃ ∨ 2 ≤ k₄ + k₂ ∨ 2 ≤ k₅ + k₁ := by omega


theorem schedule :
    5 * 17 - 2 * 4 - 4 * 2 = (69 : ℕ) ∧
    69 ≥ 60 ∧ 64 ≥ 60 ∧ 59 ≥ 17 + 33 ∧
    51 ≥ 17 + 33 ∧ 43 ≥ 17 + 27 - 1 ∧
    69 - 5 - 5 - 8 - 8 - 8 = (35 : ℕ) ∧
    35 ≥ 2 * 17 + 1 ∧ 4 + 2 + 5 + 4 = (15 : ℕ) := by decide

end DirectedPacking.FourAtSeventeen

#print axioms DirectedPacking.FourAtSeventeen.mixed_count
#print axioms DirectedPacking.FourAtSeventeen.enough_cycles
#print axioms DirectedPacking.FourAtSeventeen.schedule
