import Mathlib.Tactic

namespace DirectedPacking.FiveMixedPaths

theorem mixed_count (d g e h z k : ℕ)
    (hh : h ≤ g)
    (hPure : d + z ≤ k + h)
    (hRecovered : d ≤ k + z + 2 * e) :
    2 * d ≤ 2 * k + g + 2 * e := by
  omega

theorem enough_cycles (r d a₁ a₂ c t₁ t₂ g₁ g₂ e₁ e₂ k₁ k₂ k₃ k₄ k₅ : ℕ)
    (hSupport : (r = 9 ∧ d = 4) ∨ (r = 10 ∧ d = 5))
    (hPartition : 21 = r + a₁ + a₂ + c)
    (hg₁ : g₁ + 2 * a₁ = r + t₁) (hg₂ : g₂ + 2 * a₂ = r + t₂)
    (he₁ : e₁ + c + a₁ + t₁ = r) (he₂ : e₂ + c + a₂ + t₂ = r)
    (hA : d ≤ k₁ + g₁) (hB : d ≤ k₂ + g₂)
    (hC₁ : d ≤ k₃ + 3 * t₁ + 2 * e₁) (hC₂ : d ≤ k₃ + 3 * t₂ + 2 * e₂)
    (hAC : 2 * d ≤ 2 * k₄ + g₁ + 2 * e₁) (hBC : 2 * d ≤ 2 * k₅ + g₂ + 2 * e₂) :
    2 ≤ k₁ + k₂ + k₃ ∨ 2 ≤ k₄ + k₂ ∨ 2 ≤ k₅ + k₁ := by omega

theorem schedule :
    5 * 21 - 2 * 5 - 4 * 2 = (87 : ℕ) ∧
    236 * 87 + 1319 * 10 > 1555 * 21 ∧
    236 * 78 + 1319 * 11 > 1555 * 21 ∧
    68 ≥ 21 + 38 ∧ 57 ≥ 21 + 33 ∧
    87 - 9 - 10 - 11 - 12 = (45 : ℕ) ∧
    45 ≥ 2 * 21 + 1 ∧ 5 + 2 + 4 + 4 = (15 : ℕ) := by decide

end DirectedPacking.FiveMixedPaths

#print axioms DirectedPacking.FiveMixedPaths.mixed_count
#print axioms DirectedPacking.FiveMixedPaths.enough_cycles
#print axioms DirectedPacking.FiveMixedPaths.schedule
