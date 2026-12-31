import Mathlib.Tactic
import Mathlib.Combinatorics.Hall.Basic

namespace DirectedPacking.SixFiniteTight

theorem residual_matching {R C : Type} [Fintype R] [Fintype C]
    [DecidableEq R] [DecidableEq C] (F : R → C → Prop) [DecidableRel F]
    (hSize : Fintype.card R = Fintype.card C)
    (hCols : ∀ c, (Finset.univ.filter (fun r => F r c)).card ≤ 1)
    (hRows : ∀ r, ∃ c, ¬ F r c) :
    ∃ f : R → C, Function.Injective f ∧ ∀ r, ¬ F r (f r) := by
  let A (r : R) := Finset.univ.filter (fun c => ¬ F r c)
  have hHall (S : Finset R) : S.card ≤ (S.biUnion A).card := by
    by_cases hBig : S.card ≥ 2
    · have all : S.biUnion A = Finset.univ := by
        ext c
        simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
        by_contra! h
        have hs : S ⊆ Finset.univ.filter (fun r => F r c) := by
          intro r hr
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [A] using h r hr⟩
        have bound := Finset.card_le_card hs
        have col := hCols c
        omega
      rw [all, Finset.card_univ, ← hSize]
      exact Finset.card_le_univ S
    · interval_cases n : S.card
      · omega
      · obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp n
        obtain ⟨c, hc⟩ := hRows r
        exact Finset.card_pos.mpr ⟨c, by simp [A, hc]⟩
  obtain ⟨f, hf, hA⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective A).mp hHall
  exact ⟨f, hf, fun r => (Finset.mem_filter.mp (hA r)).2⟩

theorem one_ordinary_trial (x y : ℕ) (badX badY : Prop)
    (hx : 2 ≤ x → y = 0) (hy : 2 ≤ y → x = 0) (hBad : ¬ (badX ∧ badY)) :
    (x = 0 ∨ (x = 1 ∧ ¬ badX)) ∨ (y = 0 ∨ (y = 1 ∧ ¬ badY)) := by
  by_cases hX0 : x = 0
  · exact Or.inl (Or.inl hX0)
  by_cases hY0 : y = 0
  · exact Or.inr (Or.inl hY0)
  have hX1 : x = 1 := by omega
  have hY1 : y = 1 := by omega
  by_cases hXBad : badX
  · exact Or.inr (Or.inr ⟨hY1, fun hYBad => hBad ⟨hXBad, hYBad⟩⟩)
  · exact Or.inl (Or.inr ⟨hX1, hXBad⟩)

theorem center_count (r w c twin groups loose : ℕ)
    (hPartition : r = 3 * groups + w + loose)
    (hCount : c + twin ≤ 6 * groups + w + 2 * loose) :
    c + twin + w ≤ 2 * r := by
  omega

theorem order_count (n r b a₁ a₂ c₁ c₂ w₁ w₂ twin₁ twin₂ : ℕ)
    (hPartition : n = r + a₁ + a₂ + c₁ + c₂)
    (hSupport : r ≤ 2 * b)
    (hWitness₁ : 2 * a₁ ≤ w₁ + a₁ + twin₁)
    (hWitness₂ : 2 * a₂ ≤ w₂ + a₂ + twin₂)
    (hCenters₁ : c₁ + twin₁ + w₁ ≤ 2 * r)
    (hCenters₂ : c₂ + twin₂ + w₂ ≤ 2 * r) :
    n ≤ 5 * r ∧ n ≤ 10 * b ∧ (b ≤ 8 → n ≤ 80) := by
  omega

theorem four_cycles (n r b d a₁ a₂ c₁ c₂ w₁ w₂ twin₁ twin₂ s₁ s₂ k₁ k₂ : ℕ)
    (hPartition : n = r + a₁ + a₂ + c₁ + c₂) (hSupport : r ≤ 2 * b)
    (hDigonMatching : r ≤ b + d)
    (hWitness₁ : 2 * a₁ ≤ w₁ + a₁ + twin₁)
    (hWitness₂ : 2 * a₂ ≤ w₂ + a₂ + twin₂)
    (hSlack₁ : s₁ + w₁ + c₁ + twin₁ = 2 * r)
    (hSlack₂ : s₂ + w₂ + c₂ + twin₂ = 2 * r)
    (hPaths₁ : d ≤ s₁ + k₁) (hPaths₂ : d ≤ s₂ + k₂) :
    n ≤ 8 * b + k₁ + k₂ := by
  omega

def lower (n : ℤ) : ℕ → ℤ → ℤ
  | 0, m => m
  | k + 1, m => (291 * lower n k m - 291 * n + 252) / 253

theorem seven_deletions (n : ℤ) (h₁ : 73 ≤ n) (h₂ : n ≤ 84) :
    lower n 7 (6 * n - 24) ≥ 2 * n + 1 ∧
    lower n 7 (6 * n - 22) ≥ 2 * n + 1 := by
  interval_cases n <;> decide

end DirectedPacking.SixFiniteTight

#print axioms DirectedPacking.SixFiniteTight.residual_matching
#print axioms DirectedPacking.SixFiniteTight.one_ordinary_trial
#print axioms DirectedPacking.SixFiniteTight.center_count
#print axioms DirectedPacking.SixFiniteTight.order_count
#print axioms DirectedPacking.SixFiniteTight.four_cycles
#print axioms DirectedPacking.SixFiniteTight.seven_deletions
