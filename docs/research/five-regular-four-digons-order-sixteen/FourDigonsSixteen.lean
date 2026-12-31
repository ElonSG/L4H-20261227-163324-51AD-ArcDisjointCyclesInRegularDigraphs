import Mathlib.Tactic
import TargetCycles

namespace DirectedPacking.FourAtSixteen

set_option maxHeartbeats 600000 in
theorem count_or_exception (r d a₁ a₂ c t₁ t₂ g₁ g₂ e₁ e₂ k₁ k₂ k₃ k₄ k₅ : ℕ)
    (hSupport : (r = 7 ∧ d = 3) ∨ (r = 8 ∧ d = 4))
    (hPartition : 16 = r + a₁ + a₂ + c)
    (hTriples₁ : 2 * t₁ ≤ a₁) (hTriples₂ : 2 * t₂ ≤ a₂)
    (hg₁ : g₁ + 2 * a₁ = r + t₁) (hg₂ : g₂ + 2 * a₂ = r + t₂)
    (he₁ : e₁ + c + a₁ + t₁ = r) (he₂ : e₂ + c + a₂ + t₂ = r)
    (hA : d ≤ k₁ + g₁) (hB : d ≤ k₂ + g₂)
    (hC₁ : d ≤ k₃ + 3 * t₁ + 2 * e₁) (hC₂ : d ≤ k₃ + 3 * t₂ + 2 * e₂)
    (hAC : d ≤ k₄ + 2 * e₁) (hBC : d ≤ k₅ + 2 * e₂) :
    2 ≤ k₁ + k₂ + k₃ ∨ 2 ≤ k₄ + k₂ ∨ 2 ≤ k₅ + k₁ ∨
      (r = 8 ∧ a₁ = 2 ∧ a₂ = 2 ∧ c = 4 ∧ t₁ = 0 ∧ t₂ = 0 ∧ e₁ = 2 ∧ e₂ = 2) := by
  rcases hSupport with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

private def mate (i : Fin 4) : Fin 4 := ![1, 0, 3, 2] i

theorem shore_pairs : ∀ S J : Finset (Fin 4),
    S.card = 2 → J.card = 2 → Disjoint J (S.image mate) → (S ∩ J).card ≤ 1 →
    (S = {0, 1} ∧ J = {2, 3}) ∨ (S = {2, 3} ∧ J = {0, 1}) := by decide

private def slot (i : Fin 2) (j : Fin 4) : Fin 8 :=
  ⟨i.val + 2 * j.val, by omega⟩

private theorem slot_injective : Function.Injective (fun u : Fin 2 × Fin 4 => slot u.1 u.2) := by
  intro ⟨i, j⟩ ⟨u, v⟩ h
  have hVal : i.val + 2 * j.val = u.val + 2 * v.val := congrArg Fin.val h
  apply Prod.ext
  · apply Fin.ext
    change i.val = u.val
    omega
  · apply Fin.ext
    change j.val = v.val
    omega

theorem crossing_cycles {V : Type} (A : V → V → Prop) (v : Fin 8 → V)
    (hDistinct : Function.Injective v)
    (hArcs : ∀ i j, A (v (slot i j)) (v (slot i (finRotate 4 j)))) :
    PacksDirectedCycles A 2 := by
  refine ⟨fun _ => 4, fun i j => v (slot i j), fun i => ⟨by change 0 < 4; decide, ?_, hArcs i⟩, ?_⟩
  · intro j k h
    exact (Prod.mk.inj (slot_injective (hDistinct h))).2
  · intro i j hij
    rw [Set.disjoint_left]
    rintro e ⟨u, hu⟩ ⟨w, hw⟩
    apply hij
    exact (Prod.mk.inj (slot_injective (hDistinct (Prod.mk.inj (hu.trans hw.symm)).1))).1

theorem schedule :
    5 * 16 - 2 * 4 - 4 * 2 = (64 : ℕ) ∧
    64 ≥ 55 ∧ 59 ≥ 55 ∧
    64 - 5 - 5 = (54 : ℕ) ∧
    54 - 6 = (48 : ℕ) ∧ 48 - 7 = (41 : ℕ) ∧ 41 - 8 = (33 : ℕ) ∧
    33 ≥ 2 * 16 + 1 ∧ 4 + 2 + 5 + 4 = (15 : ℕ) := by decide

end DirectedPacking.FourAtSixteen

#print axioms DirectedPacking.FourAtSixteen.count_or_exception
#print axioms DirectedPacking.FourAtSixteen.shore_pairs
#print axioms DirectedPacking.FourAtSixteen.crossing_cycles
#print axioms DirectedPacking.FourAtSixteen.schedule
