import Mathlib.Tactic
import Mathlib.Combinatorics.Hall.Basic

namespace DirectedPacking.IntersectingDigons

theorem equal_counts (a₁ a₂ c₁ c₂ w₁ w₂ u₁ u₂ : ℕ)
    (hPartition : a₁ + a₂ + c₁ + c₂ = 12)
    (hWitness₁ : 2 * a₁ ≤ w₁ + a₁ + u₁)
    (hWitness₂ : 2 * a₂ ≤ w₂ + a₂ + u₂)
    (hCenters₁ : c₁ + u₁ + w₁ ≤ 6)
    (hCenters₂ : c₂ + u₂ + w₂ ≤ 6) :
    a₁ = w₁ + u₁ ∧ a₂ = w₂ + u₂ ∧ a₁ + c₁ = 6 ∧ a₂ + c₂ = 6 := by
  omega

theorem nonempty_common_targets {V : Type} [DecidableEq V]
    (T₁ T₂ T₃ : Finset V) (h₁ : T₁.card = 5)
    (hStep₁ : (T₁ \ T₂).card ≤ 1) (hStep₂ : (T₂ \ T₃).card ≤ 1) :
    (T₁ ∩ T₂ ∩ T₃).Nonempty := by
  have hI₁ := Finset.card_sdiff_add_card_inter T₁ T₂
  have hI₂ := Finset.card_sdiff_add_card_inter (T₁ ∩ T₂) T₃
  have hSub : (T₁ ∩ T₂) \ T₃ ⊆ T₂ \ T₃ := by
    intro v hv
    obtain ⟨hv₁, hv₃⟩ := Finset.mem_sdiff.mp hv
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hv₁).2, hv₃⟩
  have hCard := Finset.card_le_card hSub
  exact Finset.card_pos.mp (by omega)

theorem no_triple_and_two_per_endpoint (i j k : ℕ)
    (hTotal : i + j + k = 6) (hi : i ≤ 2) (hj : j ≤ 2) (hk : k ≤ 2) :
    i = 2 ∧ j = 2 ∧ k = 2 := by omega

/-- The diagonal is the only possible forbidden pair at a saturated target. -/
theorem missing_nonloop_matching {R C : Type} [Fintype R] [Fintype C]
    [DecidableEq R] [DecidableEq C] (F : R → C → Prop) [DecidableRel F]
    (hR : Fintype.card R = 6) (hC : Fintype.card C = 6)
    (hRows : ∀ r, (Finset.univ.filter (fun c => F r c)).card ≤ 1)
    (hCols : ∀ c, (Finset.univ.filter (fun r => F r c)).card ≤ 1) :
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
      rw [all, Finset.card_univ, hC, ← hR]
      exact Finset.card_le_univ S
    · interval_cases n : S.card
      · omega
      · obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp n
        have sum : (Finset.univ.filter (fun c => F r c)).card +
            (Finset.univ.filter (fun c => ¬ F r c)).card = Fintype.card C := by
          simpa using (Finset.card_filter_add_card_filter_not (s := Finset.univ) (F r))
        rw [hC] at sum
        have forbidden := hRows r
        simpa [A] using (show 1 ≤ (Finset.univ.filter fun c => ¬ F r c).card by omega)
  obtain ⟨f, hf, hA⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective A).mp hHall
  exact ⟨f, hf, fun r => (Finset.mem_filter.mp (hA r)).2⟩

end DirectedPacking.IntersectingDigons

#print axioms DirectedPacking.IntersectingDigons.equal_counts
#print axioms DirectedPacking.IntersectingDigons.nonempty_common_targets
#print axioms DirectedPacking.IntersectingDigons.no_triple_and_two_per_endpoint
#print axioms DirectedPacking.IntersectingDigons.missing_nonloop_matching
