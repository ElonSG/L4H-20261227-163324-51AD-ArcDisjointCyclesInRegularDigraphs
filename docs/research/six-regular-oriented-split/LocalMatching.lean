import Mathlib.Tactic
import Mathlib.Combinatorics.Hall.Basic

namespace DirectedPacking.SixOriented

/-- Any four rows match if each column forbids at most two rows,
every row has a neighbor, and every pair has two available neighbors. -/
theorem four_matching {R C : Type} [Fintype R] [Fintype C]
    [DecidableEq R] [DecidableEq C] (F : R → C → Prop) [DecidableRel F]
    (hR : Fintype.card R = 4) (hC : Fintype.card C = 4)
    (hCols : ∀ c, (Finset.univ.filter (fun r => F r c)).card ≤ 2)
    (hRows : ∀ r, ∃ c, ¬ F r c)
    (hPair : ∀ r s, r ≠ s →
      2 ≤ (Finset.univ.filter (fun c => ¬ F r c ∨ ¬ F s c)).card) :
    ∃ f : R → C, Function.Injective f ∧ ∀ r, ¬ F r (f r) := by
  classical
  let A (r : R) := Finset.univ.filter (fun c => ¬ F r c)
  have hHall (S : Finset R) : S.card ≤ (S.biUnion A).card := by
    by_cases hBig : S.card ≥ 3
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
      rw [all, Finset.card_univ, hC]
      exact hR ▸ Finset.card_le_univ S
    · have s : S.card ≤ 2 := by omega
      interval_cases n : S.card
      · omega
      · obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp n
        obtain ⟨c,hc⟩ := hRows r
        exact Finset.card_pos.mpr ⟨c, by simp [A, hc]⟩
      · obtain ⟨r,t,h,eq⟩ := Finset.card_eq_two.mp n
        rw [eq]
        simpa [A, Finset.card_pair h, Finset.mem_filter, Finset.filter_or] using hPair r t h
  obtain ⟨f,hf,hA⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective A).mp hHall
  exact ⟨f,hf,fun r => (Finset.mem_filter.mp (hA r)).2⟩

end DirectedPacking.SixOriented

#print axioms DirectedPacking.SixOriented.four_matching
