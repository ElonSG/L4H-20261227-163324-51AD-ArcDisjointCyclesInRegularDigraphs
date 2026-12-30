import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Tactic

namespace DirectedPacking

open Finset

theorem missing_matching_of_one_forbidden_per_column
    {X Y : Type} [Fintype X] [Fintype Y] (R : X → Y → Prop) [DecidableRel R]
    (cardinality : Fintype.card X = Fintype.card Y)
    (rowNonempty : ∀ x, ∃ y, R x y)
    (forbiddenUnique : ∀ y x z, ¬ R x y → ¬ R z y → x = z) :
    ∃ f : X ≃ Y, ∀ x, R x (f x) := by
  classical
  have hall (S : Finset X) :
      S.card ≤ (univ.filter fun y => ∃ x ∈ S, R x y).card := by
    by_cases h0 : S.card = 0
    · rw [h0]
      exact Nat.zero_le _
    by_cases h1 : S.card = 1
    · obtain ⟨x, rfl⟩ := card_eq_one.mp h1
      obtain ⟨y, hy⟩ := rowNonempty x
      have positive : 0 <
          (univ.filter fun y => ∃ z ∈ ({x} : Finset X), R z y).card :=
        card_pos.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, x, mem_singleton_self _, hy⟩⟩
      simpa only [card_singleton] using Nat.succ_le_of_lt positive
    obtain ⟨x,hx,z,hz,hd⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have applies (y : Y) : ∃ x ∈ S, R x y := by
      by_cases hxy : R x y
      · exact ⟨x,hx,hxy⟩
      · exact ⟨z,hz, Classical.byContradiction (fun hn => hd (forbiddenUnique y x z hxy hn))⟩
    simp_rw [applies, filter_true, card_univ, ← cardinality]
    exact card_le_univ _
  obtain ⟨f, hf, hR⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp hall
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,cardinality⟩),hR⟩

end DirectedPacking

#print axioms DirectedPacking.missing_matching_of_one_forbidden_per_column
