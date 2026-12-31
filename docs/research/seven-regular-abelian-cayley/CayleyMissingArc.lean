import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

open scoped Pointwise

namespace CayleyMissingArc

theorem prime_offset_matching {p : ℕ} (hp : p.Prime) (S : Finset (ZMod p))
    (hzero : 0 ∉ S) (hsize : S.card + 1 < p) :
    ∃ e : S ≃ S, ∀ a : S, (a : ZMod p) + (e a : ZMod p) ∉ insert 0 S := by
  classical
  let available (a : S) : Finset S :=
    Finset.univ.filter (fun b => (a : ZMod p) + (b : ZMod p) ∉ insert 0 S)
  suffices hall : ∀ A : Finset S, A.card ≤ (A.biUnion available).card by
    obtain ⟨f, hf, hmatch⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' available).mp hall
    have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp hf
    refine ⟨Equiv.ofBijective f hbij, fun a => ?_⟩
    exact (Finset.mem_filter.mp (hmatch a)).2
  · intro A
    by_contra! hA
    let B : Finset S := Finset.univ \ A.biUnion available
    let values (T : Finset S) : Finset (ZMod p) := T.image Subtype.val
    have hB : B.card + (A.biUnion available).card = S.card := by
      dsimp only [B]
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)]
      simp
    have hvalues (T : Finset S) : (values T).card = T.card := by
      exact Finset.card_image_of_injective T Subtype.val_injective
    have hsub (T : Finset S) : values T ⊆ S := by
      intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      exact a.property
    have hSum : insert 0 (values A) + insert 0 (values B) ⊆ insert 0 S := by
      intro x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
      rcases Finset.mem_insert.mp ha with rfl | ha <;>
        rcases Finset.mem_insert.mp hb with rfl | hb
      · simp
      · simpa only [zero_add] using Finset.mem_insert_of_mem (hsub B hb)
      · simpa only [add_zero] using Finset.mem_insert_of_mem (hsub A ha)
      · have ha' : a ∈ A.image Subtype.val := ha
        have hb' : b ∈ B.image Subtype.val := hb
        obtain ⟨a', hfirst, rfl⟩ := Finset.mem_image.mp ha'
        obtain ⟨b', hsecond, rfl⟩ := Finset.mem_image.mp hb'
        by_contra h
        have hab : b' ∈ available a' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        exact (Finset.mem_sdiff.mp hsecond).2 (Finset.mem_biUnion.mpr ⟨a', hfirst, hab⟩)
    have hsize' := Finset.card_le_card hSum
    have h0 (T : Finset S) : 0 ∉ values T := fun h => hzero (hsub T h)
    have hcd := ZMod.cauchy_davenport hp (Finset.insert_nonempty (0 : ZMod p) (values A))
      (Finset.insert_nonempty (0 : ZMod p) (values B))
    rw [Finset.card_insert_of_notMem (h0 A), Finset.card_insert_of_notMem (h0 B),
      hvalues, hvalues] at hcd
    rw [Finset.card_insert_of_notMem hzero] at hsize'
    omega

theorem prime_cayley_missing_arc {p : ℕ} (hp : p.Prime) (S : Finset (ZMod p))
    (hzero : 0 ∉ S) (hsize : S.card + 1 < p) (v : ZMod p) :
    ∃ e : S ≃ S, ∀ a : S,
      v - (a : ZMod p) ≠ v + (e a : ZMod p) ∧
      (v + (e a : ZMod p)) - (v - (a : ZMod p)) ∉ S := by
  obtain ⟨e, he⟩ := prime_offset_matching hp S hzero hsize
  refine ⟨e, fun a => ?_⟩
  have ha := he a
  rw [Finset.mem_insert, not_or] at ha
  have hdiff :
      (v + (e a : ZMod p)) - (v - (a : ZMod p)) = (a : ZMod p) + (e a : ZMod p) := by
    abel
  refine ⟨?_, hdiff ▸ ha.2⟩
  intro h
  exact ha.1 (hdiff ▸ sub_eq_zero.mpr h.symm)

def blockLabel {H : Type*} [Add H] (i : Fin 3) (a b : H) : H :=
  ![a, b, a + b] i

theorem blockLabel_edge_bijective {H : Type*} [AddGroup H] [Finite H]
    {i j : Fin 3} (hne : i ≠ j) :
    Function.Bijective (fun x : H × H =>
      (blockLabel i x.1 x.2, blockLabel j x.1 x.2)) := by
  apply Finite.injective_iff_bijective.mp
  intro x y hxy
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  rw [Prod.mk.injEq] at hxy ⊢
  fin_cases i <;> fin_cases j <;> simp_all [blockLabel]
  · exact add_left_cancel (show c + b = c + d from by simpa only [hxy.1] using hxy.2)
  · exact add_right_cancel (show a + d = c + d from by simpa only [hxy.1] using hxy.2)
  · exact add_left_cancel (show c + b = c + d from by simpa only [hxy.2] using hxy.1)
  · exact add_right_cancel (show a + d = c + d from by simpa only [hxy.2] using hxy.1)

theorem stabilizer_order_seven (h c a b : ℕ)
    (hh : 2 ≤ h) (hc : c ≤ 8)
    (ha : h ∣ a) (hb : h ∣ b)
    (hlarge : 10 ≤ a + b) (hkneser : a + b ≤ c + h) :
    (h = 2 ∧ c = 8) ∨ (h = 4 ∧ c = 8) ∨ 5 ≤ h := by
  by_cases hge : 5 ≤ h
  · exact Or.inr (Or.inr hge)
  · interval_cases h <;> omega

theorem block_packing_seven (h q n : ℕ)
    (hclasses : (h = 2 ∧ q = 3) ∨ (h = 4 ∧ q = 1)) (hn : q + 1 ≤ n) :
    28 ≤ n * h.choose 2 + h^2 * (q + 1).choose 2 := by
  rcases hclasses with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · change 28 ≤ n * 1 + 24
    omega
  · change 28 ≤ n * 6 + 16
    omega

end CayleyMissingArc

#print axioms CayleyMissingArc.prime_offset_matching
#print axioms CayleyMissingArc.prime_cayley_missing_arc
#print axioms CayleyMissingArc.blockLabel_edge_bijective
#print axioms CayleyMissingArc.stabilizer_order_seven
#print axioms CayleyMissingArc.block_packing_seven
