import SevenCounts
import ExtendPairing

namespace DirectedPacking
namespace DegreeSeven

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
variable (A : V → V → Prop) [DecidableRel A]

omit [DecidableEq V] in
/-- A partial pairing can be completed when the remaining sources
and targets have matching sizes and a compatible bijection. -/
theorem complete_residual_pairing (x : V) (r : ℕ)
    (p : Fin r ↪ inNeighbors A x) (q : Fin r ↪ outNeighbors A x)
    (hp : ∀ i, ¬ A (p i).val (q i).val)
    (S T : Finset V)
    (hS : ∀ a : inNeighbors A x, a ∉ Set.range p ↔ a.val ∈ S)
    (hT : ∀ b : outNeighbors A x, b ∉ Set.range q ↔ b.val ∈ T)
    (hSsub : S ⊆ inNeighbors A x) (hTsub : T ⊆ outNeighbors A x)
    (e : S ≃ T) (he : ∀ a, ¬ A a.val (e a).val) : CanSplit A x := by
  let E (C D : Finset V) (p : Fin r ↪ C) (hp : ∀ a : C, a ∉ Set.range p ↔ a.val ∈ D)
      (hD : D ⊆ C) : {a : C // a ∉ Set.range p} ≃ D := {
    toFun := fun a => ⟨a.val.val,(hp a.val).mp a.property⟩
    invFun := fun a => ⟨⟨a.val,hD a.property⟩,(hp _).mpr a.property⟩
    left_inv := fun a => Subtype.ext (Subtype.ext rfl)
    right_inv := fun a => Subtype.ext rfl }
  let eS := E (inNeighbors A x) S p hS hSsub
  let eT := E (outNeighbors A x) T q hT hTsub
  exact extend_missing_pairing A x r p q hp (eS.trans (e.trans eT.symm)) (fun a => he (eS a))

omit [Fintype V] in
/-- Removing the range of an indexed list of distinct vertices lowers
the cardinality by the length of the list. -/
theorem card_after_removing_indexed (B : Finset V) (r : ℕ) (e : Fin r ↪ B) :
    (B \ ((univ : Finset (Fin r)).image (fun i => (e i).val))).card = B.card - r := by
  have hi : Function.Injective (fun i => (e i).val) := Subtype.val_injective.comp e.injective
  rw [card_sdiff_of_subset, card_image_of_injective _ hi, card_univ, Fintype.card_fin]
  intro b hb
  obtain ⟨i,_,rfl⟩ := mem_image.mp hb
  exact (e i).property

omit [Fintype V] in
/-- The complement of the range of the indexed pairing is the
finset difference on its physical vertices. -/
theorem not_mem_range_iff_remaining (B : Finset V) (r : ℕ) (e : Fin r ↪ B)
    (b : B) :
    b ∉ Set.range e ↔ b.val ∈ B \ ((univ : Finset (Fin r)).image (fun i => (e i).val)) := by
  rw [mem_sdiff]
  constructor
  · intro h
    refine ⟨b.property,?_⟩
    rintro hb
    obtain ⟨i,_,hi⟩ := mem_image.mp hb
    exact h ⟨i,Subtype.ext hi⟩
  · intro h
    rintro ⟨i,rfl⟩
    exact h.2 (mem_image_of_mem _ (mem_univ i))

omit [Fintype V] in
theorem subset_complement_filtered {P Q B : Finset V}
    (hPQ : P ⊆ B) (hQ : Q ⊆ B) (hDis : Disjoint P Q) :
    P.card + Q.card ≤ B.card := by
  rw [← card_union_of_disjoint hDis]
  exact card_le_card (union_subset hPQ hQ)

end DegreeSeven
end DirectedPacking

#print axioms DirectedPacking.DegreeSeven.complete_residual_pairing
