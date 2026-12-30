import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

namespace DirectedPacking

open Finset

/-- Degree-four case for fourteen vertices. The two four-vertex shores are
    the incoming and outgoing neighborhoods of a degree-four vertex. After
    reversing arcs on the outgoing side, the internal count lists the arcs
    within the shore and the provider set lists the exterior vertices sending to it.
    Acyclicity gives a shore source. Its outgoing arc to the center uses one
    of the incoming units provided by the exterior, and the other three
    vertices account for at most three additional internal arcs. -/
theorem short_cycle_density_at_four {R : Type} [Fintype R]
    (incoming outgoing : Finset R) (m internalIn internalOut : ℕ)
    (hR : Fintype.card R = 5) (hdisjoint : Disjoint incoming outgoing)
    (hsourceIn : internalIn + 1 ≤ incoming.card + 3)
    (hsourceOut : internalOut + 1 ≤ outgoing.card + 3)
    (hcountIn : m ≤ 40 + internalIn + 4 * incoming.card)
    (hcountOut : m ≤ 40 + internalOut + 4 * outgoing.card) : m ≤ 52 := by
  classical
  have hunion : (incoming ∪ outgoing).card ≤ (univ : Finset R).card :=
    card_le_card (subset_univ _)
  rw [card_union_of_disjoint hdisjoint, card_univ, hR] at hunion
  omega

end DirectedPacking

#print axioms DirectedPacking.short_cycle_density_at_four
