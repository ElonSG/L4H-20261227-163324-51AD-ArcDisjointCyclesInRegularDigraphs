import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

namespace DirectedPacking

open Finset
open scoped BigOperators

private theorem two_terms_le_sum {V : Type} [Fintype V] (p : V → ℕ)
    {i j : V} (hne : i ≠ j) : p i + p j ≤ ∑ v, p v := by
  classical
  have hsub : ({i, j} : Finset V) ⊆ univ := subset_univ _
  have hle := sum_le_sum_of_subset_of_nonneg (f := p) hsub (fun _ _ _ => Nat.zero_le _)
  simpa [hne] using hle

/-- If disjoint cross-shore arcs would spend more than the available
    deficit, a nonempty set of arcs meets one common vertex. -/
theorem cross_arcs_share_endpoint {S T : Type} [Fintype S] [Fintype T]
    (p : S → ℕ) (q : T → ℕ) (arcs : Finset (S × T)) (k : ℕ)
    (hcost : ∀ a ∈ arcs, k ≤ p a.1 + q a.2)
    (htotal : (∑ s, p s) + (∑ t, q t) < 2 * k) (hne : arcs.Nonempty) :
    (∃ s, ∀ a ∈ arcs, a.1 = s) ∨ (∃ t, ∀ a ∈ arcs, a.2 = t) := by
  classical
  have meet (a b : S × T) (ha : a ∈ arcs) (hb : b ∈ arcs) :
      a.1 = b.1 ∨ a.2 = b.2 := by
    by_contra! h
    have hp := two_terms_le_sum p h.1
    have hq := two_terms_le_sum q h.2
    have hca := hcost a ha
    have hcb := hcost b hb
    omega
  by_cases hrow : ∀ a ∈ arcs, ∀ b ∈ arcs, a.1 = b.1
  · obtain ⟨a, ha⟩ := hne
    exact Or.inl ⟨a.1, fun b hb => hrow b hb a ha⟩
  · push Not at hrow
    obtain ⟨a, ha, b, hb, hdiff⟩ := hrow
    have hab := (meet a b ha hb).resolve_left hdiff
    have hcolumn (c : S × T) (hc : c ∈ arcs) : c.2 = a.2 := by
      rcases meet c a hc ha with h | h
      · have hcb : c.1 ≠ b.1 := h ▸ hdiff
        exact (meet c b hc hb).resolve_left hcb |>.trans hab.symm
      · exact h
    exact Or.inr ⟨a.2, hcolumn⟩

/-- The degree-five case of the fourteen-vertex arc bound. The two
    inequalities are the indegree/outdegree count and balance on the incoming
    shore, respectively. The directed triangle exclusion gives hcost.
    The arc to or from the distinguished vertex spends one unit of degree
    at every shore vertex, leaving at most four cross-shore arcs. -/
theorem triangle_free_density_at_five
    (p q : Fin 5 → ℕ) (arcs : Finset (Fin 5 × Fin 5)) (m : ℕ)
    (hcost : ∀ a ∈ arcs, 3 ≤ p a.1 + q a.2)
    (hcount : m + (∑ s, p s) + (∑ t, q t) ≤ 66)
    (hbalance : 10 ≤ arcs.card + (∑ s, p s) + (∑ t, q t))
    (hout : ∀ s, (arcs.filter (fun a => a.1 = s)).card ≤ 4)
    (hin : ∀ t, (arcs.filter (fun a => a.2 = t)).card ≤ 4) : m ≤ 60 := by
  by_contra! hm
  have hbudget : (∑ s, p s) + (∑ t, q t) < 2 * 3 := by omega
  have hlarge : 5 ≤ arcs.card := by omega
  have hne := card_pos.mp (show 0 < arcs.card by omega)
  rcases cross_arcs_share_endpoint p q arcs 3 hcost hbudget hne with ⟨s, hs⟩ | ⟨t, ht⟩
  · have hcard := hout s
    rw [filter_eq_self.mpr hs] at hcard
    omega
  · have hcard := hin t
    rw [filter_eq_self.mpr ht] at hcard
    omega

end DirectedPacking

#print axioms DirectedPacking.cross_arcs_share_endpoint
#print axioms DirectedPacking.triangle_free_density_at_five
