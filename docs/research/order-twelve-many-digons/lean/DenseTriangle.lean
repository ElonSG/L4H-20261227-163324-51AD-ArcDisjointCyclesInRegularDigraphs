import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

open Finset

namespace DirectedPacking.Twelve

abbrev Vertex := Fin 12
abbrev Arc := Vertex → Vertex → Prop

def outgoing (A : Arc) [DecidableRel A] (v : Vertex) : Finset Vertex :=
  univ.filter (A v)

def incoming (A : Arc) [DecidableRel A] (v : Vertex) : Finset Vertex :=
  univ.filter (fun u => A u v)

private theorem oriented_card (A : Arc) [DecidableRel A]
    (orientation : ∀ x y, A x y → ¬ A y x) (s : Finset Vertex) :
    ((s ×ˢ s).filter (fun p => A p.1 p.2)).card ≤ s.card.choose 2 := by
  classical
  rw [← card_product_filter_lt]
  let orderPair (p : Vertex × Vertex) :=
    if p.1 < p.2 then p else (p.2, p.1)
  apply card_le_card_of_injOn orderPair
  · intro p hp
    obtain ⟨a,b⟩ := p
    simp only [coe_filter, Set.mem_ofPred_eq] at hp ⊢
    have hab : a ≠ b := by
      rintro rfl
      exact orientation a a hp.2 hp.2
    rcases lt_or_gt_of_ne hab with h | h
    · simpa [orderPair, h] using hp.1
    · simpa [orderPair, not_lt_of_gt h, h, and_comm] using hp.1
  · intro p hp q hq hpq
    obtain ⟨a,b⟩ := p
    obtain ⟨c,d⟩ := q
    have hab := (mem_filter.mp hp).2
    have hcd := (mem_filter.mp hq).2
    simp only [orderPair] at hpq
    split at hpq <;> split at hpq <;> simp_all [Prod.mk.injEq]

theorem degree_le_five (A : Arc) [DecidableRel A]
    (orientation : ∀ x y, A x y → ¬ A y x)
    (balanced : ∀ v, (incoming A v).card = (outgoing A v).card) (v : Vertex) :
    (outgoing A v).card ≤ 5 := by
  classical
  have disj : Disjoint (incoming A v) (outgoing A v) := by
    simp only [disjoint_left, incoming, outgoing, mem_filter, mem_univ, true_and]
    exact fun u huv => orientation u v huv
  have sub : incoming A v ∪ outgoing A v ⊆ univ.erase v := by
    intro u hu
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    rintro rfl
    have h : A u u := by simpa [incoming, outgoing] using hu
    exact orientation u u h h
  have h := card_le_card sub
  rw [card_union_of_disjoint disj, balanced v] at h
  have cardErase : (univ.erase v : Finset Vertex).card = 11 := by simp
  omega

def arcsBetween (A : Arc) [DecidableRel A] (s t : Finset Vertex) :
    Finset (Vertex × Vertex) :=
  (s ×ˢ t).filter (fun p => A p.1 p.2)

private theorem arcs_into_eq_sum (A : Arc) [DecidableRel A] (s : Finset Vertex) :
    (arcsBetween A univ s).card = ∑ v ∈ s, (incoming A v).card := by
  calc
    _ = ∑ p ∈ univ ×ˢ s, if A p.1 p.2 then 1 else 0 := (sum_boole _ _).symm
    _ = ∑ v ∈ s, ∑ u, if A u v then 1 else 0 := sum_product_right _ _ _
    _ = _ := by simp [incoming]

private theorem sum_incoming_shore (A : Arc) [DecidableRel A]
    (orientation : ∀ x y, A x y → ¬ A y x)
    (s r : Finset Vertex) (hs : s.card = 5) (hr : r.card = 1)
    (classify : ∀ x y, y ∈ s → A x y → x ∈ s ∨ x ∈ r) :
    ∑ v ∈ s, (incoming A v).card ≤ 15 := by
  classical
  rw [← arcs_into_eq_sum]
  have subset : arcsBetween A univ s ⊆ arcsBetween A s s ∪ (r ×ˢ s) := by
    intro p hp
    obtain ⟨⟨_, hy⟩, ha⟩ := mem_filter.mp hp |>.imp_left mem_product.mp
    rcases classify p.1 p.2 hy ha with hx | hx
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, ha⟩)
    · exact mem_union_right _ (mem_product.mpr ⟨hx, hy⟩)
  have internal : (arcsBetween A s s).card ≤ 10 := by
    have hi := oriented_card A orientation s
    rw [hs] at hi
    exact hi
  have combined := (card_le_card subset).trans (card_union_le _ _)
  rw [card_product, hs, hr] at combined
  omega

theorem triangle_through_degree_five (A : Arc) [DecidableRel A]
    (orientation : ∀ x y, A x y → ¬ A y x)
    (balanced : ∀ v, (incoming A v).card = (outgoing A v).card)
    (v : Vertex) (full : (outgoing A v).card = 5)
    (many : 41 ≤ ∑ u, (outgoing A u).card) :
    ∃ u w, A v u ∧ A u w ∧ A w v := by
  classical
  by_contra! absent
  have cap := degree_le_five A orientation balanced
  let s := incoming A v
  let t := outgoing A v
  let z := insert v (s ∪ t)
  let r := (univ : Finset Vertex) \ z
  have hs : s.card = 5 := (balanced v).trans full
  have ht : t.card = 5 := full
  have hno : ¬ A v v := fun hv => orientation v v hv hv
  have hvs : v ∉ s := by simpa [s, incoming] using hno
  have hvt : v ∉ t := by simpa [t, outgoing] using hno
  have hst : Disjoint s t := by
    simp only [s, t, disjoint_left, incoming, outgoing, mem_filter, mem_univ, true_and]
    exact fun u huv => orientation u v huv
  have hz : z.card = 11 := by
    rw [show z = insert v (s ∪ t) by rfl, card_insert_of_notMem]
    · rw [card_union_of_disjoint hst, hs, ht]
    · simp [hvs, hvt]
  have hr : r.card = 1 := by
    simp [r, card_sdiff_of_subset (subset_univ z), hz]
  have classifyIn : ∀ x y, y ∈ s → A x y → x ∈ s ∨ x ∈ r := by
    intro x y hy hxy
    by_cases hx : x ∈ s
    · exact Or.inl hx
    refine Or.inr (mem_sdiff.mpr ⟨mem_univ _, ?_⟩)
    intro hzx
    rcases mem_insert.mp hzx with heq | hxt
    · subst x
      exact orientation y v (mem_filter.mp hy).2 hxy
    have hxout := (mem_filter.mp ((mem_union.mp hxt).resolve_left hx)).2
    exact absent x y hxout hxy (mem_filter.mp hy).2
  have classifyOut : ∀ x y, y ∈ t → A y x → x ∈ t ∨ x ∈ r := by
    intro x y hy hyx
    by_cases hx : x ∈ t
    · exact Or.inl hx
    refine Or.inr (mem_sdiff.mpr ⟨mem_univ _, ?_⟩)
    intro hzx
    rcases mem_insert.mp hzx with heq | hxs
    · subst x
      exact orientation v y (mem_filter.mp hy).2 hyx
    have hxin := (mem_filter.mp ((mem_union.mp hxs).resolve_right hx)).2
    exact absent y x (mem_filter.mp hy).2 hyx hxin
  have sin := sum_incoming_shore A orientation s r hs hr classifyIn
  have tout := sum_incoming_shore (fun x y => A y x)
    (fun x y => orientation y x) t r ht hr classifyOut
  change ∑ u ∈ t, (outgoing A u).card ≤ 15 at tout
  have sout : ∑ u ∈ s, (outgoing A u).card ≤ 15 := by
    simpa only [balanced] using sin
  have rbound : ∑ u ∈ r, (outgoing A u).card ≤ 5 := by
    calc
      _ ≤ ∑ _ ∈ r, 5 := sum_le_sum fun u _ => cap u
      _ = 5 := by simp [hr]
  have hsplit : (∑ u, (outgoing A u).card) =
      (∑ u ∈ s, (outgoing A u).card) + (∑ u ∈ t, (outgoing A u).card) +
        (outgoing A v).card + (∑ u ∈ r, (outgoing A u).card) := by
    rw [← sum_sdiff (subset_univ z)]
    rw [show z = insert v (s ∪ t) by rfl, sum_insert, sum_union hst]
    · simp [r, z, Nat.add_comm]
    · simp [hvs, hvt]
  omega

theorem triangle_of_forty_nine_arcs (A : Arc) [DecidableRel A]
    (orientation : ∀ x y, A x y → ¬ A y x)
    (balanced : ∀ v, (incoming A v).card = (outgoing A v).card)
    (many : 49 ≤ ∑ v, (outgoing A v).card) :
    ∃ v u w, A v u ∧ A u w ∧ A w v := by
  have cap := degree_le_five A orientation balanced
  obtain ⟨v, full⟩ : ∃ v, (outgoing A v).card = 5 := by
    by_contra! h
    have hle : ∑ v, (outgoing A v).card ≤ ∑ _ : Vertex, 4 := by
      apply sum_le_sum
      intro u _
      have := h u
      have := cap u
      omega
    have hsum : (∑ _ : Vertex, 4) = 48 := by simp
    omega
  obtain ⟨u, w, triangle⟩ :=
    triangle_through_degree_five A orientation balanced v full (by omega)
  exact ⟨v, u, w, triangle⟩

end DirectedPacking.Twelve

#print axioms DirectedPacking.Twelve.degree_le_five
#print axioms DirectedPacking.Twelve.triangle_through_degree_five
#print axioms DirectedPacking.Twelve.triangle_of_forty_nine_arcs
