import DenseTriangle

open Finset

namespace DirectedPacking.Twelve

private theorem four_vertex_cycle (A : Arc) [DecidableRel A]
    (orientation : ∀ x y, A x y → ¬ A y x)
    (noTriangle : ∀ x y z, A x y → A y z → ¬ A z x)
    (s : Finset Vertex) (hs : s.card = 4)
    (next : ∀ x ∈ s, ∃ y ∈ s, A x y) :
    ∀ x ∈ s, (s.filter (A x)).card = 1 := by
  classical
  intro a ha
  obtain ⟨b, hb, hab⟩ := next a ha
  obtain ⟨c, hc, hbc⟩ := next b hb
  obtain ⟨d, hd, hcd⟩ := next c hc
  obtain ⟨e, he, hde⟩ := next d hd
  have hneab : a ≠ b := by rintro rfl; exact orientation a a hab hab
  have hnebc : b ≠ c := by rintro rfl; exact orientation b b hbc hbc
  have hnecd : c ≠ d := by rintro rfl; exact orientation c c hcd hcd
  have hneac : a ≠ c := by rintro rfl; exact orientation a b hab hbc
  have hnebd : b ≠ d := by rintro rfl; exact orientation b c hbc hcd
  have hnead : a ≠ d := by rintro rfl; exact noTriangle a b c hab hbc hcd
  have hlist : s = {a, b, c, d} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff, ha, hb, hc, hd]
    · rw [hs]
      simp [hneab, hnebc, hnecd, hneac, hnebd, hnead]
  have hea : e = a := by
    have hchoices : e = a ∨ e = b ∨ e = c ∨ e = d := by
      simpa [hlist] using he
    rcases hchoices with he | he | he | he
    · exact he
    · subst e
      exact (noTriangle b c d hbc hcd hde).elim
    · subst e
      exact (orientation c d hcd hde).elim
    · subst e
      exact (orientation d d hde hde).elim
  have hda : A d a := hea ▸ hde
  have hf : s.filter (A a) = {b} := by
    ext u
    constructor
    · intro hu
      have hau := (mem_filter.mp hu).2
      have hchoices : u = a ∨ u = b ∨ u = c ∨ u = d := by
        simpa [hlist] using (mem_filter.mp hu).1
      rcases hchoices with he | he | he | he
      · subst u
        exact (orientation a a hau hau).elim
      · exact mem_singleton.mpr he
      · subst u
        exact (noTriangle a c d hau hcd hda).elim
      · subst u
        exact (orientation d a hda hau).elim
    · intro hu
      have e := mem_singleton.mp hu
      subst u
      exact mem_filter.mpr ⟨hb, hab⟩
  rw [hf, card_singleton]

private theorem out_shore (A : Arc) [DecidableRel A]
    (orientation : ∀ x y, A x y → ¬ A y x)
    (out_four : ∀ v, (outgoing A v).card = 4)
    (noTriangle : ∀ x y z, A x y → A y z → ¬ A z x)
    (v : Vertex) (r : Finset Vertex) (hr : r.card = 3)
    (r_mem : ∀ x, x ∈ r ↔ x ≠ v ∧ ¬ A v x ∧ ¬ A x v) :
    (∀ x ∈ outgoing A v, ((outgoing A v).filter (A x)).card = 1) ∧
      ∀ x ∈ outgoing A v, ∀ y ∈ r, A x y := by
  classical
  let t := outgoing A v
  have t_card : t.card = 4 := out_four v
  have htarc (x : Vertex) : x ∈ t ↔ A v x := by simp [t, outgoing]
  have destinations : ∀ x ∈ t, ∀ y, A x y → y ∈ t ∨ y ∈ r := by
    intro x hx y hxy
    by_cases hy : A v y
    · exact Or.inl ((htarc y).mpr hy)
    refine Or.inr ((r_mem y).mpr ⟨?_, hy, ?_⟩)
    · intro h
      subst y
      exact orientation v x ((htarc x).mp hx) hxy
    · exact noTriangle v x y ((htarc x).mp hx) hxy
  have next : ∀ x ∈ t, ∃ y ∈ t, A x y := by
    intro x hx
    by_contra! none
    have hsub : outgoing A x ⊆ r := by
      intro y hy
      have arc := (mem_filter.mp hy).2
      exact (destinations x hx y arc).resolve_left (fun h => none y h arc)
    have contradiction := card_le_card hsub
    rw [out_four x, hr] at contradiction
    omega
  have one := four_vertex_cycle A orientation noTriangle t t_card next
  refine ⟨one, ?_⟩
  intro x hx y hy
  have hsub : outgoing A x ⊆ t.filter (A x) ∪ r := by
    intro z hz
    have arc := (mem_filter.mp hz).2
    rcases destinations x hx z arc with ht | hr
    · exact mem_union_left _ (mem_filter.mpr ⟨ht, arc⟩)
    · exact mem_union_right _ hr
  have sizes := card_union_le (t.filter (A x)) r
  rw [one x hx, hr] at sizes
  have equal := eq_of_subset_of_card_le hsub (by simpa [out_four x] using sizes)
  have hm : y ∈ outgoing A x := by rw [equal]; exact mem_union_right _ hy
  exact (mem_filter.mp hm).2

theorem triangle_of_four_regular (A : Arc) [DecidableRel A]
    (orientation : ∀ x y, A x y → ¬ A y x)
    (out_four : ∀ v, (outgoing A v).card = 4)
    (in_four : ∀ v, (incoming A v).card = 4) :
    ∃ x y z, A x y ∧ A y z ∧ A z x := by
  classical
  by_contra! noTriangle
  let v : Vertex := 0
  let s := incoming A v
  let t := outgoing A v
  let r := (univ : Finset Vertex) \ insert v (s ∪ t)
  have s_card : s.card = 4 := in_four v
  have t_card : t.card = 4 := out_four v
  have r_mem (x : Vertex) : x ∈ r ↔ x ≠ v ∧ ¬ A v x ∧ ¬ A x v := by
    simp [r, s, t, outgoing, incoming, and_comm]
  have hsarc (x : Vertex) : x ∈ s ↔ A x v := by
    constructor
    · intro h
      exact (mem_filter.mp h).2
    · intro h
      exact mem_filter.mpr ⟨mem_univ _, h⟩
  have htarc (x : Vertex) : x ∈ t ↔ A v x := by simp [t, outgoing]
  have hdisj : Disjoint s t := by
    exact disjoint_left.mpr fun x hs ht =>
      orientation x v ((hsarc x).mp hs) ((htarc x).mp ht)
  have hnotMem : v ∉ s ∪ t := by
    intro h
    have hloop : A v v := (mem_union.mp h).elim ((hsarc v).mp) ((htarc v).mp)
    exact orientation v v hloop hloop
  have hr : r.card = 3 := by
    dsimp [r]
    rw [card_sdiff_of_subset (subset_univ _), card_insert_of_notMem hnotMem,
      card_union_of_disjoint hdisj, s_card, t_card]
    simp
  obtain ⟨_, outR⟩ := out_shore A orientation out_four noTriangle v r hr r_mem
  let rev : Arc := fun x y => A y x
  let _ : DecidableRel rev := fun x y => inferInstanceAs (Decidable (A y x))
  have revNoTriangle : ∀ x y z, rev x y → rev y z → ¬ rev z x := by
    intro x y z hxy hyz
    exact noTriangle z y x hyz hxy
  have revR : ∀ x, x ∈ r ↔ x ≠ v ∧ ¬ rev v x ∧ ¬ rev x v := by
    intro x
    simpa [rev, and_comm] using r_mem x
  obtain ⟨_, inR⟩ := out_shore rev (fun x y => orientation y x)
    in_four revNoTriangle v r hr revR
  obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < r.card)
  have out_contained : ∀ x ∈ s, outgoing A x ⊆ insert v s := by
    intro x hx y hy
    have hxrev : x ∈ outgoing rev v := hx
    have arc : A x y := (mem_filter.mp hy).2
    by_cases hyv : y = v
    · exact mem_insert.mpr (Or.inl hyv)
    by_cases hys : y ∈ s
    · exact mem_insert.mpr (Or.inr hys)
    by_cases hyt : y ∈ t
    · exact (noTriangle x y z arc (outR y hyt z hz) (inR x hxrev z hz)).elim
    have hyr : y ∈ r := (r_mem y).mpr
      ⟨hyv, fun h => hyt ((htarc y).mpr h), fun h => hys ((hsarc y).mpr h)⟩
    exact (orientation x y arc (inR x hxrev y hyr)).elim
  have next : ∀ x ∈ s, ∃ y ∈ s, A x y := by
    intro x hx
    by_contra! none
    have few : outgoing A x ⊆ {v} := by
      intro y hy
      rcases mem_insert.mp (out_contained x hx hy) with h | h
      · exact mem_singleton.mpr h
      · exact (none y h (mem_filter.mp hy).2).elim
    have small := card_le_card few
    rw [out_four x, card_singleton] at small
    omega
  obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < s.card)
  have one := four_vertex_cycle A orientation noTriangle s s_card next x hx
  have few : outgoing A x ⊆ insert v (s.filter (A x)) := by
    intro y hy
    rcases mem_insert.mp (out_contained x hx hy) with h | h
    · exact mem_insert.mpr (Or.inl h)
    · exact mem_insert_of_mem (mem_filter.mpr ⟨h, (mem_filter.mp hy).2⟩)
  have small := (card_le_card few).trans (card_insert_le _ _)
  rw [out_four x, one] at small
  omega

end DirectedPacking.Twelve

#print axioms DirectedPacking.Twelve.triangle_of_four_regular
