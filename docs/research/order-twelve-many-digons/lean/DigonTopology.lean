import DenseTriangle

open Finset

namespace DirectedPacking.Twelve

def residual (A : Arc) (u v : Vertex) : Prop := A u v ∧ ¬ A v u

instance residualDecidable (A : Arc) [DecidableRel A] : DecidableRel (residual A) :=
  fun u v => inferInstanceAs (Decidable (A u v ∧ ¬ A v u))

def digonNeighbors (A : Arc) [DecidableRel A] (v : Vertex) : Finset Vertex :=
  univ.filter (fun u => A v u ∧ A u v)

def missingPair (A : Arc) (u v : Vertex) : Prop :=
  u ≠ v ∧ ¬ residual A u v ∧ ¬ residual A v u

instance missingPairDecidable (A : Arc) [DecidableRel A] : DecidableRel (missingPair A) :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ¬ residual A u v ∧ ¬ residual A v u))

private theorem outgoing_split (A : Arc) [DecidableRel A] (v : Vertex) :
    (outgoing (residual A) v).card + (digonNeighbors A v).card =
      (outgoing A v).card := by
  have disj : Disjoint (outgoing (residual A) v) (digonNeighbors A v) := by
    simp only [disjoint_left, outgoing, digonNeighbors, mem_filter, mem_univ, true_and, residual]
    exact fun _ h k => h.2 k.2
  rw [← card_union_of_disjoint disj]
  congr 1
  ext u
  simp [outgoing, digonNeighbors, residual]
  tauto

private theorem incoming_split (A : Arc) [DecidableRel A] (v : Vertex) :
    (incoming (residual A) v).card + (digonNeighbors A v).card =
      (incoming A v).card := by
  have disj : Disjoint (incoming (residual A) v) (digonNeighbors A v) := by
    apply disjoint_left.mpr
    intro u hu hk
    exact (mem_filter.mp hu).2.2 (mem_filter.mp hk).2.1
  rw [← card_union_of_disjoint disj]
  congr 1
  ext u
  rw [mem_union]
  constructor
  · intro hu
    rcases hu with hu | hu
    · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2.1⟩
    · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2.2⟩
  · intro hu
    have h := (mem_filter.mp hu).2
    by_cases huv : A v u
    · exact Or.inr (mem_filter.mpr ⟨mem_univ _, huv, h⟩)
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _, h, huv⟩)

theorem residual_balanced (A : Arc) [DecidableRel A]
    (balanced : ∀ v, (incoming A v).card = (outgoing A v).card) :
    ∀ v, (incoming (residual A) v).card = (outgoing (residual A) v).card := by
  intro v
  have hIn := incoming_split A v
  have hOut := outgoing_split A v
  have h := balanced v
  omega

theorem missingPair_symmetric (A : Arc) : ∀ u v, missingPair A u v → missingPair A v u := by
  intro u v h
  exact ⟨Ne.symm h.1, h.2.2, h.2.1⟩

theorem missingPair_card (A : Arc) [DecidableRel A] (v : Vertex)
    (outDegree : (outgoing A v).card = 5) (inDegree : (incoming A v).card = 5) :
    (univ.filter (missingPair A v)).card = 1 + 2 * (digonNeighbors A v).card := by
  have disj : Disjoint (outgoing (residual A) v) (incoming (residual A) v) := by
    apply disjoint_left.mpr
    intro u hu hk
    exact (mem_filter.mp hu).2.2 (mem_filter.mp hk).2.1
  have subset : outgoing (residual A) v ∪ incoming (residual A) v ⊆ univ.erase v := by
    intro u h
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    intro eq
    subst u
    rcases mem_union.mp h with h | h
    · exact (mem_filter.mp h).2.2 (mem_filter.mp h).2.1
    · exact (mem_filter.mp h).2.2 (mem_filter.mp h).2.1
  have identity :
      univ.filter (missingPair A v) =
        (univ.erase v) \ (outgoing (residual A) v ∪ incoming (residual A) v) := by
    ext u
    simp [missingPair, outgoing, incoming, ne_comm]
  have sumCards := card_sdiff_add_card_eq_card subset
  rw [← identity, card_union_of_disjoint disj] at sumCards
  have hErase : (univ.erase v : Finset Vertex).card = 11 := by simp
  have hOut := outgoing_split A v
  have hIn := incoming_split A v
  omega

theorem zero_digon_missing_partner (A : Arc) [DecidableRel A]
    (outDegree : ∀ v, (outgoing A v).card = 5) (inDegree : ∀ v, (incoming A v).card = 5)
    (noDigon : ∀ u v, ¬ (A u v ∧ A v u)) (v : Vertex) :
    ∃! u, missingPair A v u := by
  have h := missingPair_card A v (outDegree v) (inDegree v)
  have empty : digonNeighbors A v = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro u
    simpa [digonNeighbors] using noDigon v u
  rw [empty] at h
  obtain ⟨u, hu⟩ := card_eq_one.mp h
  refine ⟨u, ?_, ?_⟩
  · have hm : u ∈ univ.filter (missingPair A v) := by simp [hu]
    exact (mem_filter.mp hm).2
  · intro z hz
    have hmem : z ∈ univ.filter (missingPair A v) := mem_filter.mpr ⟨mem_univ _, hz⟩
    simpa [hu] using hmem

private theorem one_digon_neighbors (A : Arc) [DecidableRel A] (a b : Vertex)
    (hab : a ≠ b) (ab : A a b) (ba : A b a)
    (only : ∀ u v, A u v → A v u → (u = a ∧ v = b) ∨ (u = b ∧ v = a))
    (v : Vertex) :
    (digonNeighbors A v).card = if v = a ∨ v = b then 1 else 0 := by
  by_cases ha : v = a
  · subst v
    have hs : digonNeighbors A a = {b} := by
      ext u
      constructor
      · intro hu
        have h := (mem_filter.mp hu).2
        rcases only a u h.1 h.2 with h | h
        · exact mem_singleton.mpr h.2
        · exact (hab h.1).elim
      · intro hu
        have : u = b := mem_singleton.mp hu
        subst u
        simp [digonNeighbors, ab, ba]
    simp [hs]
  · by_cases hb : v = b
    · subst v
      have hs : digonNeighbors A b = {a} := by
        ext u
        constructor
        · intro hu
          have h := (mem_filter.mp hu).2
          rcases only b u h.1 h.2 with h | h
          · exact (ha h.1).elim
          · exact mem_singleton.mpr h.2
        · intro hu
          have : u = a := mem_singleton.mp hu
          subst u
          simp [digonNeighbors, ab, ba]
      simp [hs]
    · have hs : digonNeighbors A v = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro u hu
        have h := (mem_filter.mp hu).2
        rcases only v u h.1 h.2 with h | h
        · exact ha h.1
        · exact hb h.1
      simp [hs, ha, hb]

theorem one_digon_missing_degrees (A : Arc) [DecidableRel A]
    (outDegree : ∀ v, (outgoing A v).card = 5) (inDegree : ∀ v, (incoming A v).card = 5)
    (a b : Vertex) (hab : a ≠ b) (ab : A a b) (ba : A b a)
    (only : ∀ u v, A u v → A v u → (u = a ∧ v = b) ∨ (u = b ∧ v = a)) :
    missingPair A a b ∧
      ∀ v, (univ.filter (missingPair A v)).card = if v = a ∨ v = b then 3 else 1 := by
  refine ⟨by simp [missingPair, residual, hab, ab, ba], ?_⟩
  intro v
  rw [missingPair_card A v (outDegree v) (inDegree v), one_digon_neighbors A a b hab ab ba only v]
  split <;> decide

private theorem missing_eq_of_card_one (A : Arc) [DecidableRel A] (v u w : Vertex)
    (card : (univ.filter (missingPair A v)).card = 1)
    (hu : missingPair A v u) (hw : missingPair A v w) : u = w := by
  obtain ⟨z, hz⟩ := card_eq_one.mp card
  have hmu : u ∈ univ.filter (missingPair A v) := mem_filter.mpr ⟨mem_univ _, hu⟩
  have hmw : w ∈ univ.filter (missingPair A v) := mem_filter.mpr ⟨mem_univ _, hw⟩
  rw [hz] at hmu hmw
  exact (mem_singleton.mp hmu).trans (mem_singleton.mp hmw).symm

theorem one_digon_missing_structure (A : Arc) [DecidableRel A]
    (outDegree : ∀ v, (outgoing A v).card = 5) (inDegree : ∀ v, (incoming A v).card = 5)
    (a b : Vertex) (hab : a ≠ b) (ab : A a b) (ba : A b a)
    (only : ∀ u v, A u v → A v u → (u = a ∧ v = b) ∨ (u = b ∧ v = a)) :
    ∃ s t r : Finset Vertex,
      s.card = 2 ∧ t.card = 2 ∧ r.card = 6 ∧ Disjoint s t ∧
      (∀ x, x ∈ s ↔ x ≠ b ∧ missingPair A a x) ∧
      (∀ x, x ∈ t ↔ x ≠ a ∧ missingPair A b x) ∧
      (∀ x, x ∈ r ↔ x ∉ insert a (insert b (s ∪ t))) ∧
      ∀ x ∈ r, ∃! y, y ∈ r ∧ missingPair A x y := by
  classical
  obtain ⟨hAB, hDegree⟩ := one_digon_missing_degrees A outDegree inDegree a b hab ab ba only
  let s := (univ.filter (missingPair A a)).erase b
  let t := (univ.filter (missingPair A b)).erase a
  let excluded := insert a (insert b (s ∪ t))
  let r := (univ : Finset Vertex) \ excluded
  have ms (x : Vertex) : x ∈ s ↔ x ≠ b ∧ missingPair A a x := by
    simp [s]
  have mt (x : Vertex) : x ∈ t ↔ x ≠ a ∧ missingPair A b x := by
    simp [t]
  have mr (x : Vertex) : x ∈ r ↔ x ∉ excluded := by simp [r]
  have hs : s.card = 2 := by
    have hb : b ∈ univ.filter (missingPair A a) := mem_filter.mpr ⟨mem_univ _, hAB⟩
    have h := card_erase_add_one hb
    rw [hDegree a] at h
    simpa [s] using h
  have ht : t.card = 2 := by
    have ha : a ∈ univ.filter (missingPair A b) :=
      mem_filter.mpr ⟨mem_univ _, missingPair_symmetric A _ _ hAB⟩
    have h := card_erase_add_one ha
    rw [hDegree b] at h
    simpa [t] using h
  have hst : Disjoint s t := by
    apply disjoint_left.mpr
    intro x hxs hxt
    have hxa := (ms x).mp hxs
    have hxb := (mt x).mp hxt
    have hCard : (univ.filter (missingPair A x)).card = 1 := by
      simp [hDegree, hxb.1, hxa.1]
    exact hab (missing_eq_of_card_one A x a b hCard
      (missingPair_symmetric A a x hxa.2) (missingPair_symmetric A b x hxb.2))
  have has : a ∉ s := fun h => ((ms a).mp h).2.1 rfl
  have hat : a ∉ t := fun h => ((mt a).mp h).1 rfl
  have hbs : b ∉ s := fun h => ((ms b).mp h).1 rfl
  have hbt : b ∉ t := fun h => ((mt b).mp h).2.1 rfl
  have hExcluded : excluded.card = 6 := by
    rw [show excluded = insert a (insert b (s ∪ t)) by rfl,
      card_insert_of_notMem, card_insert_of_notMem, card_union_of_disjoint hst, hs, ht]
    · simp [hbs, hbt]
    · simp [hab, has, hat]
  have hr : r.card = 6 := by
    simp [r, card_sdiff_of_subset (subset_univ excluded), hExcluded]
  refine ⟨s, t, r, hs, ht, hr, hst, ms, mt, mr, ?_⟩
  intro x hx
  have hxN := (mr x).mp hx
  have hxa : x ≠ a := fun h => hxN (mem_insert.mpr (Or.inl h))
  have hxb : x ≠ b := fun h => hxN (mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl h))))
  have hCard : (univ.filter (missingPair A x)).card = 1 := by simp [hDegree, hxa, hxb]
  obtain ⟨y, hy⟩ := card_eq_one.mp hCard
  have hmy : y ∈ univ.filter (missingPair A x) := by simp [hy]
  have hxy := (mem_filter.mp hmy).2
  have hyr : y ∈ r := by
    apply (mr y).mpr
    intro hyN
    rcases mem_insert.mp hyN with hya | hyN
    · subst y
      have hxs := (ms x).mpr ⟨hxb, missingPair_symmetric A x a hxy⟩
      exact hxN (mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ hxs)))
    rcases mem_insert.mp hyN with hyb | hyN
    · subst y
      have hxt := (mt x).mpr ⟨hxa, missingPair_symmetric A x b hxy⟩
      exact hxN (mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ hxt)))
    rcases mem_union.mp hyN with hys | hyt
    · have ha := (ms y).mp hys
      have hya : y ≠ a := Ne.symm ha.2.1
      have hCard : (univ.filter (missingPair A y)).card = 1 := by simp [hDegree, hya, ha.1]
      exact hxa (missing_eq_of_card_one A y x a hCard
        (missingPair_symmetric A x y hxy) (missingPair_symmetric A a y ha.2))
    · have hb := (mt y).mp hyt
      have hyb : y ≠ b := Ne.symm hb.2.1
      have hCard : (univ.filter (missingPair A y)).card = 1 := by simp [hDegree, hb.1, hyb]
      exact hxb (missing_eq_of_card_one A y x b hCard
        (missingPair_symmetric A x y hxy) (missingPair_symmetric A b y hb.2))
  refine ⟨y, ⟨hyr, hxy⟩, ?_⟩
  intro z hz
  exact missing_eq_of_card_one A x z y hCard hz.2 hxy

end DirectedPacking.Twelve

#print axioms DirectedPacking.Twelve.residual_balanced
#print axioms DirectedPacking.Twelve.missingPair_card
#print axioms DirectedPacking.Twelve.zero_digon_missing_partner
#print axioms DirectedPacking.Twelve.one_digon_missing_degrees
#print axioms DirectedPacking.Twelve.one_digon_missing_structure
