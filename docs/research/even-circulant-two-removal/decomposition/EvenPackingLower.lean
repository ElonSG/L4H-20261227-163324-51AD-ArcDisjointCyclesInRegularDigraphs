import EvenPackingSquares

namespace DirectedPacking
namespace EvenOrder

open Finset

private abbrev Index (d : ℕ) :=
    Fin d ⊕ (ZMod (2*d) ⊕ (Fin 2 ⊕ squareSeeds d))

private def length (d : ℕ) : Index d → ℕ
  | .inl _ => 2
  | .inr (.inl _) => 3
  | .inr (.inr (.inl _)) => d
  | .inr (.inr (.inr _)) => 4

private def nodes (d : ℕ) : (i : Index d) → Fin (length d i) → ZMod (2*d)
  | .inl a => digonNodes d a
  | .inr (.inl a) => triangleNodes d a
  | .inr (.inr (.inl a)) => parityNodes d a
  | .inr (.inr (.inr a)) => squareNodes d a.val.1 a.val.2

private def edgeWeight (d : ℕ) (i : Index d) (j : Fin (length d i)) : ℕ :=
  (nodes d i (finRotate (length d i) j) - nodes d i j).val

private theorem digon_weight_val (d : ℕ) (hd : 6 ≤ d) [NeZero (2*d)] (a : Fin d) (j : Fin 2) :
    edgeWeight d (.inl a) j = d := by
  change (digonNodes d a (finRotate 2 j) - digonNodes d a j).val = d
  rw [digon_step d a j,ZMod.val_natCast_of_lt (by omega)]

private def triangleStep (d : ℕ) (j : Fin 3) : ℕ := ![1,d-2,d+1] j

private theorem triangle_weight_val (d : ℕ) (hd : 6 ≤ d) [NeZero (2*d)] (a : ZMod (2*d)) (j : Fin 3) :
    edgeWeight d (.inr (.inl a)) j = triangleStep d j := by
  change (triangleNodes d a (finRotate 3 j) - triangleNodes d a j).val = triangleStep d j
  fin_cases j
  · change (triangleNodes d a (finRotate 3 0) - triangleNodes d a 0).val = 1
    rw [triangle_step_first d a]
    simpa only [Nat.cast_one] using (ZMod.val_natCast_of_lt (n := 2*d) (a := 1) (by omega))
  · change (triangleNodes d a (finRotate 3 1) - triangleNodes d a 1).val = d-2
    rw [triangle_step_second d hd a,ZMod.val_natCast_of_lt (by omega)]
  · change (triangleNodes d a (finRotate 3 2) - triangleNodes d a 2).val = d+1
    rw [triangle_step_third d hd a,ZMod.val_natCast_of_lt (by omega)]

private theorem parity_weight_val (d : ℕ) (hd : 6 ≤ d) (a : Fin 2) (j : Fin d) :
    edgeWeight d (.inr (.inr (.inl a))) j = 2 := by
  change (parityNodes d a (finRotate d j) - parityNodes d a j).val = 2
  rw [parity_step]
  exact ZMod.val_natCast_of_lt (n := 2*d) (a := 2) (by omega)

private theorem square_weight_val (d : ℕ) (hd : 6 ≤ d) (a : squareSeeds d) (j : Fin 4) :
    edgeWeight d (.inr (.inr (.inr a))) j = squareStep d a.val.1 j :=
  square_weight d hd a j

private theorem pair_lt (d : ℕ) (a : squareSeeds d) (j : Fin 4) :
    3 ≤ squareStep d a.val.1 j ∧ squareStep d a.val.1 j ≤ d-3 := by
  have h := square_seed_bounds d a
  fin_cases j <;> simp [squareStep] <;> omega

private theorem triangle_shift_inj (d : ℕ) (hd : 6 ≤ d) :
    Function.Injective (triangleStep d) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [triangleStep] at h ⊢ <;> omega

private theorem triangle_shift_bounds (d : ℕ) (j : Fin 3) :
    triangleStep d j = 1 ∨ triangleStep d j = d-2 ∨ triangleStep d j = d+1 := by
  fin_cases j <;> simp [triangleStep]

private theorem digon_base_eq (d : ℕ) (a b : Fin d) (i j : Fin 2)
    (h : digonNodes d a i = digonNodes d b j) : a = b := by
  have ha := a.isLt
  have hb := b.isLt
  apply Fin.ext
  have hRaw := congrArg ZMod.val h
  unfold digonNodes at hRaw
  rw [← Nat.cast_add,← Nat.cast_add,ZMod.val_natCast,ZMod.val_natCast] at hRaw
  have hA : a.val+digonOffsets d i < 2*d := by fin_cases i <;> simp [digonOffsets] <;> omega
  have hB : b.val+digonOffsets d j < 2*d := by fin_cases j <;> simp [digonOffsets] <;> omega
  rw [Nat.mod_eq_of_lt hA,Nat.mod_eq_of_lt hB] at hRaw
  fin_cases i <;> fin_cases j <;> simp [digonOffsets] at hRaw <;> omega

private theorem parity_base_eq (d : ℕ) (a b : Fin 2) (i j : Fin d)
    (h : parityNodes d a i = parityNodes d b j) : a = b := by
  apply Fin.ext
  have ha := a.isLt
  have hb := b.isLt
  have hi := i.isLt
  have hj := j.isLt
  have hRaw := congrArg ZMod.val h
  unfold parityNodes at hRaw
  rw [← Nat.cast_add,← Nat.cast_add,ZMod.val_natCast_of_lt (by omega),
    ZMod.val_natCast_of_lt (by omega)] at hRaw
  omega

private theorem from_edge (d : ℕ) (hd : 6 ≤ d) [NeZero (2*d)]
    (a b : Index d) (i : Fin (length d a)) (j : Fin (length d b))
    (htail : nodes d a i = nodes d b j)
    (hhead : nodes d a (finRotate (length d a) i) = nodes d b (finRotate (length d b) j)) : a = b := by
  have hw : edgeWeight d a i = edgeWeight d b j := by unfold edgeWeight; rw [htail,hhead]
  rcases a with a | a
  · have ha := digon_weight_val d hd a i
    rcases b with b | (b | (b | b))
    · exact congrArg Sum.inl (digon_base_eq d a b i j htail)
    · have hb := triangle_weight_val d hd b j
      rcases triangle_shift_bounds d j with h | h | h <;> omega
    · have hb := parity_weight_val d hd b j
      omega
    · have hb := square_weight_val d hd b j
      have hbs := pair_lt d b j
      omega
  · rcases a with a | (a | a)
    · have ha := triangle_weight_val d hd a i
      rcases b with b | (b | (b | b))
      · have hb := digon_weight_val d hd b j
        rcases triangle_shift_bounds d i with h | h | h <;> omega
      · have hb := triangle_weight_val d hd b j
        have he : i = j := triangle_shift_inj d hd (by omega)
        subst j
        have h : a = b := add_right_cancel htail
        exact congrArg (fun c : ZMod (2*d) => Sum.inr (Sum.inl c)) h
      · have hb := parity_weight_val d hd b j
        rcases triangle_shift_bounds d i with h | h | h <;> omega
      · have hb := square_weight_val d hd b j
        have hbs := pair_lt d b j
        rcases triangle_shift_bounds d i with h | h | h <;> omega
    · have ha := parity_weight_val d hd a i
      rcases b with b | (b | (b | b))
      · have hb := digon_weight_val d hd b j
        omega
      · have hb := triangle_weight_val d hd b j
        rcases triangle_shift_bounds d j with h | h | h <;> omega
      · exact congrArg (fun c : Fin 2 => Sum.inr (Sum.inr (Sum.inl c)))
          (parity_base_eq d a b i j htail)
      · have hb := square_weight_val d hd b j
        have hbs := pair_lt d b j
        omega
    · have ha := square_weight_val d hd a i
      have has := pair_lt d a i
      rcases b with b | (b | (b | b))
      · have hb := digon_weight_val d hd b j
        omega
      · have hb := triangle_weight_val d hd b j
        rcases triangle_shift_bounds d j with h | h | h <;> omega
      · have hb := parity_weight_val d hd b j
        omega
      · exact congrArg (fun c : squareSeeds d => Sum.inr (Sum.inr (Sum.inr c)))
          (square_arc_distinct d hd a b i j htail hhead)

private theorem cycle_valid (d : ℕ) (hd : 6 ≤ d) [NeZero (2*d)] (i : Index d) :
    0 < length d i ∧ Function.Injective (nodes d i) ∧
      ∀ j, arc d (nodes d i j) (nodes d i (finRotate (length d i) j)) := by
  rcases i with a | (a | (a | a))
  · exact ⟨by change 0 < 2; decide,digon_nodes_inj d hd a,digon_arcs d hd a⟩
  · exact ⟨by change 0 < 3; decide,triangle_nodes_inj d hd a,triangle_arcs d hd a⟩
  · exact ⟨by simpa only [length] using (show 0 < d by omega),parity_nodes_inj d a,parity_arcs d hd a⟩
  · have hb := square_seed_bounds d a
    exact ⟨by change 0 < 4; decide,square_nodes_inj d a.val.1 (by omega) (by omega) a.val.2,
      square_arcs d a.val.1 hd hb.1 hb.2.1 a.val.2⟩

private theorem family_covers (d : ℕ) (hd : 6 ≤ d) [NeZero (2*d)] (a b : ZMod (2*d)) (hab : arc d a b) :
    ∃ (i : Index d) (j : Fin (length d i)), nodes d i j = a ∧
      nodes d i (finRotate (length d i) j) = b := by
  let I := Σ i : Index d, Fin (length d i)
  let E := (univ : Finset (ZMod (2*d) × ZMod (2*d))).filter (fun p => arc d p.1 p.2)
  let edge (p : I) : E :=
    ⟨(nodes d p.1 p.2,nodes d p.1 (finRotate (length d p.1) p.2)),
      mem_filter.mpr ⟨mem_univ _,(cycle_valid d hd p.1).2.2 p.2⟩⟩
  have hInj : Function.Injective edge := by
    rintro ⟨i,p⟩ ⟨j,q⟩ hi
    have he := congrArg Subtype.val hi
    have htail : nodes d i p = nodes d j q := congrArg Prod.fst he
    have hhead : nodes d i (finRotate (length d i) p) =
        nodes d j (finRotate (length d j) q) := congrArg Prod.snd he
    have hij := from_edge d hd i j p q htail hhead
    subst j
    have hpq := (cycle_valid d hd i).2.1 htail
    subst q
    rfl
  have hICard : Fintype.card I = (2*d)*d := by
    change Fintype.card (Σ i : Index d, Fin (length d i)) = _
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin,Fintype.sum_sum_type]
    change (∑ _ : Fin d, 2) + ((∑ _ : ZMod (2*d), 3) +
      ((∑ _ : Fin 2, d) + (∑ _ : squareSeeds d, 4))) = _
    simp only [sum_const,card_univ,Fintype.card_fin,ZMod.card,Nat.nsmul_eq_mul,Fintype.card_coe]
    calc
      _ = 10*d + 2*(2*(squareSeeds d).card) := by ring
      _ = 2*(d*(d-5+5)) := by rw [square_seed_count d hd]; ring
      _ = _ := by rw [show d-5+5 = d by omega]; ring
  have hECard : Fintype.card E = (2*d)*d := by
    rw [Fintype.card_coe]
    change (univ.filter (fun p : ZMod (2*d) × ZMod (2*d) => arc d p.1 p.2)).card = _
    rw [card_filter,Fintype.sum_prod_type]
    change (∑ x : ZMod (2*d), ∑ y : ZMod (2*d), if arc d x y then 1 else 0) = _
    simp_rw [← card_filter,(circulant_regular d hd).2.1]
    rw [sum_const,card_univ,ZMod.card,Nat.nsmul_eq_mul]
  have hs := ((Fintype.bijective_iff_injective_and_card edge).mpr ⟨hInj,hICard.trans hECard.symm⟩).2
  obtain ⟨⟨i,j⟩,hi⟩ := hs ⟨(a,b),mem_filter.mpr ⟨mem_univ _,hab⟩⟩
  exact ⟨i,j,congrArg Prod.fst (congrArg Subtype.val hi),congrArg Prod.snd (congrArg Subtype.val hi)⟩

/-- The explicit even-circulant cycles partition the original arcs. -/
theorem even_circulant_full_decomposition (d : ℕ) (hd : 6 ≤ d) [NeZero (2*d)] :
    ∃ (m : Fin ((d+1).choose 2 + 2) → ℕ)
      (c : ∀ i, Fin (m i) → ZMod (2*d)),
      (∀ i, 0 < m i ∧ Function.Injective (c i) ∧
        ∀ j, arc d (c i j) (c i (finRotate (m i) j))) ∧
      (∀ i j, i ≠ j →
        Disjoint (Set.range fun a => (c i a, c i (finRotate (m i) a)))
          (Set.range fun b => (c j b, c j (finRotate (m j) b)))) ∧
      ∀ a b, arc d a b → ∃ i j, c i j = a ∧ c i (finRotate (m i) j) = b := by
  have hCard : Fintype.card (Index d) = (d+1).choose 2 + 2 := by
    change Fintype.card (Fin d ⊕ (ZMod (2*d) ⊕ (Fin 2 ⊕ squareSeeds d))) = _
    simp only [Fintype.card_sum,Fintype.card_fin,ZMod.card,Fintype.card_coe]
    exact family_card d hd
  let e := (Fintype.equivFinOfCardEq hCard).symm
  refine ⟨fun i => length d (e i),fun i => nodes d (e i),fun i => cycle_valid d hd (e i),?_,?_⟩
  · intro i j hne
    apply Set.disjoint_left.mpr
    rintro a ⟨p,rfl⟩ ⟨q,hq⟩
    have hTail := (congrArg Prod.fst hq).symm
    have hHead := (congrArg Prod.snd hq).symm
    exact hne (e.injective (from_edge d hd (e i) (e j) p q hTail hHead))
  · intro a b hab
    obtain ⟨k,j,ht,hh⟩ := family_covers d hd a b hab
    obtain ⟨i,hi⟩ := e.surjective k
    subst k
    exact ⟨i,j,ht,hh⟩

/-- The full decomposition also inhabits the frozen cycle packing predicate. -/
theorem even_circulant_packing_lower (d : ℕ) (hd : 6 ≤ d) [NeZero (2*d)] :
    PacksDirectedCycles (arc d) ((d+1).choose 2 + 2) := by
  obtain ⟨m,c,hValid,hDis,_⟩ := even_circulant_full_decomposition d hd
  exact ⟨m,c,hValid,hDis⟩

theorem even_circulant_packing_maximum (d : ℕ) (hd : 6 ≤ d) [NeZero (2*d)] :
    IsGreatest {r : ℕ | PacksDirectedCycles (arc d) r} ((d+1).choose 2 + 2) :=
  ⟨even_circulant_packing_lower d hd,fun _ h => even_circulant_packing_upper d _ hd h⟩

end EvenOrder
end DirectedPacking

#print axioms DirectedPacking.EvenOrder.even_circulant_packing_lower
#print axioms DirectedPacking.EvenOrder.even_circulant_full_decomposition
#print axioms DirectedPacking.EvenOrder.even_circulant_packing_maximum
