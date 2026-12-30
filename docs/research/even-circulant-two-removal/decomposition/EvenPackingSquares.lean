import EvenPackingNodes

namespace DirectedPacking
namespace EvenOrder

open Finset

/-- One representative per unordered pair of complementary shifts.
The half-shift, if present, takes only d/2 anchors. -/
def squareSeeds (d : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 3 (d-3) ×ˢ range d).filter (fun p =>
    p.1 < d-p.1 ∨ (p.1 = d-p.1 ∧ p.2 < p.1))

theorem square_seed_bounds (d : ℕ) (p : squareSeeds d) :
    3 ≤ p.val.1 ∧ p.val.1 ≤ d-3 ∧ p.val.2 < d ∧
      (p.val.1 < d-p.val.1 ∨ (p.val.1 = d-p.val.1 ∧ p.val.2 < p.val.1)) := by
  have h := p.property
  simp only [squareSeeds,mem_filter,mem_product,mem_Icc,mem_range] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

theorem square_seed_count (d : ℕ) (hd : 6 ≤ d) :
    2*(squareSeeds d).card = d*(d-5) := by
  let U := Icc 3 (d-3) ×ˢ range d
  let f (p : ℕ × ℕ) : ℕ × ℕ := (d-p.1,d-1-p.2)
  have hEquiv : (squareSeeds d).image f = U \ squareSeeds d := by
    ext p
    simp only [squareSeeds, U,mem_image,mem_sdiff,mem_filter,mem_product,mem_Icc,mem_range]
    constructor
    · rintro ⟨⟨s,a⟩,h,rfl⟩
      simp only [f]
      omega
    · intro h
      refine ⟨f p,?_,?_⟩
      · simp only [f]
        omega
      · apply Prod.ext <;> simp only [f] <;> omega
  have hInj : Set.InjOn f (squareSeeds d) := by
    intro p hp q hq he
    have hp' : 3 ≤ p.1 ∧ p.1 ≤ d-3 ∧ p.2 < d :=
      ⟨(square_seed_bounds d ⟨p,hp⟩).1,(square_seed_bounds d ⟨p,hp⟩).2.1,(square_seed_bounds d ⟨p,hp⟩).2.2.1⟩
    have hq' : 3 ≤ q.1 ∧ q.1 ≤ d-3 ∧ q.2 < d :=
      ⟨(square_seed_bounds d ⟨q,hq⟩).1,(square_seed_bounds d ⟨q,hq⟩).2.1,(square_seed_bounds d ⟨q,hq⟩).2.2.1⟩
    simp only [f,Prod.mk.injEq] at he
    apply Prod.ext <;> omega
  have hSub : squareSeeds d ⊆ U := filter_subset _ _
  have hCount := congrArg Finset.card hEquiv
  rw [card_image_of_injOn hInj,card_sdiff_of_subset hSub] at hCount
  have hSubset := card_le_card hSub
  have hU : U.card = d*(d-5) := by
    rw [show U = Icc 3 (d-3) ×ˢ range d from rfl,card_product,Nat.card_Icc,card_range,mul_comm]
    congr 1
  omega

theorem family_card (d : ℕ) (hd : 6 ≤ d) :
    d + (2*d + (2 + (squareSeeds d).card)) = (d+1).choose 2 + 2 := by
  rw [Nat.choose_two_right,Nat.add_sub_cancel]
  have hCount := square_seed_count d hd
  have hProduct : (d+1)*d = d*(d-5)+6*d := by
    have hAdd : d-5+5 = d := by omega
    calc
      (d+1)*d = d*d+d := by ring
      _ = d*(d-5+5)+d := by rw [hAdd]
      _ = _ := by ring
  omega

private theorem square_shift_bounds (d : ℕ) (p : squareSeeds d) (j : Fin 4) :
    3 ≤ squareStep d p.val.1 j ∧ squareStep d p.val.1 j ≤ d-3 := by
  obtain ⟨h1,h2,_,_⟩ := square_seed_bounds d p
  fin_cases j <;> simp [squareStep] <;> omega

theorem square_weight (d : ℕ) (hd : 6 ≤ d) (p : squareSeeds d) (j : Fin 4) :
    (squareNodes d p.val.1 p.val.2 (finRotate 4 j) - squareNodes d p.val.1 p.val.2 j).val =
      squareStep d p.val.1 j := by
  obtain ⟨_,h2,_,_⟩ := square_seed_bounds d p
  have hS := square_shift_bounds d p j
  rw [square_step d p.val.1 (by omega) p.val.2 j,ZMod.val_natCast_of_lt (by omega)]

private theorem square_seed_from_arc (d : ℕ) (hd : 6 ≤ d) (p q : squareSeeds d) (i j : Fin 4)
    (htail : squareNodes d p.val.1 p.val.2 i = squareNodes d q.val.1 q.val.2 j)
    (hstep : squareStep d p.val.1 i = squareStep d q.val.1 j) : p = q := by
  obtain ⟨hp1,hp2,hp3,hp4⟩ := square_seed_bounds d p
  obtain ⟨hq1,hq2,hq3,hq4⟩ := square_seed_bounds d q
  have hpCycle : p.val.1 = q.val.1 := by
    fin_cases i <;> fin_cases j <;> simp [squareStep] at hstep <;> omega
  apply Subtype.ext
  refine Prod.ext hpCycle ?_
  have hRaw := congrArg ZMod.val htail
  unfold squareNodes at hRaw
  rw [← Nat.cast_add,← Nat.cast_add,ZMod.val_natCast,ZMod.val_natCast] at hRaw
  have modulo (z : ℕ) (hz : z < 4*d) :
      z%(2*d) = z ∨ z%(2*d)+2*d = z := by
    by_cases h : z < 2*d
    · exact Or.inl (Nat.mod_eq_of_lt h)
    · right
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
  have hpLt : p.val.2 + squareOffsets d p.val.1 i < 4*d := by
    fin_cases i <;> simp [squareOffsets] <;> omega
  have hqLt : q.val.2 + squareOffsets d q.val.1 j < 4*d := by
    fin_cases j <;> simp [squareOffsets] <;> omega
  have hpMod := modulo _ hpLt
  have hqMod := modulo _ hqLt
  fin_cases i <;> fin_cases j <;>
    simp [squareStep,squareOffsets] at hRaw hpMod hqMod hstep <;> omega

theorem square_arc_distinct (d : ℕ) (hd : 6 ≤ d) (p q : squareSeeds d) (i j : Fin 4)
    (htail : squareNodes d p.val.1 p.val.2 i = squareNodes d q.val.1 q.val.2 j)
    (hhead : squareNodes d p.val.1 p.val.2 (finRotate 4 i) =
      squareNodes d q.val.1 q.val.2 (finRotate 4 j)) : p = q := by
  apply square_seed_from_arc d hd p q i j htail
  rw [← square_weight d hd p i, ← square_weight d hd q j,htail,hhead]

end EvenOrder
end DirectedPacking

#print axioms DirectedPacking.EvenOrder.family_card
#print axioms DirectedPacking.EvenOrder.square_arc_distinct
