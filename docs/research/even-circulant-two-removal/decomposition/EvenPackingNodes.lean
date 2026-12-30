import EvenPackingUpper

namespace DirectedPacking
namespace EvenOrder

open Finset

private theorem nodes_injective (n k : ℕ) (u : ZMod n) (p : Fin k → ℕ)
    (hp : StrictMono p) (hb : ∀ j, p j < n) :
    Function.Injective (fun j => u + (p j : ZMod n)) := by
  intro i j h
  have he := congrArg ZMod.val (add_left_cancel h)
  rw [ZMod.val_natCast_of_lt (hb i),ZMod.val_natCast_of_lt (hb j)] at he
  exact hp.injective he

private theorem arc_of_offset (d : ℕ) (hd : 6 ≤ d) {a b : ZMod (2*d)} {s : ℕ}
    (hs : s ∈ offsets d) (he : b-a = (s : ZMod (2*d))) : arc d a b := by
  unfold arc
  rw [he,ZMod.val_natCast_of_lt (lt_modulus d hd hs)]
  exact hs

private theorem offset_in_interval (d s : ℕ) (hs : 1 ≤ s) (ht : s ≤ d-2) :
    s ∈ offsets d := by
  exact mem_union_left _ (mem_Icc.mpr ⟨hs,ht⟩)

private theorem offset_d (d : ℕ) : d ∈ offsets d := by
  exact mem_union_right _ (mem_insert_self _ _)

private theorem offset_d_add (d : ℕ) : d+1 ∈ offsets d := by
  exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))

def digonOffsets (d : ℕ) : Fin 2 → ℕ := ![0,d]
def triangleOffsets (d : ℕ) : Fin 3 → ℕ := ![0,1,d-1]
def squareOffsets (d s : ℕ) : Fin 4 → ℕ := ![0,s,d,d+s]

def digonNodes (d : ℕ) (a : Fin d) (j : Fin 2) : ZMod (2*d) :=
  (a.val : ZMod (2*d)) + (digonOffsets d j : ZMod (2*d))

def triangleNodes (d : ℕ) (a : ZMod (2*d)) (j : Fin 3) : ZMod (2*d) :=
  a + (triangleOffsets d j : ZMod (2*d))

def parityNodes (d : ℕ) (a : Fin 2) (j : Fin d) : ZMod (2*d) :=
  (a.val : ZMod (2*d)) + ((2*j.val : ℕ) : ZMod (2*d))

def squareNodes (d s a : ℕ) (j : Fin 4) : ZMod (2*d) :=
  (a : ZMod (2*d)) + (squareOffsets d s j : ZMod (2*d))

private theorem digon_offsets (d : ℕ) (hd : 6 ≤ d) :
    StrictMono (digonOffsets d) ∧ (∀ j, digonOffsets d j < 2*d) := by
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [digonOffsets]
    omega
  · intro j
    fin_cases j <;> simp [digonOffsets] <;> omega

private theorem triangle_offsets (d : ℕ) (hd : 6 ≤ d) :
    StrictMono (triangleOffsets d) ∧ (∀ j, triangleOffsets d j < 2*d) := by
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [triangleOffsets] <;> omega
  · intro j
    fin_cases j <;> simp [triangleOffsets] <;> omega

private theorem square_offsets (d s : ℕ) (hs : 0 < s) (h : s < d) :
    StrictMono (squareOffsets d s) ∧ (∀ j, squareOffsets d s j < 2*d) := by
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [squareOffsets] <;> omega
  · intro j
    fin_cases j <;> simp [squareOffsets] <;> omega

theorem digon_nodes_inj (d : ℕ) (hd : 6 ≤ d) (a : Fin d) :
    Function.Injective (digonNodes d a) :=
  nodes_injective (2*d) 2 _ _ (digon_offsets d hd).1 (digon_offsets d hd).2

theorem triangle_nodes_inj (d : ℕ) (hd : 6 ≤ d) (a : ZMod (2*d)) :
    Function.Injective (triangleNodes d a) :=
  nodes_injective (2*d) 3 _ _ (triangle_offsets d hd).1 (triangle_offsets d hd).2

theorem parity_nodes_inj (d : ℕ) (a : Fin 2) :
    Function.Injective (parityNodes d a) := by
  apply nodes_injective
  · intro i j h
    exact Nat.mul_lt_mul_of_pos_left h (by decide)
  · intro j
    exact Nat.mul_lt_mul_of_pos_left j.isLt (by decide)

theorem square_nodes_inj (d s : ℕ) (hs : 0 < s) (h : s < d) (a : ℕ) :
    Function.Injective (squareNodes d s a) :=
  nodes_injective (2*d) 4 _ _ (square_offsets d s hs h).1 (square_offsets d s hs h).2

theorem digon_step (d : ℕ) [NeZero (2*d)] (a : Fin d) (j : Fin 2) :
    digonNodes d a (finRotate 2 j) - digonNodes d a j = (d : ZMod (2*d)) := by
  have hd : (d : ZMod (2*d)) + (d : ZMod (2*d)) = 0 := by
    rw [← Nat.cast_add, show d+d = 2*d by omega,ZMod.natCast_self]
  fin_cases j
  · change ((a.val : ZMod (2*d)) + d) - (a.val + (0 : ℕ)) = d
    push_cast
    ring
  · change ((a.val : ZMod (2*d)) + (0 : ℕ)) - (a.val + d) = d
    push_cast
    linear_combination -hd

theorem triangle_step_first (d : ℕ) (a : ZMod (2*d)) :
    triangleNodes d a (finRotate 3 0) - triangleNodes d a 0 = 1 := by
  change (a+(1 : ℕ)) - (a+(0 : ℕ)) = 1
  push_cast
  ring

theorem triangle_step_second (d : ℕ) (hd : 6 ≤ d) (a : ZMod (2*d)) :
    triangleNodes d a (finRotate 3 1) - triangleNodes d a 1 = ((d-2 : ℕ) : ZMod (2*d)) := by
  change (a+((d-1 : ℕ) : ZMod (2*d))) - (a+(1 : ℕ)) = ((d-2 : ℕ) : ZMod (2*d))
  rw [show d-1 = (d-2)+1 by omega,Nat.cast_add]
  push_cast
  ring

theorem triangle_step_third (d : ℕ) (hd : 6 ≤ d) [NeZero (2*d)] (a : ZMod (2*d)) :
    triangleNodes d a (finRotate 3 2) - triangleNodes d a 2 = ((d+1 : ℕ) : ZMod (2*d)) := by
  have hh : (((d-1 : ℕ)+(d+1) : ℕ) : ZMod (2*d)) = 0 := by
    rw [show d-1+(d+1) = 2*d by omega,ZMod.natCast_self]
  rw [Nat.cast_add] at hh
  change (a+(0 : ℕ)) - (a+((d-1 : ℕ) : ZMod (2*d))) = ((d+1 : ℕ) : ZMod (2*d))
  rw [Nat.cast_zero]
  linear_combination -hh

theorem digon_arcs (d : ℕ) (hd : 6 ≤ d) [NeZero (2*d)] (a : Fin d) (j : Fin 2) :
    arc d (digonNodes d a j) (digonNodes d a (finRotate 2 j)) :=
  arc_of_offset d hd (offset_d d) (digon_step d a j)

theorem triangle_arcs (d : ℕ) (hd : 6 ≤ d) [NeZero (2*d)] (a : ZMod (2*d)) (j : Fin 3) :
    arc d (triangleNodes d a j) (triangleNodes d a (finRotate 3 j)) := by
  fin_cases j
  · apply arc_of_offset d hd (offset_in_interval d 1 (by decide) (by omega))
    change triangleNodes d a (finRotate 3 0) - triangleNodes d a 0 = _
    simpa only [Nat.cast_one] using triangle_step_first d a
  · exact arc_of_offset d hd (offset_in_interval d (d-2) (by omega) le_rfl) (triangle_step_second d hd a)
  · exact arc_of_offset d hd (offset_d_add d) (triangle_step_third d hd a)

theorem parity_step (d : ℕ) (a : Fin 2) (j : Fin d) :
    parityNodes d a (finRotate d j) - parityNodes d a j = (2 : ZMod (2*d)) := by
  let _ := j.neZero
  have hj := j.isLt
  have hRot : (finRotate d j).val = (j.val+1)%d := by
    rw [finRotate_apply,Fin.add_def]
    change (j.val + 1 % d) % d = (j.val+1)%d
    exact Nat.add_mod_mod _ _ _
  change ((a.val : ZMod (2*d)) + ((2*(finRotate d j).val : ℕ) : ZMod (2*d))) -
    (a.val + ((2*j.val : ℕ) : ZMod (2*d))) = (2 : ZMod (2*d))
  rw [hRot]
  by_cases h : j.val+1 < d
  · rw [Nat.mod_eq_of_lt h]
    push_cast
    ring
  · have hEq : j.val+1 = d := by omega
    have hZero : ((2*(j.val+1) : ℕ) : ZMod (2*d)) = 0 := by rw [hEq,ZMod.natCast_self]
    rw [hEq,Nat.mod_self]
    push_cast at hZero ⊢
    linear_combination -hZero

def squareStep (d s : ℕ) (j : Fin 4) : ℕ :=
  ![s,d-s,s,d-s] j

theorem square_step (d s : ℕ) (hs : s ≤ d) (a : ℕ) (j : Fin 4) :
    squareNodes d s a (finRotate 4 j) - squareNodes d s a j =
      (squareStep d s j : ZMod (2*d)) := by
  have hMod : (d : ZMod (2*d)) + (d : ZMod (2*d)) = 0 := by
    rw [← Nat.cast_add,show d+d = 2*d by omega,ZMod.natCast_self]
  fin_cases j
  · change ((a : ZMod (2*d)) + s) - (a + (0 : ℕ)) = s
    push_cast
    ring
  · change ((a : ZMod (2*d)) + d) - (a + s) = ((d-s : ℕ) : ZMod (2*d))
    rw [Nat.cast_sub hs]
    ring
  · change ((a : ZMod (2*d)) + ((d+s : ℕ) : ZMod (2*d))) - (a + d) = s
    rw [Nat.cast_add]
    ring
  · change ((a : ZMod (2*d)) + (0 : ℕ)) -
      (a + ((d+s : ℕ) : ZMod (2*d))) = ((d-s : ℕ) : ZMod (2*d))
    rw [Nat.cast_sub hs,Nat.cast_add,Nat.cast_zero]
    linear_combination -hMod

theorem parity_arcs (d : ℕ) (hd : 6 ≤ d) (a : Fin 2) (j : Fin d) :
    arc d (parityNodes d a j) (parityNodes d a (finRotate d j)) := by
  apply arc_of_offset d hd (offset_in_interval d 2 (by decide) (by omega))
  simpa only [Nat.cast_ofNat] using parity_step d a j

theorem square_arcs (d s : ℕ) (hd : 6 ≤ d) (hs : 3 ≤ s) (ht : s ≤ d-3)
    (a : ℕ) (j : Fin 4) : arc d (squareNodes d s a j) (squareNodes d s a (finRotate 4 j)) := by
  apply arc_of_offset d hd _ (square_step d s (by omega) a j)
  apply offset_in_interval
  · fin_cases j <;> simp [squareStep] <;> omega
  · fin_cases j <;> simp [squareStep] <;> omega

end EvenOrder
end DirectedPacking
