import EvenTwoRemoval
import TargetCycles
import Mathlib.Algebra.BigOperators.Intervals

namespace DirectedPacking
namespace EvenOrder

open Finset

private def weight {n : ℕ} (a : ZMod n × ZMod n) : ℕ := (a.2 - a.1).val

private theorem cycle_weight_multiple {n k : ℕ} [NeZero n] (c : Fin k → ZMod n) :
    n ∣ ∑ j : Fin k, weight (c j,c (finRotate k j)) := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_sum]
  simp only [weight,ZMod.natCast_zmod_val,Finset.sum_sub_distrib]
  rw [Equiv.sum_comp (finRotate k) c,sub_self]

private theorem cycle_weight_lower (d k : ℕ) [NeZero (2*d)] (c : Fin k → ZMod (2*d))
    (hd : 6 ≤ d) (hk : 0 < k) (hArc : ∀ j, arc d (c j) (c (finRotate k j))) :
    2*d ≤ ∑ j : Fin k, weight (c j,c (finRotate k j)) := by
  apply Nat.le_of_dvd _ (cycle_weight_multiple c)
  have hp (j : Fin k) : 0 < weight (c j,c (finRotate k j)) := by
    have h := hArc j
    unfold arc offsets at h
    simp only [mem_union,mem_Icc,mem_insert,mem_singleton] at h
    change 0 < (c (finRotate k j) - c j).val
    omega
  exact lt_of_lt_of_le (hp ⟨0,hk⟩) (single_le_sum (f := fun j => weight (c j,c (finRotate k j)))
    (fun _ _ => Nat.zero_le _) (mem_univ (⟨0,hk⟩ : Fin k)))

private theorem sum_offsets (d : ℕ) (hd : 6 ≤ d) : (∑ r ∈ offsets d, r) = (d+1).choose 2 + 2 := by
  let R : Finset ℕ := Icc 1 (d-2) ∪ {d}
  have hJ : offsets d = insert (d+1) R := by
    ext x
    simp only [offsets,R,mem_union,mem_Icc,mem_insert,mem_singleton]
    omega
  have hRange : insert 0 (insert (d-1) R) = range (d+1) := by
    ext x
    simp only [R,mem_union,mem_Icc,mem_insert,mem_singleton,mem_range]
    omega
  have hPlus : d+1 ∉ R := by
    simp only [R,mem_union,mem_Icc,mem_singleton]
    omega
  have hMinus : d-1 ∉ R := by
    simp only [R,mem_union,mem_Icc,mem_singleton]
    omega
  have hZero : 0 ∉ insert (d-1) R := by
    simp only [R,mem_union,mem_Icc,mem_insert,mem_singleton]
    omega
  have he := sum_range_id (d+1)
  rw [← hRange,sum_insert hZero,sum_insert hMinus,zero_add,← Nat.choose_two_right] at he
  rw [hJ,sum_insert hPlus]
  omega

private theorem all_arc_weight (d : ℕ) (hd : 6 ≤ d) [NeZero (2*d)] :
    (∑ a ∈ ((univ : Finset (ZMod (2*d) × ZMod (2*d))).filter (fun a => arc d a.1 a.2)), weight a) =
    (2*d)*((d+1).choose 2+2) := by
  let g (x : ZMod (2*d)) (r : ℕ) : ZMod (2*d) × ZMod (2*d) := (x,x+r)
  let edgeSet := (univ : Finset (ZMod (2*d) × ZMod (2*d))).filter (fun a => arc d a.1 a.2)
  let indexes := (univ : Finset (ZMod (2*d))) ×ˢ offsets d
  have hVal (x : ZMod (2*d)) (r : ℕ) (hr : r ∈ offsets d) : weight (g x r) = r := by
    unfold weight g
    rw [add_sub_cancel_left,ZMod.val_natCast_of_lt (lt_modulus d hd hr)]
  have hImage : indexes.image (fun p => g p.1 p.2) = edgeSet := by
    ext a
    rcases a with ⟨x,y⟩
    simp only [indexes,edgeSet,mem_image,mem_product,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨⟨z,r⟩,hr,h⟩
      have hh := hVal z r hr
      change weight (x,y) ∈ offsets d
      change g z r = (x,y) at h
      rw [← h]
      rw [hh]
      exact hr
    · intro h
      refine ⟨(x,(y-x).val),h,?_⟩
      change (x,x+((y-x).val : ZMod (2*d))) = (x,y)
      rw [ZMod.natCast_zmod_val]
      congr 1
      ring
  have hInj : Set.InjOn (fun p : ZMod (2*d) × ℕ => g p.1 p.2) indexes := by
    intro a ha b hb he
    change g a.1 a.2 = g b.1 b.2 at he
    apply Prod.ext
    · exact congrArg (fun p : ZMod (2*d) × ZMod (2*d) => p.1) he
    · have ha' := (mem_product.mp (show a ∈ indexes from ha)).2
      have hb' := (mem_product.mp (show b ∈ indexes from hb)).2
      rw [← hVal a.1 a.2 ha',← hVal b.1 b.2 hb',he]
  change (∑ a ∈ edgeSet, weight a) = _
  rw [← hImage,sum_image hInj]
  calc
    (∑ p ∈ indexes, weight (g p.1 p.2)) = ∑ p ∈ indexes, p.2 :=
      sum_congr rfl (fun p hp => hVal p.1 p.2 (mem_product.mp hp).2)
    _ = _ := by
      rw [show indexes = (univ : Finset (ZMod (2*d))) ×ˢ offsets d from rfl, sum_product]
      change (∑ _ : ZMod (2*d), ∑ r ∈ offsets d, r) = _
      rw [sum_offsets d hd,sum_const,card_univ,ZMod.card,Nat.nsmul_eq_mul]

/-- Every packing in the even-order obstruction family has at most
two cycles more than the conjectured lower bound. -/
theorem even_circulant_packing_upper (d r : ℕ) (hd : 6 ≤ d) [NeZero (2*d)]
    (h : PacksDirectedCycles (arc d) r) : r ≤ (d+1).choose 2+2 := by
  classical
  obtain ⟨m,c,hC,hDis⟩ := h
  let I := Σ i : Fin r, Fin (m i)
  let edge (p : I) : ZMod (2*d) × ZMod (2*d) := (c p.1 p.2,c p.1 (finRotate (m p.1) p.2))
  have hInj : Function.Injective edge := by
    intro a b he
    by_cases heq : a.1 = b.1
    · rcases a with ⟨i,j⟩
      rcases b with ⟨i',j'⟩
      change i = i' at heq
      subst i'
      have hj : j = j' := (hC i).2.1 (congrArg Prod.fst he)
      subst j'
      rfl
    · apply False.elim
      exact Set.disjoint_left.mp (hDis a.1 b.1 heq) ⟨a.2,rfl⟩ ⟨b.2,he.symm⟩
  have hSub : (univ : Finset I).image edge ⊆
      (univ.filter (fun a : ZMod (2*d) × ZMod (2*d) => arc d a.1 a.2)) := by
    intro a ha
    obtain ⟨p,_,rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨mem_univ _,(hC p.1).2.2 p.2⟩
  have hUpper := sum_le_sum_of_subset_of_nonneg (f := weight) hSub (fun _ _ _ => Nat.zero_le _)
  rw [sum_image hInj.injOn,all_arc_weight d hd,Fintype.sum_sigma] at hUpper
  have hLower : (∑ _i : Fin r, 2*d) ≤ ∑ i : Fin r, ∑ j : Fin (m i), weight (edge ⟨i,j⟩) :=
    sum_le_sum (fun i _ => cycle_weight_lower d (m i) (c i) hd (hC i).1 (hC i).2.2)
  have hBound := hLower.trans hUpper
  rw [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,mul_comm r (2*d)] at hBound
  exact Nat.le_of_mul_le_mul_left hBound (by omega)

end EvenOrder
end DirectedPacking

#print axioms DirectedPacking.EvenOrder.even_circulant_packing_upper
