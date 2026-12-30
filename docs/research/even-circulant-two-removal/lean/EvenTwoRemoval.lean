import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

namespace DirectedPacking
namespace EvenOrder

open Finset

private def offsets (d : ℕ) : Finset ℕ :=
  Icc 1 (d-2) ∪ {d,d+1}

/-- The even-order circulant with offsets 1 through d-2, d, and d+1. -/
def arc (d : ℕ) (x y : ZMod (2*d)) : Prop := (y-x).val ∈ offsets d

instance (d : ℕ) : DecidableRel (arc d) :=
  fun x y => inferInstanceAs (Decidable ((y-x).val ∈ offsets d))

private theorem offsets_card (d : ℕ) (hd : 6 ≤ d) : (offsets d).card = d := by
  have hDis : Disjoint (Icc 1 (d-2)) ({d,d+1} : Finset ℕ) := by
    rw [disjoint_left]
    intro a h1 h2
    simp only [mem_Icc] at h1
    simp only [mem_insert,mem_singleton] at h2
    omega
  unfold offsets
  rw [card_union_of_disjoint hDis, Nat.card_Icc, card_insert_of_notMem, card_singleton]
  · omega
  · simp

private theorem lt_modulus (d : ℕ) (hd : 6 ≤ d) {s : ℕ} (hs : s ∈ offsets d) : s < 2*d := by
  simp only [offsets,mem_union,mem_Icc,mem_insert,mem_singleton] at hs
  omega

private theorem shift_count (d : ℕ) (hd : 6 ≤ d) [NeZero (2*d)]
    (e : ZMod (2*d) ≃ ZMod (2*d)) :
    ((univ : Finset (ZMod (2*d))).filter (fun y => (e y).val ∈ offsets d)).card = d := by
  let p (s : ℕ) := e.symm (s : ZMod (2*d))
  have hImg : (offsets d).image p = univ.filter (fun y => (e y).val ∈ offsets d) := by
    ext y
    simp only [mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨s,hs,rfl⟩
      simpa only [p,e.apply_symm_apply,ZMod.val_natCast_of_lt (lt_modulus d hd hs)] using hs
    · intro hy
      exact ⟨(e y).val,hy,by rw [show p (e y).val = e.symm ((e y).val : ZMod (2*d)) from rfl,
        ZMod.natCast_zmod_val,e.symm_apply_apply]⟩
  rw [← hImg,card_image_of_injOn,offsets_card d hd]
  intro x hx y hy he
  have he' := congrArg ZMod.val (e.symm.injective he)
  exact (ZMod.val_natCast_of_lt (lt_modulus d hd hx)).symm.trans
    (he'.trans (ZMod.val_natCast_of_lt (lt_modulus d hd hy)))

theorem circulant_regular (d : ℕ) (hd : 6 ≤ d) [NeZero (2*d)] :
    (∀ x, ¬ arc d x x) ∧
    (∀ x, ((univ : Finset (ZMod (2*d))).filter (arc d x)).card = d) ∧
    (∀ x, ((univ : Finset (ZMod (2*d))).filter (fun y => arc d y x)).card = d) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have h : (x-x).val ∈ offsets d := hx
    rw [sub_self,ZMod.val_zero] at h
    simp only [offsets,mem_union,mem_Icc,mem_insert,mem_singleton] at h
    omega
  · intro x
    let e : ZMod (2*d) ≃ ZMod (2*d) :=
      ⟨fun y => y-x,fun b => b+x,fun y => sub_add_cancel y x,fun b => add_sub_cancel_right b x⟩
    exact shift_count d hd e
  · intro x
    let e : ZMod (2*d) ≃ ZMod (2*d) :=
      ⟨fun y => x-y,fun b => x-b,fun y => sub_sub_cancel x y,fun b => sub_sub_cancel x b⟩
    exact shift_count d hd e

private def missing (d r : ℕ) : Prop := r = d-1 ∨ (d+2 ≤ r ∧ r < 2*d)

private theorem small_difference (d b : ℕ) (hd : 6 ≤ d) (hb1 : 0 < b) (hb2 : b ≤ d) :
    ∃ u w, missing d u ∧ missing d w ∧ u = w+b := by
  by_cases hb : b ≤ d-3
  · exact ⟨d+2+b,d+2,Or.inr ⟨by omega,by omega⟩,Or.inr ⟨by omega,by omega⟩,rfl⟩
  · exact ⟨d-1+b,d-1,Or.inr ⟨by omega,by omega⟩,Or.inl rfl,rfl⟩

private theorem missing_cast (d r : ℕ) (hd : 6 ≤ d) (hr : missing d r) [NeZero (2*d)] :
    (r : ZMod (2*d)) ≠ 0 ∧ (r : ZMod (2*d)).val ∉ offsets d := by
  have hlt : r < 2*d := by rcases hr with h | h <;> omega
  have hp : r ≠ 0 := by rcases hr with h | h <;> omega
  have hv := ZMod.val_natCast_of_lt hlt
  refine ⟨fun he => hp (by rw [← hv,he,ZMod.val_zero]),?_⟩
  rw [hv]
  simp only [offsets,mem_union,mem_Icc,mem_insert,mem_singleton]
  rcases hr with h | h <;> omega

private theorem missing_difference (d : ℕ) (hd : 6 ≤ d) [NeZero (2*d)]
    (z : ZMod (2*d)) (hz : z ≠ 0) :
    ∃ u w : ℕ, missing d u ∧ missing d w ∧ (u : ZMod (2*d)) - w = z := by
  have hp : 0 < z.val := by
    by_contra! hn
    have h0 : z.val = 0 := by omega
    apply hz
    rw [← ZMod.natCast_zmod_val z, h0, Nat.cast_zero]
  have hlt : z.val < 2*d := ZMod.val_lt z
  by_cases hb : z.val ≤ d
  · obtain ⟨u,w,hu,hw,hsub⟩ := small_difference d z.val hd hp hb
    refine ⟨u,w,hu,hw,?_⟩
    rw [hsub,Nat.cast_add,ZMod.natCast_zmod_val]
    abel
  · obtain ⟨u,w,hu,hw,hsub⟩ := small_difference d (2*d-z.val) hd (by omega) (by omega)
    refine ⟨w,u,hw,hu,?_⟩
    have hcast : ((2*d-z.val : ℕ) : ZMod (2*d)) = -z := by
      rw [Nat.cast_sub (by omega),ZMod.natCast_self,ZMod.natCast_zmod_val,zero_sub]
    rw [hsub,Nat.cast_add,hcast]
    abel

/-- Deleting any two vertices leaves a vertex with no incoming arc
from either of the removed vertices. -/
theorem two_deletion_leaves_full_indegree (d : ℕ) (hd : 6 ≤ d) [NeZero (2*d)]
    (x y : ZMod (2*d)) (hxy : x ≠ y) :
    ∃ b, b ≠ x ∧ b ≠ y ∧ ¬ arc d x b ∧ ¬ arc d y b := by
  obtain ⟨u,w,hu,hw,he⟩ := missing_difference d hd (y-x) (fun h => hxy (sub_eq_zero.mp h).symm)
  obtain ⟨huNe,huMiss⟩ := missing_cast d u hd hu
  obtain ⟨hwNe,hwMiss⟩ := missing_cast d w hd hw
  let b : ZMod (2*d) := x + u
  have hx : b-x = u := by dsimp [b]; abel
  have hy : b-y = w := by
    have h := congrArg (fun t : ZMod (2*d) => t + (w : ZMod (2*d)) + x) he
    ring_nf at h ⊢
    dsimp [b]
    linear_combination h
  refine ⟨b,fun h => huNe ?_,fun h => hwNe ?_,?_,?_⟩
  · rw [← hx,h,sub_self]
  · rw [← hy,h,sub_self]
  · change (b-x).val ∉ offsets d
    rwa [hx]
  · change (b-y).val ∉ offsets d
    rwa [hy]

/-- If a relation keeps every original arc between surviving vertices,
one survivor still has indegree at least d after the two deletions. -/
theorem no_two_deletion_degree_drop (d : ℕ) (hd : 6 ≤ d) [NeZero (2*d)]
    (x y : ZMod (2*d)) (hxy : x ≠ y) (B : ZMod (2*d) → ZMod (2*d) → Prop)
    [DecidableRel B]
    (hKeep : ∀ a b, a ≠ x → a ≠ y → b ≠ x → b ≠ y → arc d a b → B a b) :
    ∃ b, b ≠ x ∧ b ≠ y ∧ d ≤
      ((univ : Finset (ZMod (2*d))).filter (fun a => a ≠ x ∧ a ≠ y ∧ B a b)).card := by
  obtain ⟨b,hbx,hby,hx,hy⟩ := two_deletion_leaves_full_indegree d hd x y hxy
  have hSub : (univ.filter (fun a : ZMod (2*d) => arc d a b)) ⊆
      univ.filter (fun a : ZMod (2*d) => a ≠ x ∧ a ≠ y ∧ B a b) := by
    intro a ha
    have hab := (mem_filter.mp ha).2
    have hax : a ≠ x := fun h => hx (h ▸ hab)
    have hay : a ≠ y := fun h => hy (h ▸ hab)
    exact mem_filter.mpr ⟨mem_univ _,hax,hay,hKeep a b hax hay hbx hby hab⟩
  have hLower := card_le_card hSub
  rw [(circulant_regular d hd).2.2 b] at hLower
  exact ⟨b,hbx,hby,hLower⟩

end EvenOrder
end DirectedPacking

#print axioms DirectedPacking.EvenOrder.circulant_regular
#print axioms DirectedPacking.EvenOrder.two_deletion_leaves_full_indegree
#print axioms DirectedPacking.EvenOrder.no_two_deletion_degree_drop
