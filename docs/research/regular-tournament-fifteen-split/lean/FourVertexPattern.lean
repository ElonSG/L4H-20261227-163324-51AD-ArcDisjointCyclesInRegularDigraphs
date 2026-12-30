import SplitSixCounts

namespace DirectedPacking
namespace DegreeSeven

open Finset

private def directedFour (e : Fin 6 → Bool) (i j : Fin 4) : Bool :=
  if i < j then
    if i = 0 then e ⟨j.val-1,by omega⟩
    else if i = 1 then e ⟨j.val+1,by omega⟩
    else e 5
  else if j < i then
    !(if j = 0 then e ⟨i.val-1,by omega⟩
      else if j = 1 then e ⟨i.val+1,by omega⟩ else e 5)
  else false

private def outFour (e : Fin 6 → Bool) (i : Fin 4) : ℕ :=
  (univ.filter fun j : Fin 4 => directedFour e i j = true).card

private theorem match_four_bits : ∀ e : Fin 6 → Bool,
    (∀ i : Fin 4, outFour e i ≤ 2) →
    ∃ x y z k : Fin 4, x ≠ y ∧ x ≠ z ∧ x ≠ k ∧ y ≠ z ∧ y ≠ k ∧ z ≠ k ∧
      directedFour e x y = true ∧ directedFour e y z = true ∧
      directedFour e z x = true ∧ directedFour e x k = true ∧ outFour e k ≤ 1 := by
  decide +kernel

private def fourBits {V : Type} {A : V → V → Prop} [DecidableRel A] (p : Fin 4 → V) :
    Fin 6 → Bool :=
  ![decide (A (p 0) (p 1)),decide (A (p 0) (p 2)),decide (A (p 0) (p 3)),
    decide (A (p 1) (p 2)),decide (A (p 1) (p 3)),decide (A (p 2) (p 3))]

/-- For a four-vertex tournament with no three-outgoing vertex, a
directed triangle can be entered at a vertex whose second outgoing
neighbor has at most one outgoing arc inside the four-vertex set. -/
theorem triangle_with_low_extra_neighbor {V : Type} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) [DecidableRel A] (hA : IsTournament A) (S : Finset V)
    (hS : S.card = 4) (hD : ∀ a ∈ S, (S.filter (A a)).card ≤ 2) :
    ∃ x y z k : V, x ∈ S ∧ y ∈ S ∧ z ∈ S ∧ k ∈ S ∧
      x ≠ y ∧ x ≠ z ∧ x ≠ k ∧ y ≠ z ∧ y ≠ k ∧ z ≠ k ∧
      A x y ∧ A y z ∧ A z x ∧ A x k ∧ (S.filter (A k)).card ≤ 1 := by
  classical
  let p := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hS)).symm
  let bits := fourBits (A := A) (fun i => (p i).val)
  have hUp : ∀ i j : Fin 4, i < j → directedFour bits i j = decide (A (p i).val (p j).val) := by
    intro i j hi
    fin_cases i <;> fin_cases j <;> simp_all [directedFour, bits,fourBits]
  have hSwap : ∀ i j : Fin 4, i < j → directedFour bits j i = !directedFour bits i j := by
    intro i j hi
    simp [directedFour,hi,not_lt_of_ge hi.le]
  have hEquiv (i j : Fin 4) : directedFour bits i j = true ↔ A (p i).val (p j).val := by
    rcases lt_trichotomy i j with h | rfl | h
    · rw [hUp i j h, decide_eq_true_eq]
    · simp [directedFour, hA.irrefl]
    · rw [hSwap j i h,hUp j i h]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      exact hA.opposite _ _ (fun hh => h.ne (p.injective (Subtype.ext hh)))
  have hOut (i : Fin 4) : outFour bits i = (S.filter (A (p i).val)).card := by
    have he : ((univ.filter fun j : Fin 4 => directedFour bits i j = true).image (fun j => (p j).val)) =
        S.filter (A (p i).val) := by
      ext a
      simp only [mem_image,mem_filter,mem_univ,true_and,hEquiv]
      constructor
      · rintro ⟨j,hj,rfl⟩
        exact ⟨(p j).property,hj⟩
      · rintro ⟨ha,hA⟩
        refine ⟨p.symm ⟨a,ha⟩,?_,?_⟩
        · rw [p.apply_symm_apply]
          exact hA
        · rw [p.apply_symm_apply]
    have hi : Function.Injective (fun j : Fin 4 => (p j).val) := Subtype.val_injective.comp p.injective
    rw [← he, card_image_of_injective _ hi]
    rfl
  obtain ⟨x,y,z,k,hxy,hxz,hxk,hyz,hyk,hzk,h1,h2,h3,h4,hLow⟩ :=
    match_four_bits bits (fun i => (hOut i).trans_le (hD _ (p i).property))
  have hp : Function.Injective (fun i : Fin 4 => (p i).val) := Subtype.val_injective.comp p.injective
  exact ⟨(p x).val,(p y).val,(p z).val,(p k).val,
    (p x).property,(p y).property,(p z).property,(p k).property,
    fun he => hxy (hp he),fun he => hxz (hp he),fun he => hxk (hp he),
    fun he => hyz (hp he),fun he => hyk (hp he),fun he => hzk (hp he),
    (hEquiv _ _).mp h1,(hEquiv _ _).mp h2,(hEquiv _ _).mp h3,(hEquiv _ _).mp h4,
    (hOut k).symm.trans_le hLow⟩

end DegreeSeven
end DirectedPacking

#print axioms DirectedPacking.DegreeSeven.triangle_with_low_extra_neighbor
