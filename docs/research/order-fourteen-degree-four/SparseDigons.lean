import FourRegularSplit
import SplitLiftsPacking

namespace DirectedPacking.Four

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
variable (A : V → V → Prop) [DecidableRel A]

def Ordinary (v : V) : Prop := ∀ w, A v w → ¬ A w v

private theorem uniqueness_at_ordinary {v u : V} {Z : Finset V}
    (hv : Ordinary A v) (hZV : v ∈ Z) (hZU : u ∈ Z)
    (hvZ : Z.erase v ⊆ outNeighbors A v) (huZ : Z.erase u ⊆ outNeighbors A u) :
    v = u := by
  by_contra hn
  exact hv u (mem_filter.mp (hvZ (mem_erase.mpr ⟨fun h => hn h.symm,hZU⟩))).2
    (mem_filter.mp (huZ (mem_erase.mpr ⟨hn,hZV⟩))).2

private theorem count_left_blocks
    (hLoop : ∀ x, ¬ A x x)
    (hBoth : ∀ v, Ordinary A v → LeftBlock A v ∨ LeftBlock (fun a b => A b a) v) :
    let B := {v : V // Ordinary A v ∧ LeftBlock A v}
    let C := {v : V // ¬ Ordinary A v}
    Nat.card B ≤ Nat.card C := by
  classical
  dsimp only
  let B := {v : V // Ordinary A v ∧ LeftBlock A v}
  let C := {v : V // ¬ Ordinary A v}
  let D := {v : V // ¬ Ordinary A v ∨ LeftBlock A v}
  have hChoice (v : B) : ∃ a b : V, a ≠ b ∧ outNeighbors A a = outNeighbors A b ∧
      v.val ∈ outNeighbors A a ∧ (outNeighbors A a).erase v.val ⊆ outNeighbors A v.val :=
    v.property.2
  choose a b hab heq hv hrest using hChoice
  have hA (v : B) : ¬ Ordinary A (a v) ∨ LeftBlock A (a v) := by
    by_cases ha : Ordinary A (a v)
    · exact Or.inr ((hBoth (a v) ha).resolve_right (twin_blocks_reverse A hLoop (hab v) (heq v)))
    · exact Or.inl ha
  have hB (v : B) : ¬ Ordinary A (b v) ∨ LeftBlock A (b v) := by
    by_cases hb : Ordinary A (b v)
    · exact Or.inr ((hBoth (b v) hb).resolve_right (twin_blocks_reverse A hLoop (hab v).symm (heq v).symm))
    · exact Or.inl hb
  let f (p : B × Bool) : D :=
    if p.2 then ⟨a p.1, hA p.1⟩ else ⟨b p.1, hB p.1⟩
  have hChosen (p : B × Bool) : outNeighbors A (f p).val = outNeighbors A (a p.1) := by
    cases h : p.2 <;> simp [f,h,(heq p.1).symm]
  have hInj : Function.Injective f := by
    rintro ⟨v,i⟩ ⟨u,j⟩ he
    have hOutEq : outNeighbors A (a v) = outNeighbors A (a u) :=
      (hChosen (v,i)).symm.trans ((congrArg (outNeighbors A) (congrArg Subtype.val he)).trans
        (hChosen (u,j)))
    have hVU : v = u := by
      apply Subtype.ext
      exact uniqueness_at_ordinary A v.property.1 (hv v) (hOutEq.symm ▸ hv u)
        (hrest v) (hOutEq.symm ▸ hrest u)
    subst u
    cases i <;> cases j
    · rfl
    · exact False.elim (hab v ((congrArg Subtype.val he).symm))
    · exact False.elim (hab v (congrArg Subtype.val he))
    · rfl
  let : Fintype B := Fintype.ofFinite B
  let : Fintype C := Fintype.ofFinite C
  let : Fintype D := Fintype.ofFinite D
  have hUpper : Fintype.card D ≤ Fintype.card C + Fintype.card B := by
    let toSum (v : D) : Sum C B :=
      if h : Ordinary A v.val then .inr ⟨v.val,h,v.property.resolve_left (fun hn => hn h)⟩
      else .inl ⟨v.val,h⟩
    let forget : Sum C B → V
      | .inl v => v.val
      | .inr v => v.val
    have hForget (v : D) : forget (toSum v) = v.val := by
      by_cases h : Ordinary A v.val <;> simp [toSum,forget,h]
    have hInject : Function.Injective toSum := by
      intro a b h
      apply Subtype.ext
      simpa only [hForget] using congrArg forget h
    simpa using Fintype.card_le_of_injective _ hInject
  have hLower := Fintype.card_le_of_injective _ hInj
  rw [Fintype.card_prod, Fintype.card_bool] at hLower
  change Nat.card B ≤ Nat.card C
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  omega

omit [DecidableEq V] in
private theorem count_cases {P Q R : V → Prop}
    (h : ∀ v, P v → Q v ∨ R v) :
    Nat.card {v : V // P v} ≤
      Nat.card {v : V // P v ∧ Q v} + Nat.card {v : V // P v ∧ R v} := by
  classical
  let f (v : {v : V // P v}) : Sum {v : V // P v ∧ Q v} {v : V // P v ∧ R v} :=
    if hQ : Q v.val then .inl ⟨v.val,v.property,hQ⟩
    else .inr ⟨v.val,v.property,(h v.val v.property).resolve_left hQ⟩
  let forget : Sum {v : V // P v ∧ Q v} {v : V // P v ∧ R v} → V
    | .inl a => a.val
    | .inr b => b.val
  have hEq (v : {v : V // P v}) : forget (f v) = v.val := by
    by_cases hQ : Q v.val <;> simp [f,forget,hQ]
  have hInject : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    simpa only [hEq] using congrArg forget he
  simpa only [Nat.card_sum] using Nat.card_le_card_of_injective f hInject

/-- In a loopless four-regular digraph, more than two thirds of the vertices
being disjoint from digons ensures that one of them can be split. -/
theorem exists_ordinary_split
    (hLoop : ∀ v, ¬ A v v)
    (hOut : ∀ a, (outNeighbors A a).card = 4)
    (hIn : ∀ a, (inNeighbors A a).card = 4)
    (hCard : 3 * Nat.card {v : V // ¬ Ordinary A v} < Nat.card V) :
    ∃ v, Ordinary A v ∧ CanSplit A v := by
  classical
  by_contra! h
  let Rev (a b : V) := A b a
  have hr (v : V) : Ordinary Rev v ↔ Ordinary A v := by
    constructor <;> intro ho w h₁ h₂ <;> exact ho w h₂ h₁
  have hBoth (v : V) (ho : Ordinary A v) :
      LeftBlock A v ∨ LeftBlock Rev v := blocked_alternatives A hLoop hOut hIn v (h v ho)
  have hBothRev (v : V) (ho : Ordinary Rev v) :
      LeftBlock Rev v ∨ LeftBlock A v := (hBoth v ((hr v).mp ho)).symm
  have hLeft := count_left_blocks A hLoop hBoth
  have hRight := count_left_blocks Rev hLoop hBothRev
  have hRC : Nat.card {v : V // ¬ Ordinary Rev v} = Nat.card {v : V // ¬ Ordinary A v} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun v => not_congr (hr v)))
  have hRB : Nat.card {v : V // Ordinary Rev v ∧ LeftBlock Rev v} =
      Nat.card {v : V // Ordinary A v ∧ LeftBlock Rev v} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun v => and_congr (hr v) Iff.rfl))
  dsimp only at hLeft hRight
  rw [hRC, hRB] at hRight
  have hOrd := count_cases hBoth
  have hTotal : Nat.card V = Nat.card {v : V // Ordinary A v} +
      Nat.card {v : V // ¬ Ordinary A v} := by
    simpa only [Nat.card_sum] using
      Nat.card_congr (Equiv.sumCompl (Ordinary A)).symm
  omega

/-- The packing statement for fixed order and degree four. -/
def FourRegularPackingBound (order : Nat) : Prop :=
  ∀ (V : Type) [Fintype V] (A : V → V → Prop) [DecidableRel A],
    Fintype.card V = order →
    (∀ v, ¬ A v v) →
    (∀ v, (univ.filter (A v)).card = 4) →
    (∀ v, (univ.filter (fun u => A u v)).card = 4) →
    PacksDirectedCycles A 10

/-- With at most four vertices incident with digons, the fourteen-vertex
degree-four packing bound follows from the thirteen-vertex bound. -/
theorem fourteen_ordinary_split_to_thirteen
    (hThirteen : FourRegularPackingBound 13)
    (hCard : Fintype.card V = 14)
    (hLoop : ∀ v, ¬ A v v)
    (hOut : ∀ v, (outNeighbors A v).card = 4)
    (hIn : ∀ v, (inNeighbors A v).card = 4)
    (hFew : Nat.card {v : V // ¬ Ordinary A v} ≤ 4) :
    PacksDirectedCycles A 10 := by
  classical
  have hOrd := exists_ordinary_split A hLoop hOut hIn (by
    rw [show Nat.card V = 14 from Nat.card_eq_fintype_card.trans hCard]
    omega)
  obtain ⟨x, hOrd, f, hf⟩ := hOrd
  let W := {z : V // z ≠ x}
  have hWC : Fintype.card W = 13 := by
    rw [show Fintype.card W = Fintype.card {z : V // z ≠ x} from rfl,
      Fintype.card_subtype_compl (fun z => z=x), Fintype.card_subtype_eq, hCard]
  apply packing_lifts_of_split A x f
  apply hThirteen W (splitAdj A x f) hWC
  · rintro a (h | ⟨u, hu, hv⟩)
    · exact hLoop a.val h
    · have hIn := (mem_filter.mp u.property).2
      have hOut := (mem_filter.mp (f u).property).2
      rw [hu] at hIn
      rw [hv] at hOut
      exact hOrd a.val hOut hIn
  · exact fun a => (split_out_degree A x (hLoop x) f hf a).trans (hOut a.val)
  · exact fun a => (split_in_degree A x (hLoop x) f hf a).trans (hIn a.val)

end DirectedPacking.Four
#print axioms DirectedPacking.Four.exists_ordinary_split
#print axioms DirectedPacking.Four.fourteen_ordinary_split_to_thirteen
