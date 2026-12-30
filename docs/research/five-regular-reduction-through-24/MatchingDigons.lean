import Mathlib.Tactic
import TargetCycles

namespace DirectedPacking.MatchingDigons

private def length (i : Fin 4) : ℕ := if i = 0 then 2 else 4

private def digonVertices {V : Type} (p : Bool → V) (j : Fin 2) : V :=
  if j.val = 0 then p false else p true

private def fourVertices {V : Type} (p x : Bool → V) (j : Fin 4) : V :=
  if j.val = 0 then p false
  else if j.val = 1 then x false
  else if j.val = 2 then p true
  else x true

private def vertices {V : Type} (p : Bool → V) (x : Bool → Fin 3 → V) :
    (t : Fin 4) → Fin (length t) → V :=
  Fin.cases (motive := fun t => Fin (length t) → V)
    (digonVertices p) (fun k => fourVertices p (fun side => x side k))

private lemma length_zero : length 0 = 2 := rfl

private lemma length_succ (t : Fin 3) : length t.succ = 4 := by
  simp [length]

private lemma vertices_zero {V : Type} (p : Bool → V) (x : Bool → Fin 3 → V) :
    vertices p x 0 = digonVertices p := rfl

private lemma vertices_succ {V : Type} (p : Bool → V) (x : Bool → Fin 3 → V) (t : Fin 3) :
    vertices p x t.succ = fourVertices p (fun side => x side t) := rfl

private lemma cycle_vertices
    (t : Fin 4) :
    (0 < length t) := by
  induction t using Fin.cases with
  | zero => rw [length_zero]; decide
  | succ t => rw [length_succ]; decide

private lemma vertex_injective {V : Type} (p : Bool → V) (x : Bool → Fin 3 → V)
    (hEndpoint : p false ≠ p true) (hOutside : ∀ s t i, p s ≠ x t i)
    (hSides : ∀ i, x false i ≠ x true i) (t : Fin 4) :
    Function.Injective (vertices p x t) := by
  have hEndpoint' := Ne.symm hEndpoint
  have hOutside' (s t : Bool) (i : Fin 3) := Ne.symm (hOutside s t i)
  have hSides' (i : Fin 3) := Ne.symm (hSides i)
  induction t using Fin.cases with
  | zero =>
    rw [vertices_zero]
    intro i j h
    fin_cases i <;> fin_cases j <;> dsimp [digonVertices] at h <;> first | rfl | contradiction
  | succ t =>
    rw [vertices_succ]
    intro i j h
    fin_cases i <;> fin_cases j <;> dsimp [fourVertices] at h <;>
      first | rfl | contradiction | exact (hOutside _ _ _ h).elim | exact (hOutside' _ _ _ h).elim | exact (hSides _ h).elim | exact (hSides' _ h).elim

private lemma arc_in_cycle {V : Type} (A : V → V → Prop)
    (p : Bool → V) (x : Bool → Fin 3 → V)
    (hDigon : ∀ s, A (p s) (p (!s))) (hInto : ∀ s i, A (p s) (x s i))
    (hOut : ∀ s i, A (x s i) (p (!s))) (t : Fin 4) (j : Fin (length t)) :
    A (vertices p x t j) (vertices p x t (finRotate (length t) j)) := by
  revert j
  induction t using Fin.cases with
  | zero =>
    change ∀ j : Fin 2, A (digonVertices p j) (digonVertices p (finRotate 2 j))
    intro j
    fin_cases j
    · exact hDigon false
    · exact hDigon true
  | succ t =>
    change ∀ j : Fin 4, A (fourVertices p (fun s => x s t) j)
      (fourVertices p (fun s => x s t) (finRotate 4 j))
    intro j
    fin_cases j
    · exact hInto false t
    · exact hOut false t
    · exact hInto true t
    · exact hOut true t

theorem pack {V : Type} (A : V → V → Prop) (b : ℕ)
    (p : Fin b → Bool → V) (x : Fin b → Bool → Fin 3 → V)
    (hEndpoint : Function.Injective (fun u : Fin b × Bool => p u.1 u.2))
    (hMiddle : ∀ d s, Function.Injective (x d s))
    (hOutside : ∀ d e s t i, p d s ≠ x e t i)
    (hSides : ∀ d i, x d false i ≠ x d true i)
    (hDigon : ∀ d s, A (p d s) (p d (!s)))
    (hInto : ∀ d s i, A (p d s) (x d s i))
    (hOutOf : ∀ d s i, A (x d s i) (p d (!s))) :
    PacksDirectedCycles A (b * 4) := by
  let decode : Fin (b * 4) ≃ Fin b × Fin 4 := finProdFinEquiv.symm
  have hp (d e : Fin b) (s t : Bool) : p d s = p e t ↔ d = e ∧ s = t :=
    ⟨fun h => Prod.mk.inj (hEndpoint h), fun ⟨rfl, rfl⟩ => rfl⟩
  have hx (d : Fin b) (s : Bool) (i j : Fin 3) : x d s i = x d s j ↔ i = j :=
    ⟨fun h => hMiddle d s h, congrArg (x d s)⟩
  have hOutside' (d e : Fin b) (s t : Bool) (i : Fin 3) : x d s i ≠ p e t :=
    Ne.symm (hOutside e d t s i)
  have hedges (d e : Fin b) (t w : Fin 4) (u : Fin (length t)) (v : Fin (length w))
      (hTail : vertices (p d) (x d) t u = vertices (p e) (x e) w v)
      (hHead : vertices (p d) (x d) t (finRotate _ u) =
        vertices (p e) (x e) w (finRotate _ v)) :
      (d, t) = (e, w) := by
    revert u v hTail hHead
    induction t using Fin.cases <;> induction w using Fin.cases <;>
      simp only [length_zero, vertices_zero, vertices_succ] <;>
      intro u v hTail hHead <;> fin_cases u <;> fin_cases v <;>
      simp only [finRotate_apply, Fin.add_def, length_succ] at hHead <;>
      dsimp [digonVertices, fourVertices] at hTail hHead <;>
      (try norm_num [length_succ] at hHead) <;>
      (try simp [hp, hOutside, hOutside'] at hTail hHead) <;>
      first
      | exact (hOutside d e true false _ hHead).elim
      | exact (hOutside d e false true _ hHead).elim
      | exact (hOutside' d e false true _ hHead).elim
      | exact (hOutside' d e true false _ hHead).elim
      | subst_vars; simp_all
  refine ⟨fun i => length (decode i).2,
    fun i => vertices (p (decode i).1) (x (decode i).1) (decode i).2, ?_, ?_⟩
  · intro i
    let d := (decode i).1
    let t := (decode i).2
    refine ⟨cycle_vertices t, ?_, ?_⟩
    · exact vertex_injective (p d) (x d) (by simp [hp]) (hOutside d d) (hSides d) t
    · exact arc_in_cycle A (p d) (x d) (hDigon d) (hInto d) (hOutOf d) t
  · intro i j hij
    rw [Set.disjoint_left]
    rintro arc ⟨u, hu⟩ ⟨v, hv⟩
    have ⟨hTail, hHead⟩ := Prod.mk.inj (hu.trans hv.symm)
    apply hij
    apply decode.injective
    exact hedges (decode i).1 (decode j).1 (decode i).2 (decode j).2 u v hTail hHead

theorem restrict {V : Type} {A : V → V → Prop} {r k : ℕ}
    (hPack : PacksDirectedCycles A r) (hSize : k ≤ r) : PacksDirectedCycles A k := by
  obtain ⟨m, c, valid, disjoint⟩ := hPack
  let index : Fin k ↪ Fin r := Fin.castLEEmb hSize
  refine ⟨fun i => m (index i), fun i => c (index i), fun i => valid (index i), ?_⟩
  intro i j hij
  exact disjoint (index i) (index j) (fun h => hij (index.injective h))

end DirectedPacking.MatchingDigons

#print axioms DirectedPacking.MatchingDigons.pack
#print axioms DirectedPacking.MatchingDigons.restrict
