import Mathlib.Tactic

namespace DirectedPacking.SixDigonsFinal

theorem equality_case (g p m c external : ℕ)
    (hg : g = 11) (hp : p = 10) (hm : 76 ≤ m)
    (hCross : 236*c ≤ 375*p) (hExternal : external + c ≤ 5*p)
    (hCount : m = g + external + 2*c) :
    m = 76 ∧ c = 15 ∧ external + c = 5*p := by omega

theorem impossible_neighbor_sets {V : Type} [DecidableEq V]
    (outside successors predecessors : Finset V) (u v : V)
    (hcard : outside.card = 10) (hu : u ∈ outside) (hv : v ∈ outside)
    (hne : u ≠ v)
    (hS : successors.card = 5) (hT : predecessors.card = 5)
    (hSubS : successors ⊆ outside) (hSubT : predecessors ⊆ outside)
    (huS : u ∉ successors) (hvS : v ∉ successors)
    (huT : u ∉ predecessors) (hvT : v ∉ predecessors)
    (hDisjoint : Disjoint successors predecessors) : False := by
  have hu' : u ∉ successors ∪ predecessors := by simp [huS, huT]
  have hv' : v ∉ insert u (successors ∪ predecessors) := by simp [hne.symm, hvS, hvT]
  have hSub : insert v (insert u (successors ∪ predecessors)) ⊆ outside := by
    exact Finset.insert_subset hv (Finset.insert_subset hu (Finset.union_subset hSubS hSubT))
  have h := Finset.card_le_card hSub
  rw [Finset.card_insert_of_notMem hv', Finset.card_insert_of_notMem hu',
      Finset.card_union_of_disjoint hDisjoint] at h
  omega

def length_bound (n m : ℕ) : ℕ :=
  let general := (1555*n - 236*m)/1319
  let h := if n+33 ≤ m then min general (n-9) else general
  let h := if n+38 ≤ m then min h (n-10) else h
  let h := if n+27 ≤ m then min h (n-8) else h
  if n = 21 ∧ 76 ≤ m then min h 10 else h

def residual (n : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | k+1, m => let prior := residual n k m; prior - length_bound n prior

theorem schedules :
    residual 21 5 (5*21-12) = 43 ∧ residual 22 5 (5*22-12) = 45 := by decide

private def independentLength (n m : ℕ) : ℕ :=
  let general := (1555*n - 236*m)/1319
  let exterior := if n+33 ≤ m then min general (n-9) else general
  if n = 21 ∧ 93 ≤ m then min exterior 7
  else if n = 22 ∧ 57 ≤ m then min exterior 12
  else exterior

private def independentResidual (n : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | k+1, m => let prior := independentResidual n k m; prior - independentLength n prior

theorem independent_schedules :
    independentResidual 21 5 (5*21-12) = 43 ∧
    independentResidual 22 5 (5*22-12) = 46 := by decide

end DirectedPacking.SixDigonsFinal

#print axioms DirectedPacking.SixDigonsFinal.equality_case
#print axioms DirectedPacking.SixDigonsFinal.impossible_neighbor_sets
#print axioms DirectedPacking.SixDigonsFinal.schedules
#print axioms DirectedPacking.SixDigonsFinal.independent_schedules
