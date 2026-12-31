import Mathlib.Tactic

namespace DirectedPacking.TwentyOneSixDigons

theorem outgoing_cut_capacity {V : Type*} [DecidableEq V]
    (root a b : V) (outNeighbors : Finset V) (incoming outgoing : Finset (V × V))
    (hIn : outNeighbors.image (fun v => (root, v)) ⊆ incoming)
    (hOut : outgoing ⊆ {(a, b)})
    (hBalance : incoming.card = outgoing.card) :
    outNeighbors.card ≤ 1 := by
  have injectivePair : Function.Injective (fun v : V => (root, v)) := by
    intro v w hvw
    exact congrArg Prod.snd hvw
  have hi := Finset.card_le_card hIn
  have ho := Finset.card_le_card hOut
  rw [Finset.card_image_of_injective _ injectivePair] at hi
  rw [Finset.card_singleton] at ho
  omega

def shortLength (arcs : ℕ) : ℕ :=
  if 89 ≤ arcs then 5
  else if 72 ≤ arcs then 6
  else if 66 ≤ arcs then 7
  else (291 * 21 - 38 * arcs) / 253

def lower (arcs : ℕ) : ℕ → ℕ
  | 0 => arcs
  | k + 1 => lower arcs k - shortLength (lower arcs k)

theorem deletion_schedule :
    lower 114 11 = 44 ∧ (∀ step < 11, lower 114 step ≥ 59) ∧ 6 + 11 + 4 = 21 := by
  decide

end DirectedPacking.TwentyOneSixDigons

#print axioms DirectedPacking.TwentyOneSixDigons.outgoing_cut_capacity
#print axioms DirectedPacking.TwentyOneSixDigons.deletion_schedule
