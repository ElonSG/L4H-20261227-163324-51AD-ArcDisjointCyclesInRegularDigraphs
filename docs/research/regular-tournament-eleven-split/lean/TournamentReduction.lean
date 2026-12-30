import SplitLiftsPacking

namespace DirectedPacking

open Finset

/-- The ten-vertex premise uses the same frozen packing predicate. -/
def TenVertexFiveRegularBound : Prop :=
  ∀ (V : Type) [Fintype V] (A : V → V → Prop) [DecidableRel A],
    Fintype.card V = 10 →
    (∀ x, ¬ A x x) →
    (∀ x, (univ.filter (A x)).card = 5) →
    (∀ x, (univ.filter (fun y => A y x)).card = 5) →
    PacksDirectedCycles A ((5+1).choose 2)

/-- A five-regular tournament on eleven vertices reduces to the ten-vertex
five-regular case without lowering the attainable packing size. -/
theorem eleven_regular_tournament_of_ten
    (hTen : TenVertexFiveRegularBound)
    (V : Type) [Fintype V] [Nonempty V] (A : V → V → Prop) [DecidableRel A]
    (hCard : Fintype.card V = 11)
    (hLoop : ∀ v, ¬ A v v)
    (hOut : ∀ v, (univ.filter (A v)).card = 5)
    (hIn : ∀ v, (univ.filter (fun u => A u v)).card = 5)
    (hTour : ∀ u v, u ≠ v → (¬ A u v ↔ A v u)) :
    PacksDirectedCycles A ((5+1).choose 2) := by
  classical
  have hT : IsTournament A := ⟨hLoop,hTour⟩
  obtain ⟨x,f,hf⟩ := exists_split_vertex A hT hOut hIn
  let W := {z : V // z ≠ x}
  have hWC : Fintype.card W = 10 := by
    rw [show Fintype.card W = Fintype.card {z : V // z ≠ x} from rfl,
      Fintype.card_subtype_compl (fun z => z=x), Fintype.card_subtype_eq, hCard]
  apply packing_lifts_of_split A x f
  apply hTen W (splitAdj A x f) hWC (split_loopless A x hT f)
  · exact fun a => (split_out_degree A x (hLoop x) f hf a).trans (hOut a.val)
  · exact fun a => (split_in_degree A x (hLoop x) f hf a).trans (hIn a.val)

end DirectedPacking

#print axioms DirectedPacking.eleven_regular_tournament_of_ten
