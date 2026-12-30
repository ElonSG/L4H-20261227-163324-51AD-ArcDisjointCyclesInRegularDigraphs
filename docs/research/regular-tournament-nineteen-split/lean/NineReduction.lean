import SplitLiftsPacking
import NineExists

namespace DirectedPacking
namespace DegreeNine

open Finset

/-- The eighteen-vertex premise uses the same frozen packing predicate. -/
def EighteenVertexNineRegularBound : Prop :=
  ∀ (V : Type) [Fintype V] (A : V → V → Prop) [DecidableRel A],
    Fintype.card V = 18 →
    (∀ x, ¬ A x x) →
    (∀ x, (univ.filter (A x)).card = 9) →
    (∀ x, (univ.filter (fun y => A y x)).card = 9) →
    PacksDirectedCycles A ((9+1).choose 2)

/-- A nine-regular tournament on nineteen vertices reduces to the eighteen-vertex
nine-regular case without lowering the attainable packing size. -/
theorem nineteen_regular_tournament_of_eighteen
    (hEighteen : EighteenVertexNineRegularBound)
    (V : Type) [Fintype V] [Nonempty V] (A : V → V → Prop) [DecidableRel A]
    (hCard : Fintype.card V = 19)
    (hLoop : ∀ v, ¬ A v v)
    (hOut : ∀ v, (univ.filter (A v)).card = 9)
    (hIn : ∀ v, (univ.filter (fun u => A u v)).card = 9)
    (hTour : ∀ u v, u ≠ v → (¬ A u v ↔ A v u)) :
    PacksDirectedCycles A ((9+1).choose 2) := by
  classical
  have hT : IsTournament A := ⟨hLoop,hTour⟩
  obtain ⟨x,f,hf⟩ := exists_split_vertex_nine A hT hOut hIn
  let W := {z : V // z ≠ x}
  have hWC : Fintype.card W = 18 := by
    rw [show Fintype.card W = Fintype.card {z : V // z ≠ x} from rfl,
      Fintype.card_subtype_compl (fun z => z=x), Fintype.card_subtype_eq, hCard]
  apply packing_lifts_of_split A x f
  apply hEighteen W (splitAdj A x f) hWC (split_loopless A x hT f)
  · exact fun a => (split_out_degree A x (hLoop x) f hf a).trans (hOut a.val)
  · exact fun a => (split_in_degree A x (hLoop x) f hf a).trans (hIn a.val)

end DegreeNine
end DirectedPacking

#print axioms DirectedPacking.DegreeNine.nineteen_regular_tournament_of_eighteen
