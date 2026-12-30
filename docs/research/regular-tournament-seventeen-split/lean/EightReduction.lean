import SplitLiftsPacking
import EightExists

namespace DirectedPacking
namespace DegreeEight

open Finset

/-- The sixteen-vertex premise uses the same frozen packing predicate. -/
def SixteenVertexEightRegularBound : Prop :=
  ∀ (V : Type) [Fintype V] (A : V → V → Prop) [DecidableRel A],
    Fintype.card V = 16 →
    (∀ x, ¬ A x x) →
    (∀ x, (univ.filter (A x)).card = 8) →
    (∀ x, (univ.filter (fun y => A y x)).card = 8) →
    PacksDirectedCycles A ((8+1).choose 2)

/-- An eight-regular tournament on seventeen vertices reduces to the sixteen-vertex
eight-regular case without lowering the attainable packing size. -/
theorem seventeen_regular_tournament_of_sixteen
    (hSixteen : SixteenVertexEightRegularBound)
    (V : Type) [Fintype V] [Nonempty V] (A : V → V → Prop) [DecidableRel A]
    (hCard : Fintype.card V = 17)
    (hLoop : ∀ v, ¬ A v v)
    (hOut : ∀ v, (univ.filter (A v)).card = 8)
    (hIn : ∀ v, (univ.filter (fun u => A u v)).card = 8)
    (hTour : ∀ u v, u ≠ v → (¬ A u v ↔ A v u)) :
    PacksDirectedCycles A ((8+1).choose 2) := by
  classical
  have hT : IsTournament A := ⟨hLoop,hTour⟩
  obtain ⟨x,f,hf⟩ := exists_split_vertex_eight A hT hOut hIn
  let W := {z : V // z ≠ x}
  have hWC : Fintype.card W = 16 := by
    rw [show Fintype.card W = Fintype.card {z : V // z ≠ x} from rfl,
      Fintype.card_subtype_compl (fun z => z=x), Fintype.card_subtype_eq, hCard]
  apply packing_lifts_of_split A x f
  apply hSixteen W (splitAdj A x f) hWC (split_loopless A x hT f)
  · exact fun a => (split_out_degree A x (hLoop x) f hf a).trans (hOut a.val)
  · exact fun a => (split_in_degree A x (hLoop x) f hf a).trans (hIn a.val)

end DegreeEight
end DirectedPacking

#print axioms DirectedPacking.DegreeEight.seventeen_regular_tournament_of_sixteen
