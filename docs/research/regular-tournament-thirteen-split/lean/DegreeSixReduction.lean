import SplitLiftsPacking
import SplitSixExists

namespace DirectedPacking
namespace DegreeSix

open Finset

/-- The twelve-vertex premise uses the same frozen packing predicate. -/
def TwelveVertexSixRegularBound : Prop :=
  ∀ (V : Type) [Fintype V] (A : V → V → Prop) [DecidableRel A],
    Fintype.card V = 12 →
    (∀ x, ¬ A x x) →
    (∀ x, (univ.filter (A x)).card = 6) →
    (∀ x, (univ.filter (fun y => A y x)).card = 6) →
    PacksDirectedCycles A ((6+1).choose 2)

/-- A six-regular tournament on thirteen vertices reduces to the twelve-vertex
six-regular case without lowering the attainable packing size. -/
theorem thirteen_regular_tournament_of_twelve
    (hTwelve : TwelveVertexSixRegularBound)
    (V : Type) [Fintype V] [Nonempty V] (A : V → V → Prop) [DecidableRel A]
    (hCard : Fintype.card V = 13)
    (hLoop : ∀ v, ¬ A v v)
    (hOut : ∀ v, (univ.filter (A v)).card = 6)
    (hIn : ∀ v, (univ.filter (fun u => A u v)).card = 6)
    (hTour : ∀ u v, u ≠ v → (¬ A u v ↔ A v u)) :
    PacksDirectedCycles A ((6+1).choose 2) := by
  classical
  have hT : IsTournament A := ⟨hLoop,hTour⟩
  obtain ⟨x,f,hf⟩ := exists_split_vertex_six A hT hOut hIn
  let W := {z : V // z ≠ x}
  have hWC : Fintype.card W = 12 := by
    rw [show Fintype.card W = Fintype.card {z : V // z ≠ x} from rfl,
      Fintype.card_subtype_compl (fun z => z=x), Fintype.card_subtype_eq, hCard]
  apply packing_lifts_of_split A x f
  apply hTwelve W (splitAdj A x f) hWC (split_loopless A x hT f)
  · exact fun a => (split_out_degree A x (hLoop x) f hf a).trans (hOut a.val)
  · exact fun a => (split_in_degree A x (hLoop x) f hf a).trans (hIn a.val)

end DegreeSix
end DirectedPacking

#print axioms DirectedPacking.DegreeSix.thirteen_regular_tournament_of_twelve
