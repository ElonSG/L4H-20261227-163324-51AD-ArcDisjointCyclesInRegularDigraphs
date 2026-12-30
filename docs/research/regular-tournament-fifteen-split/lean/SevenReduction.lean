import SplitLiftsPacking
import SevenExists

namespace DirectedPacking
namespace DegreeSeven

open Finset

/-- The fourteen-vertex premise uses the same frozen packing predicate. -/
def FourteenVertexSevenRegularBound : Prop :=
  ∀ (V : Type) [Fintype V] (A : V → V → Prop) [DecidableRel A],
    Fintype.card V = 14 →
    (∀ x, ¬ A x x) →
    (∀ x, (univ.filter (A x)).card = 7) →
    (∀ x, (univ.filter (fun y => A y x)).card = 7) →
    PacksDirectedCycles A ((7+1).choose 2)

/-- A seven-regular tournament on fifteen vertices reduces to the fourteen-vertex
seven-regular case without lowering the attainable packing size. -/
theorem fifteen_regular_tournament_of_fourteen
    (hFourteen : FourteenVertexSevenRegularBound)
    (V : Type) [Fintype V] [Nonempty V] (A : V → V → Prop) [DecidableRel A]
    (hCard : Fintype.card V = 15)
    (hLoop : ∀ v, ¬ A v v)
    (hOut : ∀ v, (univ.filter (A v)).card = 7)
    (hIn : ∀ v, (univ.filter (fun u => A u v)).card = 7)
    (hTour : ∀ u v, u ≠ v → (¬ A u v ↔ A v u)) :
    PacksDirectedCycles A ((7+1).choose 2) := by
  classical
  have hT : IsTournament A := ⟨hLoop,hTour⟩
  obtain ⟨x,f,hf⟩ := exists_split_vertex_seven A hT hOut hIn
  let W := {z : V // z ≠ x}
  have hWC : Fintype.card W = 14 := by
    rw [show Fintype.card W = Fintype.card {z : V // z ≠ x} from rfl,
      Fintype.card_subtype_compl (fun z => z=x), Fintype.card_subtype_eq, hCard]
  apply packing_lifts_of_split A x f
  apply hFourteen W (splitAdj A x f) hWC (split_loopless A x hT f)
  · exact fun a => (split_out_degree A x (hLoop x) f hf a).trans (hOut a.val)
  · exact fun a => (split_in_degree A x (hLoop x) f hf a).trans (hIn a.val)

end DegreeSeven
end DirectedPacking

#print axioms DirectedPacking.DegreeSeven.fifteen_regular_tournament_of_fourteen
