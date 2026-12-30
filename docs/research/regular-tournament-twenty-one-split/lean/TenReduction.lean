import SplitLiftsPacking
import TenExists

namespace DirectedPacking
namespace DegreeTen

open Finset

/-- The twenty-vertex premise uses the same frozen packing predicate. -/
def TwentyVertexTenRegularBound : Prop :=
  ∀ (V : Type) [Fintype V] (A : V → V → Prop) [DecidableRel A],
    Fintype.card V = 20 →
    (∀ x, ¬ A x x) →
    (∀ x, (univ.filter (A x)).card = 10) →
    (∀ x, (univ.filter (fun y => A y x)).card = 10) →
    PacksDirectedCycles A ((10+1).choose 2)

/-- A ten-regular tournament on twenty-one vertices reduces to the twenty-vertex
ten-regular case without lowering the attainable packing size. -/
theorem twenty_one_regular_tournament_of_twenty
    (hTwenty : TwentyVertexTenRegularBound)
    (V : Type) [Fintype V] [Nonempty V] (A : V → V → Prop) [DecidableRel A]
    (hCard : Fintype.card V = 21)
    (hLoop : ∀ v, ¬ A v v)
    (hOut : ∀ v, (univ.filter (A v)).card = 10)
    (hIn : ∀ v, (univ.filter (fun u => A u v)).card = 10)
    (hTour : ∀ u v, u ≠ v → (¬ A u v ↔ A v u)) :
    PacksDirectedCycles A ((10+1).choose 2) := by
  classical
  have hT : IsTournament A := ⟨hLoop,hTour⟩
  obtain ⟨x,f,hf⟩ := exists_split_vertex_ten A hT hOut hIn
  let W := {z : V // z ≠ x}
  have hWC : Fintype.card W = 20 := by
    rw [show Fintype.card W = Fintype.card {z : V // z ≠ x} from rfl,
      Fintype.card_subtype_compl (fun z => z=x), Fintype.card_subtype_eq, hCard]
  apply packing_lifts_of_split A x f
  apply hTwenty W (splitAdj A x f) hWC (split_loopless A x hT f)
  · exact fun a => (split_out_degree A x (hLoop x) f hf a).trans (hOut a.val)
  · exact fun a => (split_in_degree A x (hLoop x) f hf a).trans (hIn a.val)

end DegreeTen
end DirectedPacking

#print axioms DirectedPacking.DegreeTen.twenty_one_regular_tournament_of_twenty
