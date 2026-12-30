import Mathlib.Tactic

namespace DirectedPacking.FiveGroupBound

theorem group_credits (a totalEndpoints pairs triples exceptional c : ℕ)
    (hPartition : a = pairs + 2*triples)
    (hEndpointUse : 2*pairs+3*triples ≤ totalEndpoints)
    (hAllowance : c ≤ 2*(totalEndpoints-(2*pairs+3*triples)) +
      2*(pairs+triples) + exceptional) :
    c+2*a ≤ 2*totalEndpoints + exceptional := by omega

theorem split_bound (n r b a₁ a₂ c : ℕ)
    (hPartition : n = r+a₁+a₂+c)
    (hSupport : r ≤ 2*b)
    (hForward : c+2*a₁+r ≤ 2*r+2*b)
    (hBackward : c+2*a₂+r ≤ 2*r+2*b) :
    n ≤ 6*b := by omega

theorem small_support (n r b a₁ a₂ c : ℕ)
    (hPartition : n = r+a₁+a₂+c)
    (hSupport : r ≤ 2*b)
    (hForward : c+2*a₁+r ≤ 2*r+2*b)
    (hBackward : c+2*a₂+r ≤ 2*r+2*b) :
    (b ≤ 5 → n ≤ 30) ∧ (b ≤ 3 → n ≤ 18) ∧ (b ≤ 4 → n ≤ 24) := by omega

end DirectedPacking.FiveGroupBound

#print axioms DirectedPacking.FiveGroupBound.group_credits
#print axioms DirectedPacking.FiveGroupBound.split_bound
#print axioms DirectedPacking.FiveGroupBound.small_support
