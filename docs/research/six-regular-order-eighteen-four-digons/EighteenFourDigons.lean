import Mathlib.Tactic

namespace DirectedPacking.EighteenFourDigons

theorem girth_at_most_ten (m g p h c : ℕ) (hm : 44 ≤ m)
    (hn : g + p = 18) (harcs : m = g + h + 2 * c)
    (hDegree : h + c ≤ 3 * p) (hCross : 2 * c ≤ 3 * p) : g ≤ 10 := by
  omega

theorem after_quadrangles :
    ∀ k : Fin 7, 73 ≤ (100 : ℕ) - 4 * k.val := by
  decide

theorem almost_regular (m d : ℕ) (hm : 72 ≤ m) (hcap : m ≤ 18 * d) (hd : d ≤ 4) :
    m = 72 ∧ d = 4 := by
  omega

theorem last_six (m : ℕ) (hm : 72 ≤ m) :
    64 ≤ m - 5 ∧ 51 ≤ m - 10 ∧ 51 ≤ m - 16 ∧
    50 ≤ m - 22 ∧ 44 ≤ m - 28 := by
  omega

theorem last_bound (m : ℕ) (hm : 44 ≤ m) :
    (m = 44 ∧ 37 ≤ m - 7) ∨ (45 ≤ m ∧ 37 ≤ m - 8) := by
  omega

end DirectedPacking.EighteenFourDigons

#print axioms DirectedPacking.EighteenFourDigons.girth_at_most_ten
#print axioms DirectedPacking.EighteenFourDigons.after_quadrangles
#print axioms DirectedPacking.EighteenFourDigons.almost_regular
#print axioms DirectedPacking.EighteenFourDigons.last_six
#print axioms DirectedPacking.EighteenFourDigons.last_bound
