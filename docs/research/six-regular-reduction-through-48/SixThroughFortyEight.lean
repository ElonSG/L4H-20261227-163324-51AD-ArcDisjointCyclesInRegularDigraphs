import Mathlib.Tactic

namespace DirectedPacking.SixThroughFortyEight

structure Direction where
  unbalanced : ℕ
  balanced : ℕ
  witnesses : ℕ
  twins : ℕ
  exceptions : ℕ
  uses : ℕ

def Direction.centers (d : Direction) : ℕ := d.unbalanced + d.balanced

def Direction.Valid (r : ℕ) (d : Direction) : Prop :=
  3 * d.unbalanced ≤ 2 * (d.witnesses + d.twins) ∧
  d.exceptions ≤ d.twins ∧ d.twins ≤ d.balanced ∧
  d.uses + d.exceptions = d.witnesses + 2 * d.balanced + d.twins ∧
  d.uses ≤ 2 * r ∧ d.witnesses ≤ 9 ∧ 2 * d.uses + d.exceptions ≤ 54

theorem nine_low_endpoints {r : ℕ} (l d : Direction)
    (hL : l.Valid r) (hD : d.Valid r)
    (hVertices : 49 ≤ r + l.centers + d.centers) (hr : r ≤ 15)
    (hUses : l.uses + d.uses ≤ 3 * r)
    (hMarked : l.exceptions + d.exceptions + 4 * r ≤ 72) : False := by
  rcases l with ⟨la, lc, lw, lu, le, lp⟩
  rcases d with ⟨da, dc, dw, du, de, dp⟩
  simp only [Direction.Valid] at hL hD
  simp only [Direction.centers] at hVertices
  simp only at hUses hMarked
  rcases hL with ⟨hlA, hlE, hlU, hlP, hlCap, hlW, hlC⟩
  rcases hD with ⟨hdA, hdE, hdU, hdP, hdCap, hdW, hdC⟩
  omega

theorem nine_sixteen_endpoints (l d : Direction)
    (hL : l.Valid 16) (hD : d.Valid 16)
    (hVertices : 33 ≤ l.centers + d.centers)
    (hUses : l.uses + d.uses ≤ 48)
    (hMarked : l.exceptions + d.exceptions ≤ 8) :
    0 < l.exceptions ∧ 0 < d.exceptions ∧ (l.witnesses = 9 ∨ d.witnesses = 9) := by
  rcases l with ⟨la, lc, lw, lu, le, lp⟩
  rcases d with ⟨da, dc, dw, du, de, dp⟩
  simp only [Direction.Valid] at hL hD
  simp only [Direction.centers] at hVertices
  simp only at hUses hMarked
  rcases hL with ⟨hlA, hlE, hlU, hlP, hlCap, hlW, hlC⟩
  rcases hD with ⟨hdA, hdE, hdU, hdP, hdCap, hdW, hdC⟩
  change 0 < le ∧ 0 < de ∧ (lw = 9 ∨ dw = 9)
  omega

private theorem seventeen_side (d : Direction) (hv : d.Valid 17)
    (hp : d.uses ≤ 25) (he : d.exceptions ≤ 4) :
    d.centers ≤ 17 ∧
      (17 ≤ d.centers → d.exceptions = 4) ∧
      (d.exceptions = 0 → d.centers ≤ 14) ∧
      (16 ≤ d.centers → 2 ≤ d.exceptions) ∧
      (16 ≤ d.centers → d.exceptions = 2 → d.witnesses = 9) := by
  rcases d with ⟨a, c, w, u, e, p⟩
  simp only [Direction.Valid] at hv
  simp only at hp he
  rcases hv with ⟨hA, hE, hU, hP, hCap, hW, hC⟩
  simp only [Direction.centers]
  omega

theorem nine_seventeen_endpoints (l d : Direction)
    (hL : l.Valid 17) (hD : d.Valid 17)
    (hVertices : 32 ≤ l.centers + d.centers)
    (hUsesL : l.uses ≤ 25) (hUsesD : d.uses ≤ 25)
    (hMarked : l.exceptions + d.exceptions ≤ 4) :
    l.witnesses = 9 ∧ d.witnesses = 9 := by
  obtain ⟨hl1, hl2, hl3, hl4, hl5⟩ := seventeen_side l hL hUsesL (by omega)
  obtain ⟨hd1, hd2, hd3, hd4, hd5⟩ := seventeen_side d hD hUsesD (by omega)
  have hl16 : 16 ≤ l.centers := by
    by_contra h
    have hde := hd2 (by omega)
    have hle : l.exceptions = 0 := by omega
    have := hl3 hle
    omega
  have hd16 : 16 ≤ d.centers := by
    by_contra h
    have hle := hl2 (by omega)
    have hde : d.exceptions = 0 := by omega
    have := hd3 hde
    omega
  have hle := hl4 hl16
  have hde := hd4 hd16
  exact ⟨hl5 hl16 (by omega), hd5 hd16 (by omega)⟩

theorem seven_thirteen_endpoints {a c w u e p : ℕ}
    (hA : 3 * a ≤ 2 * (w + u)) (hE : e ≤ u) (hU : u ≤ c)
    (hP : p + e = w + 2 * c + u) (hCap : p ≤ 26) (hE₁ : e ≤ 4) (hW : w ≤ 13)
    (hSaturation : e = 4 → w ≤ 11) :
    a + c ≤ 17 := by
  by_contra h
  have hEqual : e = 4 := by omega
  have := hSaturation hEqual
  omega

theorem seven_twelve_side {a c w u e p : ℕ}
    (hA : 3 * a ≤ 2 * (w + u)) (hU : u ≤ c) (hE : e ≤ u)
    (hP : p + e = w + 2 * c + u) (hCap : p ≤ 24) (hE₁ : e ≤ 8) :
    a + c ≤ 18 := by
  omega

theorem eight_disjoint {a c w u p k : ℕ}
    (hA : 3 * a ≤ 2 * (w + u)) (hU : u ≤ c)
    (hP : p = w + 2 * c + u) (hCap : p ≤ 24 + k) (hW : w ≤ 8 + k)
    (hk : k ≤ 1) :
    a + c ≤ 15 := by
  omega

def lower (n : ℤ) : ℕ → ℤ → ℤ
  | 0, m => m
  | k + 1, m => (291 * lower n k m - 291 * n + 252) / 253

theorem seven_deletions (n : ℤ) (hn : 49 ≤ n) (hm : n ≤ 72) :
    lower n 7 (6 * n - 24) ≥ 2 * n + 1 ∧
    lower n 7 (6 * n - 22) ≥ 2 * n + 1 := by
  interval_cases n <;> decide

end DirectedPacking.SixThroughFortyEight

#print axioms DirectedPacking.SixThroughFortyEight.nine_low_endpoints
#print axioms DirectedPacking.SixThroughFortyEight.nine_sixteen_endpoints
#print axioms DirectedPacking.SixThroughFortyEight.nine_seventeen_endpoints
#print axioms DirectedPacking.SixThroughFortyEight.seven_thirteen_endpoints
#print axioms DirectedPacking.SixThroughFortyEight.seven_twelve_side
#print axioms DirectedPacking.SixThroughFortyEight.eight_disjoint
#print axioms DirectedPacking.SixThroughFortyEight.seven_deletions
