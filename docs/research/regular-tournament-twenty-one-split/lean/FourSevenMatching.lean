import TenMatching
import ResidualMatching

namespace DirectedPacking
namespace DegreeTen

open Finset DegreeSeven

variable {V : Type} [Fintype V] [DecidableEq V]
variable (A : V → V → Prop) [DecidableRel A]

/-- In the seven-column problem, enough degree remains for a Hall
obstruction only with one or two source vertices. -/
theorem seven_rectangle_shape (hA : IsTournament A)
    (hIn : ∀ a, (inNeighbors A a).card = 10)
    (v : V) (S T J : Finset V) (hS : S ⊆ inNeighbors A v) (hT : T ⊆ outNeighbors A v)
    (hSC : S.card = 4) (hTC : T.card = 7) (hST : ∀ a ∈ S, ∀ b ∈ T, A a b)
    (hAway : ∀ a ∈ J, a ∉ S ∧ a ∉ T ∧ a ≠ v)
    (P Q : Finset V) (hP : P ⊆ J) (hQ : Q ⊆ T)
    (hPC : P.card ≤ 7) (hQC : Q.card ≤ 7) (hEight : P.card+Q.card=8)
    (hPQ : ∀ a ∈ P, ∀ b ∈ Q, A a b) :
    P.card=1 ∧ Q.card=7 ∨ P.card=2 ∧ Q.card=6 := by
  have hBudget : 2*(10*T.card) ≤ T.card*(T.card-1)+2*(T.card*(S.card+1))+2*14 := by rw [hSC,hTC]
  have hFew := forbidden_pairs_bound A 10 14 hA hIn v S T J hS hT hBudget hST hAway
  have hRect := (rectangle_card_bound A J T P Q hP hQ hPQ).trans hFew
  have hNotV : v ∉ S := fun h => hA.irrefl v (mem_filter.mp (hS h)).2
  have hDis : Disjoint P (insert v S) := by
    rw [disjoint_left]
    intro a ha hb
    obtain ⟨hAS,_,hAV⟩ := hAway a (hP ha)
    exact (mem_insert.mp hb).elim hAV hAS
  have hCol : P.card ≤ 5 := by
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < Q.card by omega)
    have hSeed : insert v S ⊆ inNeighbors A b := by
      intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (hT (hQ hb))).2⟩
      · exact mem_filter.mpr ⟨mem_univ _,hST a ha b (hQ hb)⟩
    have hPSub : P ⊆ inNeighbors A b := fun a ha => mem_filter.mpr ⟨mem_univ _,hPQ a ha b hb⟩
    have h := subset_complement_filtered hPSub hSeed hDis
    rw [card_insert_of_notMem hNotV,hSC,hIn b] at h
    omega
  have unused (p q : ℕ) (hp : p≤5) (hq : q≤7) (hSum : p+q=8) (hRect : p*q≤14) :
      p=1 ∧ q=7 ∨ p=2 ∧ q=6 := by
    interval_cases p <;> interval_cases q <;> omega
  exact unused _ _ hCol hQC hEight hRect

omit [Fintype V] in
theorem obstruction_sources_share
    (J T P Q R U : Finset V) (hP : P ⊆ J) (hQ : Q ⊆ T) (hR : R ⊆ J) (hU : U ⊆ T)
    (hPQ : ∀ a ∈ P, ∀ b ∈ Q, A a b)
    (hRU : ∀ a ∈ R, ∀ b ∈ U, A a b)
    (hFew : ((J ×ˢ T).filter (fun p => A p.1 p.2)).card ≤ 14)
    (hShape : P.card=1 ∧ Q.card=7 ∨ P.card=2 ∧ Q.card=6)
    (hShape' : R.card=2 ∧ U.card=6) : P ⊆ R := by
  have hu := card_le_card (union_subset
    (forbidden_rectangle_subset A J T P Q hP hQ hPQ)
    (forbidden_rectangle_subset A J T R U hR hU hRU))
  have hi := card_union_add_card_inter (P ×ˢ Q) (R ×ˢ U)
  rw [rectangle_intersection_card,card_product,card_product] at hi
  have hPi := card_le_card (inter_subset_left : P ∩ R ⊆ P)
  have hUi := card_le_card (inter_subset_right : Q ∩ U ⊆ U)
  have hCount : P.card ≤ (P ∩ R).card := by
    have arithmetic (p q i j : ℕ) (hS : p=1 ∧ q=7 ∨ p=2 ∧ q=6) (hi : i≤p)
        (hj : j ≤ 6) (h : p*q+2*6 ≤ 14+i*j) : p ≤ i := by
      rcases hS with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        interval_cases i <;> interval_cases j <;> omega
    apply arithmetic _ _ _ _ hShape hPi (hUi.trans_eq hShape'.2)
    rw [← hShape'.1,← hShape'.2]
    omega
  have he := eq_of_subset_of_card_le (inter_subset_left : P ∩ R ⊆ P) hCount
  exact fun x hx => (mem_inter.mp (he.symm ▸ hx)).2

theorem erase_two_completes_seven (hA : IsTournament A)
    (hIn : ∀ a, (inNeighbors A a).card = 10)
    (v : V) (S T J : Finset V) (hS : S ⊆ inNeighbors A v) (hT : T ⊆ outNeighbors A v)
    (hSC : S.card = 4) (hTC : T.card = 7) (hJC : J.card = 9)
    (hST : ∀ a ∈ S, ∀ b ∈ T, A a b)
    (hAway : ∀ a ∈ J, a ∉ S ∧ a ∉ T ∧ a ≠ v)
    (a w : V) (ha : a ∈ J) (hw : w ∈ J) (hwa : w ≠ a)
    (hRow : ∀ b ∈ J, (∀ t ∈ T, A b t) → b=a ∨ b=w)
    (hPair : ∀ P Q : Finset V, P ⊆ J → Q ⊆ T → P.card=2 → Q.card=6 →
        (∀ a ∈ P, ∀ b ∈ Q, A a b) → a ∈ P ∨ w ∈ P) :
    ∃ e : (J.erase a).erase w ≃ T, ∀ b, ¬ A b.val (e b).val := by
  let K := (J.erase a).erase w
  have hK : K.card = 7 := by
    rw [show K = (J.erase a).erase w from rfl,card_erase_of_mem (mem_erase.mpr ⟨hwa,hw⟩),
      card_erase_of_mem ha,hJC]
  rcases matching_or_arc_rectangle A K T 7 hK hTC with h | ⟨P,Q,hP,hQ,hEight,hPQ⟩
  · exact h
  have hPJ : P ⊆ J := hP.trans ((erase_subset _ _).trans (erase_subset _ _))
  have hP7 := (card_le_card hP).trans_eq hK
  have hQ7 := (card_le_card hQ).trans_eq hTC
  rcases seven_rectangle_shape A hA hIn v S T J hS hT hSC hTC hST hAway
      P Q hPJ hQ hP7 hQ7 hEight hPQ with ⟨hPC,hQC⟩ | ⟨hPC,hQC⟩
  · obtain ⟨b,hb⟩ := card_pos.mp (show 0 < P.card by omega)
    have hQT := eq_of_subset_of_card_le hQ (by omega : T.card ≤ Q.card)
    rcases hRow b (hPJ hb) (fun t ht => hPQ b hb t (hQT.symm ▸ ht)) with he | he
    · exact ((mem_erase.mp (mem_erase.mp (hP hb)).2).1 he).elim
    · exact ((mem_erase.mp (hP hb)).1 he).elim
  · rcases hPair P Q hPJ hQ hPC hQC hPQ with haP | hwP
    · exact ((mem_erase.mp (mem_erase.mp (hP haP)).2).1 rfl).elim
    · exact ((mem_erase.mp (hP hwP)).1 rfl).elim

end DegreeTen
end DirectedPacking
