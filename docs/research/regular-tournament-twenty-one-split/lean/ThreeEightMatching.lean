import TenMatching
import ResidualMatching

namespace DirectedPacking
namespace DegreeTen

open Finset DegreeSeven

variable {V : Type} [Fintype V] [DecidableEq V]
variable (A : V → V → Prop) [DecidableRel A]

private theorem eight_rectangle_shape (hA : IsTournament A)
    (hOut : ∀ a, (outNeighbors A a).card = 10)
    (hIn : ∀ a, (inNeighbors A a).card = 10)
    (v : V) (S T J : Finset V) (hS : S ⊆ inNeighbors A v) (hT : T ⊆ outNeighbors A v)
    (hSC : S.card = 3) (hST : ∀ a ∈ S, ∀ b ∈ T, A a b)
    (hJ : ∀ a ∈ J, a ∉ S ∧ a ∉ T ∧ a ≠ v)
    (hJS : ∀ a ∈ J, ∀ b ∈ S, A a b)
    (P Q : Finset V) (hP : P ⊆ J) (hQ : Q ⊆ T)
    (hPC : P.card ≤ 8) (hQC : Q.card ≤ 8) (hNine : P.card+Q.card=9)
    (hPQ : ∀ a ∈ P, ∀ b ∈ Q, A a b) :
    ((P.card=3 ∧ Q.card=6) ∨ (P.card=4 ∧ Q.card=5)) ∧
      ∃ w ∈ P, A v w := by
  have hSv : v ∉ S := fun h => hA.irrefl v (mem_filter.mp (hS h)).2
  have hQv : v ∉ Q := fun h => hA.irrefl v (mem_filter.mp (hT (hQ h))).2
  have hSQ : Disjoint S Q := by
    rw [disjoint_left]
    exact fun a ha hb => disjoint_left.mp (split_disjoint_neighbors A hA v) (hS ha) (hT (hQ hb))
  have hPR : Disjoint P (S ∪ Q) := by
    rw [disjoint_left]
    intro a ha hg
    obtain ⟨haS,haT,_⟩ := hJ a (hP ha)
    exact (mem_union.mp hg).elim haS (fun h => haT (hQ h))
  have hQR : Disjoint Q (P ∪ insert v S) := by
    rw [disjoint_left]
    intro a ha hb
    rcases mem_union.mp hb with hp | hs
    · exact (hJ a (hP hp)).2.1 (hQ ha)
    · rcases mem_insert.mp hs with rfl | hs
      · exact hQv ha
      · exact disjoint_left.mp hSQ hs ha
  have hPVS : Disjoint P (insert v S) := by
    rw [disjoint_left]
    intro a ha hb
    have hi := hJ a (hP ha)
    exact (mem_insert.mp hb).elim hi.2.2 hi.1
  have hRout (a : V) (ha : a ∈ P) (b : V) (hb : b ∈ S ∪ Q) : A a b :=
    (mem_union.mp hb).elim (hJS a (hP ha) b) (hPQ a ha b)
  have hRin (b : V) (hb : b ∈ Q) (a : V) (ha : a ∈ P ∪ insert v S) : A a b := by
    rcases mem_union.mp ha with ha | ha
    · exact hPQ a ha b hb
    · rcases mem_insert.mp ha with rfl | ha
      · exact (mem_filter.mp (hT (hQ hb))).2
      · exact hST a ha b (hQ hb)
  let rev (a b : V) := A b a
  have hRev : IsTournament rev := ⟨hA.irrefl,fun a b h => hA.opposite b a h.symm⟩
  have hRow := out_target_bound A P (S ∪ Q) hPR hRout hOut
  have hCol := out_target_bound rev Q (P ∪ insert v S) hQR hRin hIn
  rw [card_union_of_disjoint hSQ,hSC] at hRow
  rw [card_union_of_disjoint hPVS,card_insert_of_notMem hSv,hSC] at hCol
  have hPInternal := DegreeSix.tournament_internal_edges A hA P
  have hQInternal := DegreeSix.tournament_internal_edges rev hRev Q
  have arithmetic (p q a b : ℕ) (hp : p ≤ 8) (hq : q ≤ 8) (hNine : p+q=9)
      (ha : 2*a=p*(p-1)) (hb : 2*b=q*(q-1))
      (hOut : a+p*(3+q)≤10*p) (hIn : b+q*(p+(3+1))≤10*q) :
      (p=3 ∧ q=6) ∨ (p=4 ∧ q=5) := by
    interval_cases p <;> interval_cases q <;> omega
  have hShape := arithmetic _ _ _ _ hPC hQC hNine hPInternal hQInternal hRow hCol
  refine ⟨hShape,?_⟩
  by_contra! hToV
  have hVDis : Disjoint P (insert v (S ∪ Q)) := by
    rw [disjoint_left]
    intro a ha hb
    exact (mem_insert.mp hb).elim (hJ a (hP ha)).2.2 (disjoint_left.mp hPR ha)
  have hVnot : v ∉ S ∪ Q := fun h => (mem_union.mp h).elim hSv hQv
  have hVOut (a : V) (ha : a ∈ P) (b : V) (hb : b ∈ insert v (S ∪ Q)) : A a b := by
    rcases mem_insert.mp hb with he | hb
    · rw [he]
      exact (hA.opposite v a (hJ a (hP ha)).2.2.symm).mp (hToV a ha)
    · exact hRout a ha b hb
  have hExtra := out_target_bound A P (insert v (S ∪ Q)) hVDis hVOut hOut
  rw [card_insert_of_notMem hVnot,card_union_of_disjoint hSQ,hSC] at hExtra
  rcases hShape with ⟨hp,hq⟩ | ⟨hp,hq⟩ <;> rw [hp,hq] at hExtra <;>
    rw [hp] at hPInternal <;> omega

private theorem delete_w_hits_eight_obstructions (hA : IsTournament A)
    (hOut : ∀ a, (outNeighbors A a).card = 10)
    (hIn : ∀ a, (inNeighbors A a).card = 10)
    (v : V) (S T J : Finset V) (hS : S ⊆ inNeighbors A v) (hT : T ⊆ outNeighbors A v)
    (hSC : S.card = 3) (hTC : T.card = 8) (hJC : J.card = 9)
    (hST : ∀ a ∈ S, ∀ b ∈ T, A a b)
    (hJ : ∀ a ∈ J, a ∉ S ∧ a ∉ T ∧ a ≠ v)
    (hJS : ∀ a ∈ J, ∀ b ∈ S, A a b)
    (hW : ∃ w ∈ J, A v w) :
    ∃ w : V, w ∈ J ∧ A v w ∧
      ∃ e : J.erase w ≃ T, ∀ a, ¬ A a.val (e a).val := by
  classical
  let bad (P Q : Finset V) := P ⊆ J ∧ Q ⊆ T ∧
    P.card≤8 ∧ Q.card≤8 ∧ P.card+Q.card=9 ∧ ∀ a ∈ P, ∀ b ∈ Q, A a b
  have repair (w : V) (hw : w ∈ J) (hwv : A v w)
      (hBlock : ∀ P Q, bad P Q → w ∈ P) :
      ∃ q : V, q ∈ J ∧ A v q ∧ ∃ e : J.erase q ≃ T, ∀ a, ¬ A a.val (e a).val := by
    have hCard : (J.erase w).card = 8 := by rw [card_erase_of_mem hw,hJC]
    rcases matching_or_arc_rectangle A (J.erase w) T 8 hCard hTC with h | ⟨P,Q,hP,hQ,hNine,hPQ⟩
    · exact ⟨w,hw,hwv,h⟩
    · have hP8 := (card_le_card hP).trans_eq hCard
      have hQ8 := (card_le_card hQ).trans_eq hTC
      exact ((mem_erase.mp (hP (hBlock P Q ⟨hP.trans (erase_subset _ _),hQ,hP8,hQ8,hNine,hPQ⟩))).1 rfl).elim
  by_cases he : ∃ P Q, bad P Q
  · obtain ⟨P,Q,hP,hQ,hPC,hQC,hNine,hPQ⟩ := he
    obtain ⟨hShape,w,hw,hWv⟩ :=
      eight_rectangle_shape A hA hOut hIn v S T J hS hT hSC hST hJ hJS P Q hP hQ hPC hQC hNine hPQ
    apply repair w (hP hw) hWv
    intro R U hRU
    obtain ⟨hR,hU,hRC,hUC,hRSum,hCross⟩ := hRU
    obtain ⟨hShape',_,_,_⟩ :=
      eight_rectangle_shape A hA hOut hIn v S T J hS hT hSC hST hJ hJS R U hR hU hRC hUC hRSum hCross
    by_contra hwR
    have hlt : (P ∩ R).card < P.card := card_lt_card ⟨inter_subset_left,fun h => hwR (mem_inter.mp (h hw)).2⟩
    have hP' := card_le_card (inter_subset_right : P ∩ R ⊆ R)
    have hQ' := card_le_card (inter_subset_left : Q ∩ U ⊆ Q)
    have hU' := card_le_card (inter_subset_right : Q ∩ U ⊆ U)
    have hBudget : 2*(10*T.card) ≤ T.card*(T.card-1)+2*(T.card*(S.card+1))+2*20 := by rw [hSC,hTC]
    have hFew := forbidden_pairs_bound A 10 20 hA hIn v S T J hS hT hBudget hST hJ
    rw [← physical_forbidden_count A J T] at hFew
    have hUnion := card_le_card (union_subset
      (forbidden_rectangle_subset A J T P Q hP hQ hPQ)
      (forbidden_rectangle_subset A J T R U hR hU hCross))
    have hCount := card_union_add_card_inter (P ×ˢ Q) (R ×ˢ U)
    rw [rectangle_intersection_card,card_product,card_product] at hCount
    have arithmetic (p q r u i j f : ℕ) (hp : p=3 ∧ q=6 ∨ p=4 ∧ q=5)
        (hr : r=3 ∧ u=6 ∨ r=4 ∧ u=5) (hi : i<p) (hir : i≤r)
        (hj : j≤q) (hju : j≤u) (hf : f≤20) (hBudget : p*q+r*u≤f+i*j) : False := by
      rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        interval_cases i <;> interval_cases j <;> omega
    exact arithmetic _ _ _ _ _ _ _ hShape hShape' hlt hP' hQ' hU' hFew (by omega)
  · obtain ⟨w,hw,hwv⟩ := hW
    exact repair w hw hwv (fun P Q h => (he ⟨P,Q,h⟩).elim)

theorem eight_residual_choice (hA : IsTournament A)
    (hOut : ∀ a, (outNeighbors A a).card = 10)
    (hIn : ∀ a, (inNeighbors A a).card = 10)
    (v : V) (S T J : Finset V) (hS : S ⊆ inNeighbors A v) (hT : T ⊆ outNeighbors A v)
    (hSC : S.card = 3) (hTC : T.card = 8) (hJC : J.card = 9)
    (hST : ∀ a ∈ S, ∀ b ∈ T, A a b)
    (hJ : ∀ a ∈ J, a ∉ S ∧ a ∉ T ∧ a ≠ v)
    (hSE : ∀ a ∈ S, outNeighbors A a = S.filter (A a) ∪ insert v T)
    (hW : ∃ w ∈ J, A v w) :
    ∃ w : V, w ∈ J ∧ A v w ∧
      ∃ e : J.erase w ≃ T, ∀ a, ¬ A a.val (e a).val := by
  have hJS (a : V) (ha : a ∈ J) (b : V) (hb : b ∈ S) : A a b := by
    apply (hA.opposite b a (fun he => (hJ a ha).1 (he ▸ hb))).mp
    intro h
    have hm : a ∈ outNeighbors A b := mem_filter.mpr ⟨mem_univ _,h⟩
    rw [hSE b hb] at hm
    rcases mem_union.mp hm with hS | hT
    · exact (hJ a ha).1 (mem_filter.mp hS).1
    · exact (mem_insert.mp hT).elim (hJ a ha).2.2 (hJ a ha).2.1
  exact delete_w_hits_eight_obstructions A hA hOut hIn v S T J hS hT hSC hTC hJC hST hJ hJS hW

end DegreeTen
end DirectedPacking

#print axioms DirectedPacking.DegreeTen.eight_residual_choice
