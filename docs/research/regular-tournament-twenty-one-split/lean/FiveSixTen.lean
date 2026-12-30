import TenMatching
import ResidualMatching

namespace DirectedPacking
namespace DegreeTen

open Finset DegreeSeven

variable {V : Type} [Fintype V] [DecidableEq V]
variable (A : V → V → Prop) [DecidableRel A]

omit [Fintype V] in
private theorem internal_degree_sum (hA : IsTournament A) (S : Finset V) (x : V) (hx : x ∈ S) :
    (S.filter (A x)).card+(S.filter (fun b => A b x)).card+1=S.card := by
  have hEq : (S.filter (A x)) ∪ (S.filter (fun b => A b x)) = S.erase x := by
    ext b
    simp only [mem_union,mem_filter,mem_erase]
    constructor
    · rintro (⟨hb,he⟩ | ⟨hb,he⟩)
      · exact ⟨fun hn => hA.irrefl x (hn ▸ he),hb⟩
      · exact ⟨fun hn => hA.irrefl x (hn ▸ he),hb⟩
    · rintro ⟨hne,hb⟩
      by_cases he : A x b
      · exact Or.inl ⟨hb,he⟩
      · exact Or.inr ⟨hb,(hA.opposite x b hne.symm).mp he⟩
  have hDis : Disjoint (S.filter (A x)) (S.filter fun b => A b x) := by
    rw [disjoint_left]
    exact fun b hb hc => hA.asymm A (mem_filter.mp hb).2 (mem_filter.mp hc).2
  rw [← card_union_of_disjoint hDis,hEq,card_erase_of_mem hx]
  have := card_pos.mpr ⟨x,hx⟩
  omega

omit [Fintype V] in
theorem internal_at_least_three (hA : IsTournament A) (S : Finset V)
    (hSC : S.card = 6) : ∃ x ∈ S, 3 ≤ (S.filter (A x)).card := by
  by_contra! h
  have hBound : (∑ x ∈ S, (S.filter (A x)).card) ≤ ∑ _x ∈ S, 2 :=
    sum_le_sum (fun x hx => Nat.le_of_lt_succ (h x hx))
  have hCount := DegreeSix.tournament_internal_edges A hA S
  rw [hSC] at hCount
  simp only [sum_const,smul_eq_mul,hSC] at hBound
  omega

omit [Fintype V] in
theorem all_internal_two (hA : IsTournament A) (S : Finset V) (hSC : S.card = 5)
    (hBound : ∀ x ∈ S, (S.filter (A x)).card < 3) :
    ∀ x ∈ S, (S.filter (A x)).card = 2 := by
  intro x hx
  have hSum : (∑ a ∈ S.erase x, (S.filter (A a)).card) ≤ ∑ _a ∈ S.erase x, 2 :=
    sum_le_sum (fun a ha => Nat.le_of_lt_succ (hBound a (mem_erase.mp ha).2))
  rw [sum_const,smul_eq_mul,card_erase_of_mem hx,hSC] at hSum
  have hCount := DegreeSix.tournament_internal_edges A hA S
  have he := sum_insert (f := fun a => (S.filter (A a)).card) (notMem_erase x S)
  rw [insert_erase hx] at he
  rw [hSC,he] at hCount
  have h := hBound x hx
  omega

/-- A second middle-size Hall obstruction through x forces a target
in the first outgoing shore to have no internal predecessor. -/
theorem middle_at_inside_vertex (hA : IsTournament A)
    (hOut : ∀ a, (outNeighbors A a).card = 10)
    (hIn : ∀ a, (inNeighbors A a).card = 10)
    (v : V) (S T : Finset V) (hS : S ⊆ inNeighbors A v) (hT : T ⊆ outNeighbors A v)
    (hSC : S.card + T.card = 11) (hTS : 5 ≤ T.card)
    (hST : ∀ a ∈ S, ∀ b ∈ T, A a b)
    (x : V) (hx : x ∈ S) (hDeg : 3 ≤ (S.filter (A x)).card)
    (P Q : Finset V) (hP : P ⊆ inNeighbors A x) (hQ : Q ⊆ outNeighbors A x)
    (hPC : 5 ≤ P.card) (hQC : P.card+Q.card=11)
    (hPQ : ∀ a ∈ P, ∀ b ∈ Q, A a b)
    (hQpart : 5 ≤ Q.card) :
    P.card = 5 ∧ Q.card+T.card ≤ 10+(Q ∩ T).card ∧
      (Q ∩ T).Nonempty ∧
      ∀ b ∈ Q ∩ T, (T.filter (fun a => A a b)).card = 0 := by
  have hSD : Disjoint S T := disjoint_of_subset_left hS
    (disjoint_of_subset_right hT (split_disjoint_neighbors A hA v))
  have hVS : v ∉ S := fun he => hA.irrefl v (mem_filter.mp (hS he)).2
  have hVT : v ∉ T := fun he => hA.irrefl v (mem_filter.mp (hT he)).2
  let J := P \ S
  have hAway (a : V) (ha : a ∈ J) : a ∉ S ∧ a ∉ T ∧ a ≠ v := by
    obtain ⟨haP,haS⟩ := mem_sdiff.mp ha
    have hax := (mem_filter.mp (hP haP)).2
    exact ⟨haS,fun haT => hA.asymm A (hST x hx a haT) hax,
      fun he => hA.asymm A (mem_filter.mp (hS hx)).2 (he ▸ hax)⟩
  have hSCount := internal_degree_sum A hA S x hx
  have hPpart : P ∩ S ⊆ S.filter (fun b => A b x) := by
    intro a ha
    obtain ⟨haP,haS⟩ := mem_inter.mp ha
    exact mem_filter.mpr ⟨haS,(mem_filter.mp (hP haP)).2⟩
  have hJCard : P.card + (S.filter (A x)).card + 1 ≤ J.card + S.card := by
    have hPart := card_le_card hPpart
    have hTotal := card_sdiff_add_card_inter P S
    change J.card + (P ∩ S).card = P.card at hTotal
    omega
  have hTx : T ⊆ outNeighbors A x := fun b hb => mem_filter.mpr ⟨mem_univ _,hST x hx b hb⟩
  have hUnion := card_le_card (union_subset hQ hTx)
  rw [hOut x] at hUnion
  have hQT := card_union_add_card_inter Q T
  have hForTarget (b : V) (hbQ : b ∈ Q) (hbT : b ∈ T) :
      J.card + (1+S.card) + (T.filter (fun a => A a b)).card ≤ 10 := by
    let K := T.filter (fun a => A a b)
    have hSeed : insert v S ⊆ inNeighbors A b := by
      intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (hT hbT)).2⟩
      · exact mem_filter.mpr ⟨mem_univ _,hST a ha b hbT⟩
    have hJb : J ⊆ inNeighbors A b := fun a ha =>
      mem_filter.mpr ⟨mem_univ _,hPQ a (mem_sdiff.mp ha).1 b hbQ⟩
    have hKb : K ⊆ inNeighbors A b := fun a ha => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩
    have hJS : Disjoint J (insert v S) := by
      rw [disjoint_left]
      exact fun a ha hn => (mem_insert.mp hn).elim (hAway a ha).2.2 (hAway a ha).1
    have hJK : Disjoint (J ∪ insert v S) K := by
      rw [disjoint_left]
      intro a ha hk
      have haT := (mem_filter.mp hk).1
      rcases mem_union.mp ha with ha | ha
      · exact (hAway a ha).2.1 haT
      · rcases mem_insert.mp ha with rfl | ha
        · exact hVT haT
        · exact disjoint_left.mp hSD ha haT
    have hTotal := card_le_card (union_subset (union_subset hJb hSeed) hKb)
    rw [card_union_of_disjoint hJK,card_union_of_disjoint hJS,card_insert_of_notMem hVS,hIn b] at hTotal
    change J.card + (S.card+1) + (T.filter (fun a => A a b)).card ≤ 10 at hTotal
    omega
  have hIntersection : (Q ∩ T).Nonempty := by
    by_contra! hEmpty
    rw [hEmpty,card_empty,add_zero] at hQT
    have hQFive : Q.card = 5 := by omega
    have hPEq : P.card = 6 := by omega
    have hTEq : T.card = 5 := by omega
    have hSEq : S.card = 6 := by omega
    have hAll : Q ∪ T = outNeighbors A x := by
      apply eq_of_subset_of_card_le (union_subset hQ hTx)
      rw [hOut x]
      omega
    have hvQ : v ∈ Q := by
      have hv : v ∈ outNeighbors A x := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (hS hx)).2⟩
      rw [← hAll] at hv
      exact (mem_union.mp hv).resolve_right hVT
    have hSucc : S.filter (A x) ⊆ Q := by
      intro a ha
      obtain ⟨haS,hXa⟩ := mem_filter.mp ha
      have hMem : a ∈ outNeighbors A x := mem_filter.mpr ⟨mem_univ _,hXa⟩
      rw [← hAll] at hMem
      exact (mem_union.mp hMem).resolve_right (disjoint_left.mp hSD haS)
    have hJsmall : J.card ≤ 4 := by
      have hSub : J ⊆ inNeighbors A v \ S := by
        intro a ha
        obtain ⟨haP,haS⟩ := mem_sdiff.mp ha
        exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hPQ a haP v hvQ⟩,haS⟩
      have hc := card_le_card hSub
      rw [card_sdiff_of_subset hS,hIn v,hSEq] at hc
      omega
    have hPairTotal := card_sdiff_add_card_inter P S
    change J.card + (P ∩ S).card = P.card at hPairTotal
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (P ∩ S).card by omega)
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < ((P ∩ S).erase a).card by
      rw [card_erase_of_mem ha]
      omega)
    obtain ⟨hne,hb⟩ := mem_erase.mp hb
    have forbidden (a b : V) (ha : a ∈ P ∩ S) (hb : b ∈ P ∩ S) (hab : A a b) : False := by
      obtain ⟨haP,haS⟩ := mem_inter.mp ha
      obtain ⟨hbP,hbS⟩ := mem_inter.mp hb
      have hax := (mem_filter.mp (hP haP)).2
      have hbx := (mem_filter.mp (hP hbP)).2
      have hxNo : x ∉ S.filter (A x) := fun he => hA.irrefl x (mem_filter.mp he).2
      have hbNo : b ∉ insert x (S.filter (A x)) := by
        intro he
        rcases mem_insert.mp he with hbX | he
        · exact hA.irrefl x (hbX ▸ hbx)
        · exact hA.asymm A hbx (mem_filter.mp he).2
      have hSub : insert b (insert x (S.filter (A x))) ⊆ S.filter (A a) := by
        intro c hc
        rcases mem_insert.mp hc with rfl | hc
        · exact mem_filter.mpr ⟨hbS,hab⟩
        · rcases mem_insert.mp hc with rfl | hc
          · exact mem_filter.mpr ⟨hx,hax⟩
          · exact mem_filter.mpr ⟨(mem_filter.mp hc).1,hPQ a haP c (hSucc hc)⟩
      have hl := card_le_card hSub
      rw [card_insert_of_notMem hbNo,card_insert_of_notMem hxNo] at hl
      have hAt : S.filter (A a) ⊆ outNeighbors A a := fun c hc =>
        mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hc).2⟩
      have hOutside : insert v T ⊆ outNeighbors A a := by
        intro c hc
        rcases mem_insert.mp hc with rfl | hc
        · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (hS haS)).2⟩
        · exact mem_filter.mpr ⟨mem_univ _,hST a haS c hc⟩
      have hDis : Disjoint (S.filter (A a)) (insert v T) := by
        rw [disjoint_left]
        intro c hc h
        have cs := (mem_filter.mp hc).1
        rcases mem_insert.mp h with rfl | h
        · exact hVS cs
        · exact disjoint_left.mp hSD cs h
      have hh := subset_complement_filtered hAt hOutside hDis
      rw [card_insert_of_notMem hVT,hTEq,hOut a] at hh
      omega
    by_cases hab : A a b
    · exact forbidden a b ha hb hab
    · exact forbidden b a hb ha ((hA.opposite a b hne.symm).mp hab)
  obtain ⟨b,hb⟩ := hIntersection
  have hOne := hForTarget b (mem_inter.mp hb).1 (mem_inter.mp hb).2
  refine ⟨by omega,by omega,⟨b,hb⟩,?_⟩
  intro b hb
  obtain ⟨hbQ,hbT⟩ := mem_inter.mp hb
  have := hForTarget b hbQ hbT
  omega

omit [Fintype V] in
theorem no_two_internal_sources (hA : IsTournament A) (T R : Finset V) (hSub : R ⊆ T)
    (hZeros : ∀ b ∈ R, (T.filter (fun a => A a b)).card = 0) :
    R.card ≤ 1 := by
  by_contra! hn
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < R.card by omega)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (R.erase a).card by
    rw [card_erase_of_mem ha]
    omega)
  obtain ⟨hne,hb⟩ := mem_erase.mp hb
  have forbidden (a b : V) (ha : a ∈ R) (hb : b ∈ R) (he : A a b) : False := by
    have hp : 0 < (T.filter (fun x => A x b)).card :=
      card_pos.mpr ⟨a,mem_filter.mpr ⟨hSub ha,he⟩⟩
    rw [hZeros b hb] at hp
    omega
  by_cases he : A a b
  · exact forbidden a b ha hb he
  · exact forbidden b a hb ha ((hA.opposite a b hne.symm).mp he)

end DegreeTen
end DirectedPacking

#print axioms DirectedPacking.DegreeTen.middle_at_inside_vertex
#print axioms DirectedPacking.DegreeTen.no_two_internal_sources
