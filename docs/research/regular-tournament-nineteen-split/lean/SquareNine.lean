import NineCounts
import ResidualMatching

namespace DirectedPacking
namespace DegreeNine

open Finset DegreeSeven

variable {V : Type} [Fintype V] [DecidableEq V]
variable (A : V → V → Prop) [DecidableRel A]

omit [Fintype V] in
private theorem internal_degree_sum (hA : IsTournament A) (S : Finset V) (x : V) (hx : x ∈ S) :
    (S.filter (A x)).card + (S.filter (fun b => A b x)).card + 1 = S.card := by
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

/-- An internal outdegree of at least two constrains a second square
Hall obstruction at a vertex of the incoming shore. -/
theorem square_at_inside_vertex (hA : IsTournament A)
    (hOut : ∀ a, (outNeighbors A a).card = 9)
    (hIn : ∀ a, (inNeighbors A a).card = 9)
    (v : V) (S T : Finset V) (hS : S ⊆ inNeighbors A v) (hT : T ⊆ outNeighbors A v)
    (hSC : S.card = 5) (hTC : T.card = 5) (hST : ∀ a ∈ S, ∀ b ∈ T, A a b)
    (x : V) (hx : x ∈ S) (hDeg : 2 ≤ (S.filter (A x)).card)
    (P Q : Finset V) (hP : P ⊆ inNeighbors A x) (hQ : Q ⊆ outNeighbors A x)
    (hPC : P.card = 5) (hQC : Q.card = 5) (hPQ : ∀ a ∈ P, ∀ b ∈ Q, A a b) :
    (S.filter (A x)).card ≤ 2 ∧ ∃ b ∈ T, (T.filter (fun a => A a b)).card = 0 := by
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
  have hSCount : (S.filter (A x)).card + (S.filter (fun b => A b x)).card + 1 = 5 := by
    rw [← hSC]
    exact internal_degree_sum A hA S x hx
  have hPpart : P ∩ S ⊆ S.filter (fun b => A b x) := by
    intro a ha
    obtain ⟨haP,haS⟩ := mem_inter.mp ha
    exact mem_filter.mpr ⟨haS,(mem_filter.mp (hP haP)).2⟩
  have hJCard : (S.filter (A x)).card + 1 ≤ J.card := by
    have hPart := card_le_card hPpart
    have hTotal := card_sdiff_add_card_inter P S
    change J.card + (P ∩ S).card = P.card at hTotal
    omega
  have hTx : T ⊆ outNeighbors A x := fun b hb => mem_filter.mpr ⟨mem_univ _,hST x hx b hb⟩
  have hUnion := card_le_card (union_subset hQ hTx)
  rw [hOut x] at hUnion
  have hQT := card_union_add_card_inter Q T
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (Q ∩ T).card by omega)
  obtain ⟨hbQ,hbT⟩ := mem_inter.mp hb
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
  exact ⟨by omega,⟨b,hbT,show K.card = 0 by omega⟩⟩

omit [Fintype V] in
theorem five_vertex_has_degree_two (hA : IsTournament A) (S : Finset V) (hSC : S.card = 5) :
    ∃ x ∈ S, 2 ≤ (S.filter (A x)).card := by
  by_contra! h
  have hBound : (∑ x ∈ S, (S.filter (A x)).card) ≤ ∑ _x ∈ S, 1 :=
    sum_le_sum (fun x hx => Nat.le_of_lt_succ (h x hx))
  have hCount := DegreeSix.tournament_internal_edges A hA S
  rw [hSC] at hCount
  simp only [sum_const,smul_eq_mul,mul_one,hSC] at hBound
  omega

omit [Fintype V] in
theorem five_vertex_zero_forces_degree_three (hA : IsTournament A) (S : Finset V) (hSC : S.card = 5)
    (b : V) (hb : b ∈ S) (hZero : (S.filter (A b)).card = 0) :
    ∃ x ∈ S, 3 ≤ (S.filter (A x)).card := by
  by_contra! h
  have hBound : (∑ x ∈ S.erase b, (S.filter (A x)).card) ≤ ∑ _x ∈ S.erase b, 2 :=
    sum_le_sum (fun x hx => Nat.le_of_lt_succ (h x (mem_erase.mp hx).2))
  have hCount := DegreeSix.tournament_internal_edges A hA S
  have hSum : (∑ x ∈ S.erase b, (S.filter (A x)).card) =
      ∑ x ∈ S, (S.filter (A x)).card := by
    have he := sum_insert (f := fun x => (S.filter (A x)).card) (notMem_erase b S)
    rw [insert_erase hb,hZero,zero_add] at he
    exact he.symm
  rw [sum_const,smul_eq_mul,card_erase_of_mem hb,hSC,hSum] at hBound
  rw [hSC] at hCount
  omega

end DegreeNine
end DirectedPacking

#print axioms DirectedPacking.DegreeNine.square_at_inside_vertex
#print axioms DirectedPacking.DegreeNine.five_vertex_zero_forces_degree_three
