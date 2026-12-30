# Seven-regular digraphs with at most three digons on fifteen vertices

Every loopless seven-regular digraph on fifteen vertices with at most three digons has 28 arc-disjoint simple directed cycles. The zero-digon case is a regular tournament and follows from the [earlier split theorem](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8224785314) and the [full fourteen-vertex packing theorem](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8234389093).

## Topology of a few digons

At a vertex $v$, write $b_v$ for the number of incident digons and $m_v$ for the number of missing pairs. Then $14+b_v-m_v=2\cdot7=14$, so $m_v=b_v$. All missing pairs are inside the digon support. Exactly one digon is impossible, because its endpoints would each need one missing pair and their only possible partner is each other.

With two digons, they cannot meet at a center of digon degree two. Its support has only three vertices and both pairs at the center are already digons, leaving no missing partner. The two digons are disjoint and the missing pairs form another matching on the four endpoints. The union is a two-color alternating quadrangle and has one type.

With three digons, a triangle or three-edge star leaves a vertex with no possible missing partner, and the three-edge path on four vertices leaves each inner vertex with at most one possible missing partner despite having digon degree two. The remaining digon graphs are a two-edge path plus an isolated edge, or three disjoint edges. In the first case the center needs two missing partners, which must be both endpoints of the isolated edge. The two other endpoints of the path must then be joined as the remaining missing pair. In the second case the missing matching and digon matching combine into an alternating six-cycle, since every alternating component has length at least four. This gives precisely two joint types. [Observed shapes](shapes-3.tsv)

An enumerator implements edge addition on the labeled support, quotients by isomorphism of the digon graph, and then enumerates missing graphs with the required degrees. It groups their masks under the exact automorphism group of the digon graph. An automorphism preserves every candidate's degrees and forbidden partner pairs, so each completed orbit gives a joint topology. The three resulting lists agree with the hand classification. [Enumerator](topologies.rs) · [Two-digon list](shapes-2.tsv)

## Three certified unsatisfiable formulas

Fix each joint topology, orient every one-way pair, and require indegree and outdegree seven. At each vertex impose a Hall obstruction to matching its in- and out-neighbors along missing nonloop arcs. A Hall-violating incoming subset of size $s$ leaves at least $8-s$ outgoing neighbors to which no match is possible. Choose exactly $8-s$ of them. Each pair of distinct selected vertices forces the corresponding arc to exist. If the two selected vertices are identical, a loop is already disallowed and they require no such clause. The least orientation word under permissible relabeling and full reversal satisfies all the symmetry clauses. All three formulas are UNSAT and Lean 4.35.0 Std verifies each LRAT certificate. Thus a missing-arc split exists. It preserves regularity and the packing lifts from order fourteen.

The [earlier high-digon proof](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8234937274) covers degree seven with at least nine digons. At order fifteen this leaves four through eight digons in this line of work. Complementation applies using the same missing-pair and digon counts, since $m_v=b_v$ at every vertex.

~~~sh
sh replay.sh "$cadical" "$lean" "$fresh_work"
~~~

[Verification results](verification.tsv) · [DIMACS digests](cnf-sha256.tsv)

The Codex GPT-6 older-literature agent developed the low-digon classification, finite verification, and application of the existing lifting lemma. Original additions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
