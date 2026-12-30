# Fifteen-vertex six-regular digraphs with one digon

Every loopless six-regular digraph on fifteen vertices with exactly one digon has a split along missing nonloop arcs, and consequently a packing of at least 21 arc-disjoint simple directed cycles. These are the six-regular cases with exactly one digon of the [frozen conjecture](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2).

## Missing-pair classification

Label the unique digon endpoints 0 and 1. If $b_v$ counts incident digons and $m_v$ counts unordered pairs at $v$ with neither arc, then $14+b_v-m_v=12$, so $m_v=2+b_v$. The undirected graph of missing pairs has degree three at 0 and 1 and degree two elsewhere. Endpoints 0 and 1 are not adjacent in it.

Following each path through degree-two vertices from 0 or 1 partitions their component into three paths whose endpoints are in ${0,1}$. The endpoints of both odd degrees lie in the same connected component. Its contracted multigraph has either three edges between 0 and 1, or one such edge and one loop at each endpoint. In the first case the three paths have lengths at least two. In the second case the connecting path has length at least two, and each cycle length is at least three. The other connected components are cycles of length at least three. If the three path or cycle lengths are $a,b,c$, their connected component contains $a+b+c-1$ vertices. The enumeration sorts the lengths of interchangeable paths and cycles, then lists all partitions of the remaining vertex count by cycle lengths at least three. It gives 63 types with three paths and 67 with two cycles joined by a path. [Enumeration code](one_digon.awk) · [Case list](cases.tsv)

## Certificate and lifting steps

Every unordered pair outside the fixed missing pairs and the digon has one arc. Orientation variables determine their directions. The formula requires six incoming and six outgoing arcs at every vertex and an obstruction to a perfect matching along missing nonloop arcs at every vertex. At any failed vertex, Hall's theorem gives an incoming subset of size $s$ with at most $s-1$ available outgoing neighbors. Choose $7-s$ of the other outgoing neighbors. For each pair of selected vertices, either the corresponding arc is present or the vertices agree and the proposed match would be a loop. These choices occur in the formula as clauses with incoming and outgoing selection bits.

The lexicographically least orientation in an orbit under relabelings preserving the two pair colors and full reversal satisfies all symmetry comparisons. Full reversal is allowed because the transpose of any split is a split of the reversed graph. This gives a first orientation bit of zero. All formulas use color-preserving single and double swaps. One case uses rotations and reflections of an independent cycle of missing pairs. The final case also enumerates the full automorphism group of the two pair colors by checking extensions of injective partial permutations. Each imposed permutation is checked against both pair colors before it is used.

CaDiCaL gave UNSAT on all 130 exact formulas. Lean 4.35.0 Std's LRAT executable checker verified each proof against its DIMACS input. The argument from the graph to the formulas is given above, and the [Rust generator](generate_modes.rs), [DIMACS digests](cnf-sha256.tsv) and [verification records](verification.tsv) identify the finite check.

A split reduces the order by one and preserves regularity. By the [order-fourteen result](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8234389093), the smaller graph packs 21 cycles. The [Lean lifting theorem](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/87ad0f5f666110f76853984f50d42a4a3715840b/docs/research/regular-tournament-eleven-split/lean/SplitLiftsPacking.lean) transfers a packing back through the split, also when the two neighborhoods intersect. The loopless complement exchanges degrees six and eight and exchanges digons and missing pairs. Consequently the equivalent degree-eight result gives 36 cycles with exactly one missing pair. Among the fifteen-vertex degree-six cases only exactly two digons remain after combining this with the earlier [zero and at least three digon results](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8234937274).

The replay needs Rust 1.95.0 and the Lean 4.35.0 toolchain. Supply absolute paths to its CaDiCaL and Lean binaries. The LRAT proofs can be regenerated in the new directory.

~~~sh
REPLAY_JOBS=4 sh replay.sh "$cadical" "$lean" "$fresh_work"
~~~

The Codex GPT-6 older-literature agent developed the missing-pair classification and verified the finite split reduction. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
