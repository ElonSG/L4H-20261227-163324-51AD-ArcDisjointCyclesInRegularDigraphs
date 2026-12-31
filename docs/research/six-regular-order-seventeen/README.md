# Six-regular cycle packing on seventeen vertices

Every loopless six-regular digraph without parallel arcs on seventeen vertices has twenty-one pairwise arc-disjoint simple directed cycles.

## Short-cycle checks

In a balanced orientation on seventeen vertices with common degree at most six, these thresholds bound the shortest cycle length.

| Arcs at least | Shortest length at most | Maximum degrees checked |
| ---: | ---: | --- |
| 90 | 3 | 6 |
| 69 | 4 | 5, 6 |
| 53 | 5 | 4, 5, 6 |
| 48 | 6 | 3, 4, 5, 6 |
| 42 | 7 | 3, 4, 5, 6 |

Smaller maximum degrees give fewer arcs than the threshold. The formulas use the [order-sixteen normalization](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b27c0d59e0ab43ae166854727e571cd12bacdc15/docs/research/six-regular-order-sixteen/README.md#verified-length-thresholds), choosing a maximum-degree vertex and sorting within its incoming, outgoing and remaining neighbor blocks by lexicographic minimization of the adjacency matrix. Degree thresholds ensure balance. The cycle exclusions propagate directed paths and forbid opposing paths whose lengths sum to the tested bound or less. Equality of the arc count uses one additional threshold. A graph of the specified degree and density without the forbidden cycles extends to a satisfying assignment using the existence of directed walks for the auxiliary path values.

Three additional formulas show a cycle of length at most four at at least 65 arcs with maximum degree five, at at least 61 arcs with maximum degree six, and at exactly 67 arcs with maximum degree four. CaDiCaL returned UNSAT on all seventeen formulas. Lean 4.35.0 Std's executable LRAT checker verified each certificate against its DIMACS input. [Threshold cases](root-cases.tsv) · [Exact count](exact-cases.tsv) · [Generator](ShortCycles.rs) · [DIMACS digests](root-sha256.txt) · [Certificate records](root-verification.tsv)

## Packing the cycles

Remove all $b$ digons. The remaining orientation is balanced with $102-2b$ arcs and maximum common degree at most six. With five through seventeen digons, delete $17-b$ shortest cycles using the length cutoffs at 69, 53, 48 and 42 arcs. The lower bound after a deletion is monotone in the starting arc count, since a higher cutoff can only shorten the cycle bound. Lean verifies that the count at every step allows a deletion and that the final count is at least 35. With eighteen through twenty digons the initial remainder already has at least 62 arcs. At least twenty-one digons suffice directly.

With four digons, start at 94 arcs. Delete two triangles using the 90-arc threshold. The remaining 88 arcs permit eleven more deletions of lengths at most $4,4,4,4,4,5,5,5,5,6,7$, leaving at least 35 arcs.

With three digons, start at 96 arcs. Delete three triangles, reaching 87 arcs. Delete five cycles of length at most four, beginning with lower bounds 87,83,79,75,71. This leaves at least 67 arcs and eight cycles deleted. The maximum degree is at least four. If it is four and there are 68 arcs, the remaining graph is 4-regular and has ten arc-disjoint cycles by the [all-order degree-four result](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8235380261). Together with the three digons and eight deletions this gives twenty-one.

In every other branch the three supplemental checks give a cycle of length at most four, because the arc count is exactly 67 at maximum degree four, at least 65 at maximum degree five, or at least 61 at maximum degree six. Delete this cycle, leaving at least 63 arcs. Five more deletions of lengths at most $5,5,5,6,7$ leave at least 35 arcs.

In the branches ending with at least 35 arcs, the [reconnection lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b17935b1286b59f13bebdfaf8e8bec51ccadc157/docs/research/order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition) gives four residual cycles. Counting them together with the digons and prior deletions gives twenty-one. At most two digons are covered by the [earlier split results](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8241099003) and the [full order-sixteen result](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8241536369). The loopless complement gives fifty-five cycles for degree ten at order seventeen.

The [Lean replay](SeventeenSixDigons.lean) checks the deletion arithmetic, threshold availability, monotonicity and the degree-four exceptional branch. The Codex GPT-6 older-literature agent developed the new schedules and verified the short-cycle thresholds. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

~~~sh
sh replay-cnf.sh "$cadical" "$lean" "$fresh_cnf_output"
sh replay-lean.sh "$topic_git_checkout" "$topic_mathlib_environment" "$fresh_lean_output"
~~~
