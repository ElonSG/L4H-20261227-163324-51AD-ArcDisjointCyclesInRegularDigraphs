# Five-regular cycle packing with six digons at further orders

For five-regular digraphs with exactly six digons, the fifteen-cycle bound holds at orders sixteen through twenty and twenty-three through twenty-six. Combined with the [earlier density bound at orders at least twenty-seven](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8236039887) and the established orders through fifteen, this leaves orders twenty-one and twenty-two for this digon count.

## A short cycle when the exterior has at most eight vertices

Consider a balanced oriented graph on $n\ge16$ vertices with at most five arcs entering and leaving each vertex. Let $g$ be its directed girth and fix a shortest cycle, with $p=n-g$ vertices outside it. For an exterior vertex let $a,b$ count its crossings from and to the cycle. When both are nonzero, $a+b\le3$. For a path in the exterior of length $s$ with $s+2<g$, the sizes of the incoming crossing set of the starting vertex and the outgoing crossing set of the endpoint sum to at most $s+3$ if both are positive. These are the [shortest-cycle crossing bounds](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/8ef8389cba6712a453f9ecd2bb87ac96b49672f6/docs/research/five-regular-two-step-density/README.md#crossing-counts-along-paths), with the same interval argument for any $s+2<g$.

For $p\le4$, a vertex with one-way crossings has at most three, since the opposing exterior arcs have at most three endpoints. Thus there are at most $g+3p+\binom{p}{2}\le n+14$ arcs. For $5\le p\le8$ and $g>p$, the exterior has no directed cycle, so its vertices can be given a topological order. The executable enumerates every subset of the forward pairs in this order. For each vertex, the difference between its two crossings equals the difference of the two exterior degrees in the opposite order. This fixes the crossing sizes up to adding one to both when the result is mixed, because a mixed vertex has at most three crossings in total. The program tries every such addition permitted by the degree cap and checks the crossing constraints from all shortest exterior paths. The upper bounds for the number of exterior internal arcs plus crossings at exterior orders five through eight are $20,26,33,40$. For the exterior of order eight, it checks the weaker path conditions at directed girth eight and nine separately and at ten for all larger girths, where every exterior path has length at most seven. [Rust enumeration](ExteriorBound.rs) · [Observed exclusions](exterior.log)

The only possible $p\le8\$ with $g\le p$ at these orders is $p=g=8$. If the exterior contains a directed cycle then that cycle uses all eight exterior vertices and has no chord. Its exterior degrees are balanced so the crossings at each of its vertices have equal sizes and total at most two. The total arc count is then at most 32. If it has no cycle, the girth-eight DAG enumeration applies. This proves that at least $n+33$ arcs force $g\le n-9$.

## Five finite short-cycle thresholds

On sixteen vertices, at least 63 arcs force a cycle of length at most five. On seventeen through twenty vertices, at least 67, 72, 77 and 88 arcs respectively force a cycle of length at most six. For each assertion, the maximum degree in either direction is four or five by the arc count, and is five at order twenty. Normalize a maximum-degree vertex and its two disjoint neighbor sets, then require balance and the given arc count. The adjacency word can be taken lexicographically least among relabelings within its fixed predecessor, successor and nonneighbor blocks.

The initial generator propagates directed paths of each length from one to the stated limit minus one. If such a path closes via one more arc, the formula forbids that closure. The compact version at orders nineteen and twenty propagates only up to half the limit, rounded up. It forbids pairs of opposite paths of lengths summing to at most the limit. Any short simple cycle admits such a division. Conversely, in a graph meeting the girth restriction, assigning each layer's bits to actual walks with distinct endpoints satisfies the path and closing clauses, since a closed short walk would contain a short simple cycle. The compact version also counts arcs by adding each vertex's degree threshold bits. Thus each normalized counterexample would satisfy its formula. CaDiCaL returned UNSAT in all nine cases, and Lean 4.35.0 Std checked each LRAT certificate. [Initial generator](GenerateShortCycle.rs) · [Compact generator](GenerateShortCycleCompact.rs) · [Input digests](cnf-sha256.tsv) · [Verified cases](verification.tsv)

## Applying the bounds

Begin by removing the six digons, leaving $5n-12$ arcs. Use the thresholds above, the [two-step shortest-cycle estimate](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8236310058), and the [previous thresholds at orders sixteen through eighteen](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/899dcdd947ccb1b61dc1edd2480db41ab4db39b6/docs/research/four-regular-all-orders/README.md#orders-sixteen-through-eighteen-and-the-induction) to remove five cycles.

| Order | Upper bounds for the five deleted lengths | Residual arcs at least |
| ---: | --- | ---: |
| 16 | 5, 5, 7, 7, 8 | 36 |
| 17 | 6, 6, 8, 8, 9 | 36 |
| 18 | 6, 6, 9, 9, 10 | 38 |
| 19 | 6, 6, 9, 10, 10 | 42 |
| 20 | 6, 8, 10, 11, 11 | 42 |
| 23 | 8, 10, 11, 13, 14 | 47 |
| 24 | 8, 10, 12, 14, 15 | 49 |
| 25 | 9, 10, 12, 14, 16 | 52 |
| 26 | 9, 11, 13, 15, 17 | 53 |

The length bounds are nonincreasing as the available arc count increases, so any saving in a deletion only strengthens the subsequent stage. Lean verifies the arithmetic of all nine rows. At least $2n+1$ arcs remain in each case, so the [local reconnection lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b17935b1286b59f13bebdfaf8e8bec51ccadc157/docs/research/order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition) supplies four more cycles. The six digons, five deleted cycles and four residual cycles give fifteen in total. The loopless complement identity gives the corresponding degree-$(n-6)$ result.

~~~sh
sh replay.sh "$cadical" "$lean" "$topic_mathlib_environment" "$fresh_work"
~~~

The Codex GPT-6 older-literature agent developed the exterior enumeration, verified the shortest-cycle formulas and derived the new cases. Original additions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
