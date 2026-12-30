# Cycle packing at degrees four and five on fifteen vertices

Every loopless four-regular digraph with fifteen vertices has at least ten pairwise arc-disjoint simple directed cycles. The degree-five bound is fifteen. The corresponding complement degrees ten and nine have bounds 55 and 45.

## A short cycle at 38 arcs

In a balanced oriented graph on fifteen vertices with at least 38 arcs, choose a shortest directed cycle of length $g$. It is chordless. If $8\le g\le10$, the $15-g$ exterior vertices induce an acyclic graph, since they are fewer than $g$. Relabel the exterior vertices in topological order. This gives $2^{21}$, $2^{15}$ and $2^{10}$ possible sets of exterior arcs respectively.

For an exterior vertex $v$, let $I_v$ denote the vertices of the cycle sending an arc to $v$ and $O_v$ the vertices of the cycle receiving an arc from $v$. The difference $|I_v|-|O_v|$ equals its exterior outdegree minus indegree. If there is an exterior path of length $\ell$ from $u$ to $v$ with $\ell+2<g$, every pair in $I_u\times O_v$ has positive forward distance at most $\ell+2$ around the cycle. Indeed the outside path and the return path on the cycle would otherwise form a shorter directed cycle. The checks enumerate the disjoint nonempty crossing sets for each possible short path length and verify that their sizes sum to at most $\ell+3$. In particular, an exterior vertex with both types of crossing has at most three such arcs.

The first executable scans all topologically ordered exterior graphs and their crossing-size possibilities. The necessary constraints bound the numbers of arcs by 39, 34 and 30 respectively. Only girth eight can survive the 38-arc threshold. The second executable checks the actual crossing sets and balance at every cycle vertex in each of the 108 surviving exterior digraphs and crossing-size vectors. None is realizable. It computes pairwise exclusions for the optional mixed vertices and then tries each surviving set of optional choices. Each exclusion comes from a monotone two-vertex crossing bound. Checking both counts directly with the masks enforces the exact conditions at the final step. [Size-only replay](check_girth.rs) · [Crossing-mask replay](check_girth_eight.rs) · [Observed results](girth-replay.log)

For $g\ge11$, at most four vertices lie outside the cycle. A mixed exterior vertex has at most three crossing arcs. An exterior vertex whose crossings all have the same direction also has at most three, since it needs an equal number of opposing arcs inside the exterior. Thus with $p=15-g$ there are at most $g+3p+\binom p2\le29$ arcs. This proves the short-cycle bound at 38 arcs.

## Cycle packing after the digon deletion

In a balanced oriented graph on fifteen vertices, at least 31 arcs guarantee four cycles. The [local reconnection argument](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b17935b1286b59f13bebdfaf8e8bec51ccadc157/docs/research/order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition) shows that a decomposition with the greatest possible number of cycles, when that number is three, has at most as many vertices on all three cycles as vertices on exactly one. If the partition has the greatest possible number of cycles, it covers every arc, because balance ensures a directed cycle in any nonempty remainder. Write $n_i$ for the number of vertices lying on $i$ cycles. Then the total arc count satisfies $n_1+2n_2+3n_3\le2(n_1+n_2+n_3)\le30$. At most two cycles likewise account for at most 30 arcs.

If at most two digons occur, the digon endpoints number at most four. The previous split criterion applies at order fifteen since $3\cdot4<15$. Split a vertex outside all digons by matching absent arcs between its in- and out-neighbors, preserving degree four and avoiding loops. The [order-fourteen packing theorem](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8234389093) supplies ten cycles in the smaller graph, and the split lifting theorem transfers them back. Lean checks the implication from the order-fourteen bound to this case at order fifteen. [Lean split reduction](FifteenDegreeFour.lean)

Now suppose there are $b\ge3$ digons. Their removal leaves $60-2b$ arcs in a balanced oriented graph. For $b=3$, successively delete three cycles of length at most seven, starting with at least 54, 47 and 40 arcs. At least 33 arcs remain for four more cycles and the total reaches ten. For $b=4$, delete two such cycles, at 52 and 45 arcs or more, leaving at least 38. For $b=5$, delete one at 50 arcs or more, leaving at least 43. For $6\le b\le9$, the $60-2b\ge42$ remaining arcs already provide four cycles. Ten digons suffice directly. Lean checks the arc and cycle counts and all short-cycle thresholds. [Lean arithmetic](FifteenDegreeFour.lean)

The [loopless complement identity](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2) transfers the degree-four claim to degree ten on fifteen vertices. The earlier [Lean reduction for fifteen-vertex tournaments](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8224785314) also now applies unconditionally, by the fourteen-vertex packing theorem. This gives 28 cycles for fifteen-vertex regular tournaments.

## Replay

The pinned topic repository must contain the earlier proof commits named in the script. With the topic's pinned Mathlib build, run the original commands for the two finite checks and for the new Lean module.

~~~sh
sh replay.sh "$topic_checkout" "$topic_mathlib_environment" "$fresh_work"
~~~

[Observed Lean compilation and kernel replay](lean-verification.log)

The Codex GPT-6 older-literature agent developed the order-fifteen short-cycle verification, applied the preceding split and reconnection lemmas, and verified the new reduction. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

## Higher degrees

The [short-cycle density supplement](density/README.md) proves the complete degree-five and degree-nine cases. It also covers degree six with at least four digons, degree seven with at least ten digons and their corresponding complement cases.
