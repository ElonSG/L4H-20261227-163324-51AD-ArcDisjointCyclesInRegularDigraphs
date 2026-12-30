# Ten arc-disjoint cycles in every four-regular digraph

Every finite loopless digraph without parallel arcs in which each vertex has indegree and outdegree four contains at least ten pairwise arc-disjoint simple directed cycles. Its loopless complement gives the conjectured packing bound at degree $n-5$ on $n$ vertices.

## A length bound for shortest cycles in balanced orientations

If a balanced oriented graph on $n$ vertices has maximum degree at most four and $m>0$ arcs, let $C$ be a shortest directed cycle of length $g$. The cycle is chordless, since any extra arc between its vertices closes a shorter directed cycle. Let $p=n-g$. There are equally many arcs from $C$ to its exterior and in the other direction. This follows by summing the equality of incoming and outgoing degrees on either side. Call their common count $c$ and write $h$ for the number of arcs internal to the exterior.

For an exterior vertex with both kinds of crossing arc, each pair comprising an entering and a leaving arc joins vertices $a,b$ of $C$ with positive forward distance at most two. A larger distance would close a shorter cycle via the exterior vertex, and equal endpoints would give a digon. Each crossing set has at most two members by fixing a vertex of the other set. If both sets had two members, the two different pairs of consecutive successors of the entering vertices would coincide. On a cycle of length at least three these pairs are all distinct. So such a mixed exterior vertex has at most three crossing arcs. A vertex whose crossings are in just one direction has at most four by the degree cap. Thus $2c\le4p$.

The exterior's total outdegree is $h+c\le4p$. Counting all arcs gives
$$
m=g+h+2c\le g+6p=6n-5g.
$$
After deleting $C$, the residual arc count $m'$ therefore satisfies $5m'\ge6m-6n$. The remaining graph is balanced, oriented and still has maximum degree at most four. [Lean crossing and arc inequalities](AllOrdersFour.lean)

## Many digons

After removing $b$ digons, the remaining graph is balanced and oriented with $4n-2b$ arcs. At least $2n+1$ arcs in a balanced oriented graph guarantee four cycles. The [local reconnection argument](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b17935b1286b59f13bebdfaf8e8bec51ccadc157/docs/research/order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition) gives an injection from the vertices in all three cycles of a maximum three-cycle decomposition into the vertices in exactly one. The decomposition then has at most $2n$ arcs. A decomposition with fewer cycles also uses at most $2n$ arcs.

At $b=3$ and $n\ge21$, apply the shortest-cycle bound three times. The respective lower bounds in the three residuals are $(18n-36)/5$, $(78n-216)/25$ and $(318n-1296)/125$. Each initial residual is positive, and the final bound is at least $2n+1$. At $n=19$ and $20$ the integer upper bounds on the three deleted lengths are respectively $(8,10,12)$ and $(9,11,13)$, leaving at least 40 and 41 arcs. These meet $2n+1$.

At $b=4$ and $n\ge19$, two applications leave at least $(78n-288)/25\ge2n+1$ arcs. At $b=5$, one application leaves at least $(18n-60)/5\ge2n+1$ arcs. At $6\le b\le9$ the initial residual already has at least $2n+1$ arcs. At least ten digons supply the packing directly. In each case the remaining four cycles and the previously deleted cycles give ten.

## Orders sixteen through eighteen and the induction

At order sixteen, at least 42 arcs in a balanced orientation force a directed cycle of length at most eight. At order seventeen, at least 44 arcs force a cycle of length at most nine. At order eighteen, at least 47 arcs force a cycle of length at most ten. To prove these, for order $n$ and directed girth $g$, the exterior is acyclic whenever $n-g<g$. With seven, six and five exterior vertices, enumerate every topologically ordered exterior graph and check the necessary crossing-size conditions using the [fixed earlier method](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/tree/77fcd86ddaf53c3a245dfa8a2a5ad348bcb07140/docs/research/order-fifteen-degree-four-five). The observed bounds are as follows.

| Order | Girth with seven, six and five exterior vertices | Arc upper bounds |
| ---: | --- | --- |
| 16 | 9, 10, 11 | 40, 35, 31 |
| 17 | 10, 11, 12 | 41, 36, 32 |
| 18 | 11, 12, 13 | 42, 37, 33 |

When the exterior has at most four vertices, each exterior vertex has at most three crossing arcs by the same mixed/one-way count using the exterior size. Then $g+3p+\binom p2\le n+14$ suffices. This gives all three short-cycle thresholds.

For $b=3,4,5$ on sixteen or seventeen vertices, delete $6-b$ cycles of length at most eight or nine respectively. The tightest case is $b=3$. At order sixteen its deletion stages have at least 58, 50 and 42 arcs, leaving at least 34. At order seventeen the values are 62, 53 and 44, leaving at least 35. When $n=18$ and $b=3$, the general degree-four bound makes the first deleted cycle no longer than eight, leaving at least 58 arcs. Then delete two cycles of length at most ten from at least 58 and 48 arcs, leaving at least 38. At order eighteen the cases $b=4$ and $b=5$ satisfy the preceding two- and one-step density inequalities already. The $b\ge6$ cases work directly as above. [Short-cycle replay](check_girth.rs) · [Observed results](girth-replay.log)

If $b\le2$, at most four vertices meet a digon. At order at least thirteen the [ordinary-vertex split theorem](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8232513835) supplies a vertex avoiding all digons that can be split down to the previous order. The missing arcs restore degree four and the selected cycles lift. This proves the inductive step at all larger orders. The base through order fifteen follows from the [order-nine and smaller result](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8206743356) and the order-by-order results at [ten](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8208249962), [eleven](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8229730568), [twelve](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8229927101), [thirteen](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8231304421), [fourteen](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8234389093), and [fifteen](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8234718478).

The earlier [complement identity](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2) transfers the result to whenever the complement has degree four. This gives the degree-four family and its complements at arbitrary orders in Alon, McDiarmid and Molloy's Conjecture 1. [Original formulation](https://web.math.princeton.edu/~nalon/PDFS/cycles6.pdf#page=1)

The Codex GPT-6 older-literature agent developed the arbitrary-order shortest-cycle and deletion proof, extended the earlier split reductions and verified the exceptional orders. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
