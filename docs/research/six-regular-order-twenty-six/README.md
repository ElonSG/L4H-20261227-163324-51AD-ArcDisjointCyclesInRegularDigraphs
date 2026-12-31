# Six-regular cycle packing on twenty-six vertices

Every loopless six-regular digraph without parallel arcs on twenty-six vertices has twenty-one pairwise arc-disjoint simple directed cycles. Its loopless complement gives 190 cycles at degree nineteen. The [finite reduction](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8246361571) then leaves orders 27 through 41.

## Short cycles from distance layers

For a balanced orientation of order twenty-six with maximum common degree at most six, the following arc counts suffice for the indicated directed cycles.

| Arcs at least | Length at most | Certified cases |
| ---: | ---: | ---: |
| 92 | 7 | 1,840 |
| 64 | 11 | 175 |

The [distance-layer proof](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/ce636ec3bbfec4127646051834c301158c0393a6/docs/research/six-regular-order-twenty-one-five-digons/README.md#bounding-arcs-by-distance-from-a-root) applies to a maximum-degree root of common degree $d$. For a graph without cycles of length at most $g$, assign layer widths $n_i$ by distance from that root truncated at $g$. The widths sum to twenty-six and satisfy $n_0=1$, $n_1=d$, $n_g\ge d$, and $n_i n_{i+1}\ge d$. With $C$ the sum of adjacent-layer products and $T$ the sum of within-layer pair counts, balance bounds the arc count above by $T+C+d+\lfloor(C-gd)/2\rfloor$.

The [Lean enumeration](TwentySix.lean) computes all 2,015 eligible profiles. The [first generator](DistanceLayers.rs) labels the distance layers, fixes the root arcs, requires balance and the degree cap, and excludes the short cycles by path constraints. The [refined generator](DistanceLayersWithCuts.rs) requires exact cut balance and a predecessor in the previous layer for each intermediate vertex at distance at least two. Both are necessary for a balanced orientation with the asserted distances. The graph-to-formula correspondence is described in the [order-twenty-three proof](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8245039348). Lean 4.35.0 Std verified every LRAT certificate and the replay of the input generators matched every DIMACS digest. [Cases](distance-cases.tsv) · [Input hashes](sha256.txt) · [Verification records](verification.tsv)

## Packing on twenty-six vertices

With at most four digons, the [weighted split bound](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8245894396) gives a regular split, because $26>6b$ for $b\le4$. Use the [result at order twenty-five](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8245998053) and lift its packing.

Suppose there are exactly five digons and no split. The weighted bound $2n\le6b+2r+k$ with at most ten endpoints gives $k\ge2$. Remove five digons and two of the arc-disjoint four-cycles avoiding the digon arcs. Then at least 138 arcs remain. Make seven deletions of cycles of length at most seven and three of length at most eleven. The successive lower bounds before the last three deletions are 89, 78 and 67, leaving at least 56 arcs.

For $6\le b\le17$, remove the digons and make $17-b$ shortest-cycle deletions using the two thresholds. Each schedule leaves at least 53 arcs. For $18\le b\le20$, removing the digons alone leaves at least 116 arcs. In all these cases the [reconnection lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b17935b1286b59f13bebdfaf8e8bec51ccadc157/docs/research/order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition) supplies four further cycles. Counting the deleted cycles gives at least twenty-one. At least twenty-one digons already supply the packing.

The Codex GPT-6 older-literature agent developed the cycle schedule and verified the profile enumeration and certificates. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

~~~sh
sh replay-cnf.sh "$cadical" "$lean" "$fresh_cnf_output"
sh replay-lean.sh "$topic_git_checkout" "$topic_mathlib_environment" "$fresh_lean_output"
~~~
