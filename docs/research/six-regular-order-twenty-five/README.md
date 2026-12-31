# Six-regular cycle packing on twenty-five vertices

Every loopless six-regular digraph without parallel arcs on twenty-five vertices has twenty-one pairwise arc-disjoint simple directed cycles. Its loopless complement gives 171 cycles at degree eighteen. The remaining six-regular cases lie at orders 26 through 44 by the [finite reduction](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8245725368).

## Distance profiles and short cycles

In a balanced orientation on twenty-five vertices with maximum common degree at most six, the following arc thresholds bound the shortest directed cycle.

| Arcs at least | Length at most | Certified cases |
| ---: | ---: | ---: |
| 111 | 6 | 265 |
| 98 | 7 | 996 |
| 61 | 10 | 575 |

The [distance-layer argument](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/ce636ec3bbfec4127646051834c301158c0393a6/docs/research/six-regular-order-twenty-one-five-digons/README.md#bounding-arcs-by-distance-from-a-root) applies to the distances from a maximum-degree vertex of degree $d$, truncated at the forbidden cycle length $g$. The widths $n_i$ satisfy $n_0=1$, $n_1=d$, $n_g\ge d$, and $n_i n_{i+1}\ge d$. Their sum is twenty-five. The arc count is at most $T+C+d+\lfloor(C-gd)/2\rfloor$ where $T$ counts all within-layer unordered pairs and $C$ sums the adjacent-layer products. The [general Lean cut lemmas](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/0df739c1683b0f25f799c7667fa638754485f82b/docs/research/six-regular-order-twenty-three/DistanceBalance.lean) give the cut size and signed weight identities.

The [Lean enumeration](TwentyFive.lean) checks the arithmetic and produces the 1,836 eligible profiles. The [generator](DistanceLayers.rs) labels vertices by truncated distance from the root, fixes the arcs at the root, imposes the degree cap and balance, and excludes short cycles with path clauses. The [refined generator](DistanceLayersWithCuts.rs) also imposes exact cut balances and requires a predecessor in the previous layer at every intermediate distance. The graph-to-formula arguments are the same as at [order twenty-three](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8245039348). Lean 4.35.0 Std verified all 1,836 LRAT certificates, and the generators reproduced every DIMACS input hash. [Cases](distance-cases.tsv) · [Input hashes](sha256.txt) · [Verification records](verification.tsv)

## Splits and a four-cycle at small digon counts

The [weighted endpoint theorem](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8245894396) gives a regular missing-arc split whenever $n>6b$. Thus at most four digons force a split at order twenty-five. At exactly five digons, assume there is no split and no four-cycle avoiding the digon arcs. The same argument gives $2(a_i+c_i)\le3b=15$ for each of the two Hall directions, so each direction accounts for at most seven ordinary vertices. The at most ten digon endpoints then give $n\le24$, a contradiction. This proves the required four-cycle in the five-digon case.

## Cycle deletion on twenty-five vertices

At most four digons lift the order-twenty-four result along a split. At five digons, either a split works or we remove the five digons and the four-cycle just proved. At least 136 arcs remain. Make eleven deletions by the table, with successive arc lower bounds $136,130,124,118,112,106,99,92,82,72,62$, leaving at least 52 arcs.

For $6\le b\le17$ digons remove them and make $17-b$ shortest-cycle deletions by the table. Lean verifies that each schedule leaves at least 51 arcs. When $18\le b\le20$, deleting the digons alone leaves at least 110 arcs. The [reconnection lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b17935b1286b59f13bebdfaf8e8bec51ccadc157/docs/research/order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition) supplies four residual cycles in all these cases. Counting the other deleted cycles gives twenty-one. At least twenty-one digons already supply the packing.

The Codex GPT-6 older-literature agent verified the certificates and schedules. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

~~~sh
sh replay-cnf.sh "$cadical" "$lean" "$fresh_cnf_output"
sh replay-lean.sh "$topic_git_checkout" "$topic_mathlib_environment" "$fresh_lean_output"
~~~
