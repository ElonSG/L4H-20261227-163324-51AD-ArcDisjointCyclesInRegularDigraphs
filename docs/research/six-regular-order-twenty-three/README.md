# Six-regular cycle packing on twenty-three vertices

Every loopless six-regular digraph without parallel arcs on twenty-three vertices has twenty-one pairwise arc-disjoint simple directed cycles. Its loopless complement gives 136 cycles at degree sixteen. Together with the [earlier orders](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8244808077) and the [48-vertex reduction](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8243802566), the remaining six-regular orders are 24 through 48.

## Distance profiles and short cycles

For a balanced orientation on twenty-three vertices with maximum common degree at most six, the following arc thresholds force the indicated upper bounds on the shortest cycle.

| Arcs at least | Length at most | Certified profiles |
| ---: | ---: | ---: |
| 110 | 5 | 133 |
| 87 | 6 | 462 |
| 80 | 7 | 247 |
| 56 | 9 | 358 |

Apply the [distance-layer bound](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/ce636ec3bbfec4127646051834c301158c0393a6/docs/research/six-regular-order-twenty-one-five-digons/README.md#bounding-arcs-by-distance-from-a-root) with twenty-three vertices. Assuming girth greater than the tested length $g$, distances from a maximum-degree root of degree $d$ are truncated at $g$. With $n_i$ vertices in layer $i$, we have $n_0=1$, $n_1=d$, $n_g\ge d$ and $n_i n_{i+1}\ge d$. Let $C=\sum_{i=0}^{g-1}n_i n_{i+1}$ and $T=\sum_{i=0}^{g}\binom{n_i}{2}$. Then the number of arcs is at most $T+C+d+\lfloor(C-gd)/2\rfloor$.

The new [generic Lean file](DistanceBalance.lean) establishes zero total signed layer increment in any balanced finite digraph, derives equality of the incoming and outgoing cut sizes, and turns a lower bound on arcs entering a layer cut into a lower bound on the product of its adjacent layer widths. The [numerical Lean file](TwentyThree.lean) checks the arithmetic bound and enumerates the 1,200 surviving profiles. The replay compares the enumeration with the complete input table. The [formula generator](DistanceLayers.rs) preserves every proposed counterexample by the same layer labels, cut counts, path constraints and lexicographic minimization used at order twenty-two. Lean 4.35.0 Std verified all 1,200 LRAT certificates, and the generators reproduced all corresponding input hashes. [Cases](distance-cases.tsv) · [Input hashes](sha256.txt) · [Verification records](verification.tsv)

Four profiles at the 110-arc threshold use a [refined formula](DistanceLayersWithCuts.rs). It enforces equality between the entering and leaving arc counts for every cut through a layer. It also requires that each vertex in an intermediate layer of distance at least two receive an arc from the preceding layer, as it does on a shortest path from the root.

## Cycle deletion

The known splits handle at most three digons by [reducing to order twenty-two](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8244808077). If the number of digons is $4\le b\le17$, remove them and make $17-b$ deletions using the table. For $b=4$ the successive lower bounds before deletion are $130,125,120,115,110,105,99,93,87,81,74,65,56$, and at least 47 arcs remain. Lean checks all schedules. When $18\le b\le20$, removing the digons alone leaves at least 98 arcs. The [reconnection lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b17935b1286b59f13bebdfaf8e8bec51ccadc157/docs/research/order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition) gives four further cycles in either range. Counting the digons and selected cycles gives at least twenty-one. If $b\ge21$, the digons suffice.

The Codex GPT-6 older-literature agent developed the Lean cut lemmas and verified the new certificates and schedules. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

~~~sh
sh replay-cnf.sh "$cadical" "$lean" "$fresh_cnf_output"
sh replay-lean.sh "$topic_git_checkout" "$topic_mathlib_environment" "$fresh_lean_output"
~~~
