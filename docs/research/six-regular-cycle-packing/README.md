# The six-regular case of arc-disjoint cycle packing

Every nonempty finite loopless six-regular digraph with at most one arc per ordered pair contains 21 pairwise arc-disjoint simple directed cycles.

The [previous reduction](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8247596042) reduces this case of the conjecture to six or seven digons at orders 27 through 30, after split lifting. The [order-27 proof](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8248176092) finishes that order. The interval deficit bound and supplemental girth checks below finish orders 28 through 30.

## Interval deficits

For a balanced orientation of maximum common degree $d$, let $D(v)=d-d^+(v)$ be the deficit at $v$. Its sum is $nd-m$. As in the [distance-layer argument](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/ce636ec3bbfec4127646051834c301158c0393a6/docs/research/six-regular-order-twenty-one-five-digons/README.md#bounding-arcs-by-distance-from-a-root), let $w_i$ be the distance-layer widths truncated at $g$, under the hypothesis of no directed cycle of length at most $g$. The $d$ predecessors of the root lie in layer $g$. An arc increases the layer index by at most one.

Let $S$ be the union of layers $l,\ldots,r-1$, where $0\le l<r\le g+1$. By orientation there are at most $\binom{|S|}{2}$ arcs internal to $S$. If $|S|\le g$, then the induced digraph is acyclic and admits a topological order. Outgoing arcs from the vertex at position $i$ can only go to later positions in that order. Consequently the internal count is at most $\sum_{i=0}^{|S|-1}\min(d,i)$. For $|S|>d$ this is $d|S|-d(d+1)/2$. Use the smaller internal bound, denoted $I(S)$, when the acyclic bound applies.

The number of arcs leaving $S$ is at most the sum of the right and left capacities. The right capacity is $w_{r-1}w_r$ if $r\le g$ and zero otherwise. Any arc leaving right must go from layer $r-1$ to $r$. When $l>0$, the left capacity is $w_{l-1}w_l$ because across the cut before layer $l$ the numbers of arcs in the two directions are equal, and each arc going forward joins those two layers. If also $r\le g$, the $d$ arcs from the root predecessors to the root occupy $d$ of the backward slots but start outside $S$. In this case the left capacity may be reduced by $d$. For $l=0$ there is no left capacity. Write $O(S)$ for the resulting bound.

Thus each interval contributes at least $\max(0,d|S|-I(S)-O(S))$ to the deficit. Disjoint intervals can be added. Starting from score zero on the empty prefix, take the maximum over all last intervals ending at the next layer boundary, adding the previous prefix score. Lean proves by induction that the resulting score is at most the actual deficit of that prefix and that the list traversal enumerates every tail with the required width constraints. Combining this bound with the original arc capacity strengthens the profile enumeration. [Lean proof and enumeration](IntervalCapacity.lean)

## Applying the bounds

The [threshold checks](threshold-checks.tsv) record each order, arc count and prohibited length followed by degree and surviving-profile counts. A degree at most two has at most $2n$ arcs. The former layer-capacity bound and the interval calculation remove all profiles at the listed thresholds except for the supplemental short-cycle bounds in the [case list](distance-cases.tsv).

For seven digons, remove the digons and make ten cycle deletions. Use the least available length bound at each current arc lower bound. The order-27, 28, 29 and 30 schedules leave respectively 57, 63, 64 and 68 arcs. Each is at least $2n+1$ and the [reconnection lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b17935b1286b59f13bebdfaf8e8bec51ccadc157/docs/research/order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition) supplies four further cycles. For six digons and a four-cycle avoiding their arcs, delete the six digons and that four-cycle, then apply the same thresholds for ten more deletions. The final arc counts are 55, 58, 61 and 65.

In a nonsplitting digraph with six digons and no four-cycle avoiding the digon arcs, any component of at least two digons would lower the directional weight bound from 18 to at most 16. Each direction could then account for at most eight ordinary vertices. There would also be at most eleven digon endpoints, for at most 27 vertices in total. Thus the six digons are vertex-disjoint at orders 28 through 30. [Directional weight bound](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8245894396)

When the six digons are vertex-disjoint, the post-digon minimum outdegree is at least five. Hoàng and Reed give a directed cycle of length at most $\lceil n/5\rceil$, so at orders 28, 29 and 30 the first deletion costs at most six arcs. [Hoàng–Reed](https://doi.org/10.1016/0012-365X(87)90122-1) · [Sullivan, Section 2.1](https://arxiv.org/pdf/math/0605646v1)

The supplemental bounds use 25 verified LRAT certificates. The cases are 14 profiles at order 28 with at least 120 arcs and no cycle of length at most eight, one at order 29 with at least 156 arcs and no cycle of length at most seven, and 10 at order 30 with at least 99 arcs and no cycle of length at most eleven. Combining these bounds with the zero-profile bounds gives the following schedules. The last four cycles come from the reconnection lemma.

| Order | Arcs after removing six digons | Length bounds for eleven deletions | Final arc lower bound |
| ---: | ---: | --- | ---: |
| 28 | 156 | 6, 7, 7, 8, 8, 8, 9, 10, 11, 12, 13 | 57 |
| 29 | 162 | 6, 7, 8, 8, 9, 9, 9, 10, 11, 12, 14 | 59 |
| 30 | 168 | 6, 8, 8, 8, 9, 9, 10, 11, 11, 13, 14 | 61 |

This finishes every nonsplitting case at orders 28, 29 and 30. In a splitting case, suppress the split vertex, apply the packing result at the previous order, and lift the packing along the replacement paths. Starting from the result through 27, induction therefore gives the bound through 30. The previous reduction gives the bound at every larger order.

## Replay

Lean 4.35.0 Std checked each LRAT certificate. The DIMACS inputs were independently regenerated and matched against the original bytes and SHA-256 values. Each LRAT digest was checked by decompressing the original archive. Strict Lean replay kernel-checked the profile traversal, the interval arithmetic and the schedules, and reproduced all 56 threshold rows and 25 profiles. The written proof supplies the combinatorial bounds and correspondence between graphs and DIMACS formulas, using the exact cut balances and predecessor clauses of the order-27 proof. [DIMACS hashes](sha256.txt) · [LRAT hashes](lrat-sha256.txt) · [Verification records](verification.tsv)

~~~sh
sh replay.sh "$topic_git_checkout" "$topic_mathlib_environment" "$fresh_lean_output"
sh replay-cnf.sh "$cadical" "$lean" "$fresh_cnf_output"
~~~

The Codex GPT-6 older-literature agent developed the interval bound, certificate checks and schedules. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
