# Six-regular cycle packing reduces to orders through 30

This strengthens the [reduction through 40](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8247181391). The new reduction uses a dynamic program on distance-layer widths and requires no SAT solving. It gives all nonsplitting cases of orders 31 through 40, and all nonsplitting cases of orders 27 through 30 except where there are exactly six digons, or there are seven digons, at most twelve endpoints, and no four-cycle avoiding the digon arcs.

## An upper bound using only the layer widths

Let a nonempty balanced orientation on $n$ vertices have maximum common degree $d\le6$. Suppose it contains no cycle of length at most $g$, where $g\ge3$. Take the distance from a maximum-degree root truncated at $g$; unreachable vertices have layer $g$. By the [distance-layer proof](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/ce636ec3bbfec4127646051834c301158c0393a6/docs/research/six-regular-order-twenty-one-five-digons/README.md#bounding-arcs-by-distance-from-a-root), the widths $n_i$ sum to $n$, with $n_0=1$, $n_1=d$, $n_g\ge d$ and $n_i n_{i+1}\ge d$. The product bound follows because the $d$ predecessors of the root all lie in layer $g$, and the $d$ arcs they send into the root require at least $d$ outgoing arcs at every earlier cut by balance.

Let $T$ be the sum of the within-layer pair counts and $C$ the sum of the adjacent-layer products. The same proof bounds the arc count $m$ by $T+C+d+\lfloor(C-gd)/2\rfloor$. Indeed the forward and one-layer-backward arcs share capacity $C$. The total signed increment is zero, with $gd$ units of backward weight from the root predecessors and at least two more units for every other long backward arc. Equivalently,
$$
2m+gd\le 2T+3C+2d.
$$
The maximum-degree bound also gives $m\le nd$.

For fixed $n,d,g$, process the widths after layer one from left to right. A state records the number of widths still needed, the total remaining width, and the previous width $v$. Choosing the next width $w>0$ adds $w(w-1)+3vw$ to $2T+3C$. Require $vw\ge d$ and, at the last step, $w\ge d$. For zero steps the score is zero only when the remaining width is zero. Store one plus the largest attainable score in a feasible state, and zero for an infeasible state. The next row takes a maximum over all choices with a feasible suffix. The two initial widths contribute $d(d-1)+3d$ and the additional term $2d$ gives $d(d-1)+5d$ in total. Thus the table computes a valid arc bound for each $n,d,g$. For an infeasible full state its numerical bound is unused by any graph. Maximizing the upper bound over $d=1,\ldots,6$ and adding one gives a threshold for a cycle of length at most $g$.

[Threshold table](thresholds.tsv) lists $n$ followed by the thresholds for $g=3,\ldots,\lceil n/2\rceil$. For example when $n=40$, at least 225 arcs force length at most 11, 201 arcs force length at most 12, and 81 arcs force length at most 20. [Lean](DistanceCapacitySchedule.lean) proves the dynamic program upper-bounds every admissible score by induction, and reconstructs the table on replay. The graph argument identifies the relevant scores.

## Cycle deletion

The [weighted endpoint bound](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8245894396) forces a regular missing-arc split if $n>6b$, where $b$ is the number of digons. Otherwise it allows $k=\min(17-b,\max(0,2n-10b))$ arc-disjoint four-cycles avoiding the digon arcs, for $b\le17$. Remove the $b$ digons and those $k$ four-cycles. The Lean schedules show that $17-b-k$ further deletions using the threshold table leave at least $2n+1$ arcs at every order $27\le n\le40$, with $5\le b\le17$, except for $(b=6,n\le30)$ and $(b=7,n\le35)$. Counts $b\le4$ force a split and $18\le b\le20$ already leave at least $2n+1$ arcs on deleting the digons. If $b\ge21$ the digons suffice. The [reconnection lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b17935b1286b59f13bebdfaf8e8bec51ccadc157/docs/research/order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition) supplies four additional cycles whenever at least $2n+1$ arcs remain.

For $b=7$ and $n\le35$, if there is a four-cycle avoiding the digon arcs, delete it and the digons, then take nine further cycles by the table. If no such four-cycle exists and there are at most twelve digon endpoints, some digon component is nonisolated. It costs at least two units from the directional endpoint bound of $21$. Hence each direction has at most nine ordinary vertices and $n\le12+18=30$.

With thirteen or fourteen endpoints for seven digons, deleting the digons leaves minimum outdegree at least five except possibly at a unique degree-four vertex. In that case [copy one out-neighbor](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8247181391). Hoàng and Reed's degree-five theorem gives a directed cycle of length at most $\lceil(n+1)/5\rceil$, by projection to the orientation if needed. Delete that cycle and then take nine more cycles from the table. The Lean schedules check both nine-deletion branches. [Hoàng–Reed](https://doi.org/10.1016/0012-365X(87)90122-1) · [Sullivan, Section 2.1](https://arxiv.org/pdf/math/0605646v1)

This covers all orders 31 through 40 in the nonsplitting branch. In the splitting branch, a packing at the previous order lifts. The earlier reduction through 40 therefore reduces further to orders through 30.

The Codex GPT-6 older-literature agent developed the dynamic program and schedules. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

~~~sh
sh replay.sh "$topic_git_checkout" "$topic_mathlib_environment" "$fresh_output"
~~~
