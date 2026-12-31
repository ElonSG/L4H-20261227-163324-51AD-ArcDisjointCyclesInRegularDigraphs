# A finite reduction through order 22 for five-regular cycle packing

The fifteen-cycle conjecture for loopless five-regular digraphs reduces to orders at most 22. The new case is order 23 with exactly five digons. If the digons intersect, an ordinary vertex always admits a regular missing-arc split. If they are disjoint, either there is such a split or three short cycles obtained from the Hall obstructions give a direct packing together with the density bounds.

Use the Hall classes and witness groups from the [previous reductions](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/c1959cdcd46f55845efdf0b91180f0504e4f5496/docs/research/five-regular-reduction-through-23/README.md). Write $D$ for the digon endpoint set, $r=|D|$, and call other vertices ordinary. Suppose no ordinary vertex can split. Let $a_1,a_2$ be the counts of unbalanced ordinary centers in the classes $A,B$, and let $c$ be the number of balanced centers in $C$. As before, select two digon endpoints on each Hall shore of every balanced center.

## No balanced center uses a triple group

Take a triple group for $A$. The endpoints $p,q$ are the incoming witnesses of ordinary $x\in A$, and $x,z$ are the witnesses of ordinary $w\in A$. The out-neighborhood of $p,q$ is $T_x\cup\{x\}$ for the four-point outgoing shore $T_x$ at $x$. The out-neighborhood $Z$ of $x,z$ has size five and contains $T_x\cup\{w\}$. The center $w$ points to every vertex of $Z\setminus\{w\}$.

If a balanced center $s$ selects one of $p,q,z$ as an incoming witness, then $s\in Z\setminus\{w\}$. Its three-point outgoing shore $T_s$ is contained in $Z\cup\{x\}$ because its selected endpoint sends to all of $T_s$. Both $x$ and $w$ point to $s$, so $T_s$ contains neither $x$ nor $w$, since $s$ is ordinary. In particular, $T_x$ and $T_s$ are subsets of the same five-point set $Z$. Their intersection therefore contains at least two points. Each receives from $p,q$ because it lies in $T_x$, from $x,z$ because it lies in $Z$, from $w$ because it lies in $Z\setminus\{w\}$, and from $s$ because it lies in $T_s$. These six distinct predecessors are impossible. This extends the [earlier triple exclusion](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/d7ae16c1ba9b3564d95e213ea6c01bf8bb98ecb5/docs/research/five-regular-reduction-through-24/README.md#a-zero-allowance-for-three-endpoint-groups) to every digon topology.

By reversal, triple groups for $B$ also have zero selected incidences. Thus the [group-count argument](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/d7ae16c1ba9b3564d95e213ea6c01bf8bb98ecb5/docs/research/five-regular-reduction-through-24/README.md#counting-groups-and-incidences) gives $2a_i-t_i\le r$ and $c+a_i+t_i\le r$ for both sides in every topology, where $t_i$ counts the triple groups for side $i$. Consequently $2n\le5r$. For five digons that intersect we have $r\le9$, so $2n\le45$ and order 23 requires a split. At most four digons give $r\le8$, which also requires a split at order 23.

## Disjoint digons give three four-cycles before the density argument

With five disjoint digons, write $g_i=10-2a_i+t_i$ and $e_i=10-c-a_i-t_i$. These quantities are nonnegative. The [previous path construction](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/c1959cdcd46f55845efdf0b91180f0504e4f5496/docs/research/five-regular-reduction-through-23/README.md#disjoint-digons-give-a-packing) gives up to fifteen arc-disjoint four-cycles, losing at most
$$
g_1+g_2+\min(g_1+3t_1+2e_1,\ g_2+3t_2+2e_2)
$$
of the cycle slots. At order 23, $a_1+a_2+c=13$. Lean checks from these identities that the loss is at most twelve. This gives three arc-disjoint four-cycles in addition to the five digons. Deleting those eight cycles leaves a balanced oriented graph of maximum degree at most five with exactly $93$ arcs.

At least 93 arcs on 23 vertices give girth at most ten by the [two-step girth bound](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/8ef8389cba6712a453f9ecd2bb87ac96b49672f6/docs/research/five-regular-two-step-density/README.md#exterior-weights) $236m+1319g\le1555n$. Deleting a shortest cycle then leaves at least $83$ arcs, so the same bound gives girth at most twelve for the next deletion. At least $71$ arcs remain after these two deletions. If the next shortest cycle has length at least fourteen, it has at most nine exterior vertices, and the graph has at most $n+37$ arcs by the [exterior crossing estimates](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/0d874717f86b1176b4b5add4a512afb21fd542c7/docs/research/five-regular-six-digons-all-orders/README.md#nine-vertices-outside-a-shortest-cycle). Indeed, for nine exterior vertices the shortest cycle would have length fourteen, exceeding nine and at least twelve as the bound requires. Smaller exteriors satisfy the earlier stronger bounds. Since $71>23+37$, the third deletion has length at most thirteen. After it the graph has at least $58$ arcs, which is greater than $2\cdot23$. The [reconnection lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b17935b1286b59f13bebdfaf8e8bec51ccadc157/docs/research/order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition) gives four more cycles. In total there are $5+3+3+4=15$ arc-disjoint cycles.

At least six digons are covered at every order by the [earlier packing result](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8237056259). In any split case the [Lean lifting lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/87ad0f5f666110f76853984f50d42a4a3715840b/docs/research/regular-tournament-eleven-split/lean/SplitLiftsPacking.lean) transfers the full smaller-order result. These cases complete the reduction.

Lean checks the shore intersection inequality, the order bound, the count of lost slots, and the short-cycle schedule. The Hall argument and the use of the density results are given above. [Lean checks](OrderTwentyThree.lean)

The Codex GPT-6 older-literature agent developed the topology-independent exclusion and the new case. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

~~~sh
sh replay.sh "$topic_git_checkout" "$topic_mathlib_environment" "$fresh_output"
~~~
