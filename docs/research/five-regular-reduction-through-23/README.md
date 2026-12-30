# A finite reduction through order 23 for five-regular cycle packing

The fifteen-cycle conjecture for loopless five-regular digraphs reduces to orders at most 23. At order 24, at most four digons give an ordinary split by the [order-24 argument](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/d7ae16c1ba9b3564d95e213ea6c01bf8bb98ecb5/docs/research/five-regular-reduction-through-24/README.md#counting-groups-and-incidences), and at least six digons give a direct packing by the [all-order result](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8237056259). Consider exactly five digons and assume no ordinary vertex admits a split. Use the endpoint set $D$ and Hall classes $A,B,C$ from the order-24 argument. Write $a_1,a_2,c$ for their sizes.

## Intersecting digons force a split

Write $r=|D|$. In the intersecting case $r\le9$, while the [order-26 bound](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/d836b96f2e62fcb10b70d17d2809dfb8169d205f/docs/research/five-regular-reduction-through-26/README.md#counting-shore-incidences) gives $72\le8r$. Thus $r=9$. The unbalanced and balanced bounds give $3a_i\le2r$ and $c+a_i\le r$. They force $a_1=a_2=6$ and $c=3$ because $a_1+a_2+c=15$. The group count $2a_i-t_i\le r$ and $2t_i\le a_i$ then give $t_i=3$ for both sides. In particular the groups for $A$ consist of exactly three disjoint triples that partition $D$.

The sum of the five digons' undirected degrees is ten. With nine endpoints this means that one endpoint has digon degree two, all others have digon degree one, and the two leaves with that common partner are the only endpoints with a common partner. Thus at most one of the three groups for $A$ contains two points with the same partner. Any other group admits three distinct partners, so the [six-predecessor argument](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/d7ae16c1ba9b3564d95e213ea6c01bf8bb98ecb5/docs/research/five-regular-reduction-through-24/README.md#a-zero-allowance-for-three-endpoint-groups) gives it zero balanced incidences. That argument uses only the three distinct partners in the shared five-point neighborhood. The possible exceptional group has at most two incidences by the order-26 argument. This contradicts the six selected incoming incidences required by the three balanced centers.

## Disjoint digons give a packing

Here $r=10$. For side $i$, let $t_i$ be the number of triple groups, let $g_i=10-2a_i+t_i$ be the number of ungrouped endpoints, and let $e_i=10-c-a_i-t_i$ be half the unused allowance of selected incidences. The order-24 proof shows both $g_i,e_i\ge0$. We construct directed two-arc paths from each digon endpoint to its partner, separated by the class of their ordinary middle vertex.

For class $A$, every endpoint in a group is an incoming Hall witness of some center $u\in A$. It sends to $u$ and to the four targets on the outgoing Hall shore at $u$. Its digon partner belongs to that shore, because the already listed five outgoing arcs include the arc to that partner and $u$ is ordinary. The desired path goes through $u$. Thus at most $g_1$ possible endpoint-to-partner directions lack a path of class $A$. By reversal, each endpoint grouped for $B$ supplies a reverse path from its partner to itself. At most $g_2$ directions lack a path of class $B$.

For class $C$, consider a two-endpoint group for $A$ that serves at least one balanced center $s$. Its two witnesses share the entire out-neighborhood, so each points to $s$ and to the three outgoing Hall vertices at $s$. They also both point to their common unbalanced center $a$, which is distinct from $s$ and lies outside the outgoing Hall shore at $s$ since $a$ points to $s$. These are the five common out-neighbors. The two digon partners lie on the shore, since neither $a$ nor $s$ is a digon endpoint. Both endpoints thus supply a two-arc path through $s$ to their partners. A group serves at most one balanced center. A group which serves no balanced center consumes two unused incidence slots, so at most $e_1$ two-endpoint groups are untouched. Consequently at most $g_1+3t_1+2e_1$ directions lack a class-$C$ path constructed on this side. Reversal gives alternatively at most $g_2+3t_2+2e_2$ missing directions. Choose the tighter side for class $C$.

If both directions of a digon have a path through the given class, combine them to make a directed four-cycle. Its intermediate vertices differ: if the two directed paths used the same middle vertex, that vertex would form a digon with either endpoint, contrary to its ordinariness. Each intermediate vertex is outside the endpoint set, so the four-cycle is simple.
Two constructed four-cycles of different classes cannot share an arc because their intermediate vertices belong to disjoint classes. Within the same class an arc cannot be shared by four-cycles for different digons because each arc has a digon endpoint and the digons are disjoint. None of the four-cycles use an arc of the original five digons.

There are potentially fifteen four-cycles. Each missing direction can eliminate at most one, giving a loss bounded by
$$
g_1+g_2+\min(g_1+3t_1+2e_1,\ g_2+3t_2+2e_2).
$$
From the count identities and $a_1+a_2+c=14$, Lean proves this loss is at most six. Thus there are the five digons and at least nine four-cycles. Delete these fourteen cycles. The remainder stays balanced, with $5\cdot24-5\cdot2-9\cdot4=74$ arcs. Every finite balanced digraph with an arc contains a simple directed cycle: a walk starting with an arc can always continue, and the segment between the first repeated vertex and its earlier occurrence gives a cycle. This is the fifteenth cycle.

An ordinary split, when present, transfers the full order-23 claim to order 24 by the [Lean split lifting lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/87ad0f5f666110f76853984f50d42a4a3715840b/docs/research/regular-tournament-eleven-split/lean/SplitLiftsPacking.lean), so the reduction follows.

Lean checks the count constraints for both digon topologies, the inference from missing directions to surviving cycles, and the residual arc inequality. The Hall and path arguments are given above. [Lean checks](NearEquality.lean)

The Codex GPT-6 older-literature agent developed the near-equality argument. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

~~~sh
sh replay.sh "$topic_git_checkout" "$topic_mathlib_environment" "$fresh_output"
~~~
