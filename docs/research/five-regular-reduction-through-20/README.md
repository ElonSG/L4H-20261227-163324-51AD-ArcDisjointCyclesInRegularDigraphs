# A finite reduction through order 20 for five-regular cycle packing

The fifteen-cycle conjecture for loopless five-regular digraphs reduces to orders at most 20. The new case is order 21 with exactly five digons. If a regular missing-arc split outside the digons does not exist, two four-cycles can be obtained by using paths from different Hall classes.

Use the [preceding reduction](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/a919e792a786a8fcea6955a712c7adaa3d3975d3/docs/research/five-regular-reduction-through-21/README.md) with its notation. In the absence of an ordinary split, the bound $2n\le5r$ on order in terms of the number $r$ of digon endpoints forces $r\ge9$. At least six digons are already handled. The remaining case has exactly five digons, with $r=9$ or $r=10$. Fix $d=4$ or $d=5$ disjoint digons as in the preceding reduction.

## Mixed cycles

Focus on the outgoing side, using the unbalanced class $A$ and the balanced class $C$. Every endpoint grouped for $A$ has a two-arc path to its fixed partner with middle vertex in $A$. At most $2e_1$ ungrouped endpoints lack a path with middle vertex in $C$, because every ungrouped endpoint with two selected incidences has such a path. Let $h\le g_1$ count the ungrouped endpoints of the fixed digons. Let $z$ be the number of those digons with both their endpoints ungrouped.

There are $d-h+z$ digons with both endpoints grouped. Join their two paths through $A$ in opposite directions to make a four-cycle for each one. Another $h-2z$ digons have just one endpoint ungrouped. When the ungrouped endpoint has its path through $C$, join that path with the reverse path through $A$. These four-cycles are simple because their ordinary middle vertices are distinct. In the mixed case the two vertices belong to different classes. In the pure case a common ordinary middle vertex would form a digon with the endpoint. The resulting cycles are arc-disjoint since they correspond to different fixed digons and are also disjoint from any pure-$B$ construction. Let their number be $k_4$. At least $d-h+z$ cycles exist, and at most $2e_1$ mixed digons lack the class-$C$ path. Thus
$$
d+z\le k_4+h,\qquad d\le k_4+z+2e_1.
$$
Adding both inequalities and using $h\le g_1$ gives
$$
2d\le 2k_4+g_1+2e_1.
$$
Reversing all arcs gives a mixed $B,C$ construction of size $k_5$ with $2d\le2k_5+g_2+2e_2$, disjoint from the pure-$A$ construction.

In addition, the pure-class bounds are
$$
d\le k_1+g_1,\qquad d\le k_2+g_2,\qquad
d\le k_3+3t_i+2e_i\quad(i=1,2).
$$
The three pure-class collections can be used together. The mixed $A,C$ collection can be used with the pure $B$ collection, and the mixed $B,C$ collection can be used with the pure $A$ collection. From $21=r+a_1+a_2+c$ and the definitions of $g_i,e_i$, Lean checks that at least one of $k_1+k_2+k_3$, $k_4+k_2$, $k_5+k_1$ is at least two.

## Short-cycle deletions

Remove two of the resulting four-cycles and all five original digons, leaving $87$ arcs in a balanced oriented graph of maximum degree at most five. The [two-step girth estimate](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/8ef8389cba6712a453f9ecd2bb87ac96b49672f6/docs/research/five-regular-two-step-density/README.md#exterior-weights) gives girth at most nine at 87 arcs and at most ten at 78 arcs. After those two deletions, at least 68 arcs remain. The [nine-exterior bound](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/0d874717f86b1176b4b5add4a512afb21fd542c7/docs/research/five-regular-six-digons-all-orders/README.md#nine-vertices-outside-a-shortest-cycle) gives girth at most eleven, and at the ensuing 57 arcs the [eight-exterior bound](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/f0c9bf8b47185662bd842fbe01d12d7f2cc1d713/docs/research/five-regular-six-digons/README.md#a-short-cycle-when-the-exterior-has-at-most-eight-vertices) gives girth at most twelve. After these four deletions at least 45 arcs remain. This is greater than twice the order, so the [reconnection lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b17935b1286b59f13bebdfaf8e8bec51ccadc157/docs/research/order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition) supplies four more cycles. The total is $5+2+4+4=15$. Any case with an ordinary split follows from the full result at order 20 by the earlier lifting theorem.

Lean verifies the inequalities for the three alternatives and the deletion schedule. The geometric construction from the paths is proved above. [Lean checks](MixedPaths.lean)

The Codex GPT-6 older-literature agent developed the mixed-class construction and the order-21 argument. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

~~~sh
sh replay.sh "$topic_git_checkout" "$topic_mathlib_environment" "$fresh_output"
~~~
