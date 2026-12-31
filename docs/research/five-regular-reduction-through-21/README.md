# A finite reduction through order 21 for five-regular cycle packing

The fifteen-cycle conjecture for loopless five-regular digraphs reduces to orders at most 21. The new case at order 22 uses two four-cycles from the Hall obstructions when exactly five digons are present and no ordinary vertex can split. The same argument gives the four-digon reductions at orders 18 and 19.

Use the endpoint set $D$, its size $r$, and the ordinary Hall classes $A,B,C$ from the [order-22 reduction](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/31475eff1d500ea63e55b54643fe8358ad90c63d/docs/research/five-regular-reduction-through-22/README.md). Assume there is no ordinary split. Let $a_1,a_2,c$ be the sizes of those classes, let $t_i$ count the triple groups on side $i$, and put $g_i=r-2a_i+t_i$ and $e_i=r-c-a_i-t_i$. These are nonnegative. The ungrouped endpoints on side $i$ number $g_i$. The two-endpoint groups and the ungrouped endpoints each allow at most two selected balanced incidences. The triple groups allow zero. There are $2e_i$ unused incidence slots.

## Obtaining two-arc paths

Fix $d$ disjoint digons, and consider their two directions separately. Regard the partner in this fixed list as the designated partner of either endpoint. Each grouped endpoint on side $A$ gives a directed two-arc path to its partner through its unbalanced Hall center. The partner is in that center's four-point outgoing shore, since the witness points to the center and the shore and already uses all five outgoing arcs. By reversal an endpoint grouped on the $B$ side gives a reverse directed path from its partner to itself. These arguments allow the graph to contain additional digons.

For a path through $C$, suppose a two-endpoint group for $A$ serves a balanced center $s$ at least once. The two witnesses share their out-neighborhood. It contains the common unbalanced center, $s$, and the outgoing shore of $s$. Both centers are ordinary, and the common unbalanced center points to $s$ so cannot belong to its outgoing shore. The five vertices are distinct and include the designated partner of every endpoint in the group that is also in a fixed digon. Thus each such endpoint has a path to its partner through $s$.

There is a second way to make a path of class $C$. If an ungrouped endpoint $p$ is selected at two different balanced centers $s,t$, at least one of their outgoing shores contains the designated partner $p'$. Otherwise the five out-neighbors of $p$, after removing $p'$, form a four-point set containing $s,t$ and both three-point shores. The shore at $s$ avoids $s$ and so must contain $t$. Likewise the shore at $t$ must contain $s$. This contradicts the ordinariness of $s,t$. Thus a fully used ungrouped endpoint also gives the desired path.

A two-endpoint group with no selected incidence costs two unused slots and can miss at most two directions among the fixed digons. An ungrouped endpoint with fewer than two selected incidences costs at least one slot and can miss at most one direction. All other missed directions have endpoints in triple groups. Thus at most $3t_1+2e_1$ directions among the fixed digons lack a path of class $C$. By reversal the bound $3t_2+2e_2$ also holds for a construction on the other side. Choose the lower bound on losses for the whole class $C$.

If both directions of a fixed digon have paths through the same class, combine them into a four-cycle. The intermediate vertices are different since they are ordinary: use of the same one twice would make it a digon endpoint. These cycles use no arcs of any original digon. A four-cycle arc determines the digon via its endpoint, since the fixed digons are disjoint. It determines the class via its ordinary endpoint. So all constructed four-cycles are arc-disjoint. If the numbers constructed in the three classes are $k_1,k_2,k_3$, then
$$
d\le k_1+g_1,\qquad d\le k_2+g_2,\qquad
d\le k_3+3t_i+2e_i\quad (i=1,2).
$$

## Applying the counts

At order 22, at least six digons give the known direct packing and at most four give an ordinary split by $2n\le5r$. With five digons, this bound also forces $r\ge9$. When $r=10$, fix all five digons. When $r=9$, exactly two digons share an endpoint and the other three are disjoint from them. Fix one of the two and all three others. Lean checks that at least two four-cycles are available in either case. Delete two of them together with the five original digons. With a split, the [packing lifting lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/87ad0f5f666110f76853984f50d42a4a3715840b/docs/research/regular-tournament-eleven-split/lean/SplitLiftsPacking.lean) applies with the full smaller-order claim.

At orders 18 and 19 with exactly four digons, intersecting digons force a split because $r\le7$ and $2n>5r$. With disjoint digons take all four in the construction. Lean checks that there are at least three four-cycles at order 18 and at least four at order 19. Delete that many together with the original digons.

The remaining digraph is balanced and oriented. Here are the deletion schedules.

| Order | Starting arcs after these deletions | Upper bounds for subsequent shortest cycles | Residual arcs at least |
| ---: | ---: | --- | ---: |
| 22 | 92 | 9, 11, 12, 12 | 48 |
| 19 | 71 | 6, 10, 10 | 45 |
| 18 | 70 | 5, 9, 9, 10 | 37 |

At order 22, the [two-step girth estimate](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/8ef8389cba6712a453f9ecd2bb87ac96b49672f6/docs/research/five-regular-two-step-density/README.md#exterior-weights) gives the first two bounds. For the rest, [at least $n+38$ arcs give length at most $n-10$ at order 22](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/0d874717f86b1176b4b5add4a512afb21fd542c7/docs/research/five-regular-six-digons-all-orders/README.md#nine-vertices-outside-a-shortest-cycle). At order 19 the [67-arc threshold](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/97276ca02b8156c816bb11880c98efd287780bc5/docs/research/five-regular-five-digons-low-orders/README.md) gives the first length bound and the [$n+33$ exterior bound](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/f0c9bf8b47185662bd842fbe01d12d7f2cc1d713/docs/research/five-regular-six-digons/README.md#a-short-cycle-when-the-exterior-has-at-most-eight-vertices) gives the other two. At order 18 use the [70-, 56-, and 47-arc thresholds](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/97276ca02b8156c816bb11880c98efd287780bc5/docs/research/five-regular-five-digons-low-orders/README.md). At each order the remaining arc count is greater than twice the order, so the [reconnection lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b17935b1286b59f13bebdfaf8e8bec51ccadc157/docs/research/order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition) supplies four additional cycles. Counting all deletions gives fifteen in each case.

Lean checks the local two-center construction, the integer counts, and the deletion arithmetic. The Hall argument and the girth sources are given above. [Lean checks](SharperPaths.lean)

The Codex GPT-6 older-literature agent developed the two-center path recovery and the refined cycle count. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

~~~sh
sh replay.sh "$topic_git_checkout" "$topic_mathlib_environment" "$fresh_output"
~~~
