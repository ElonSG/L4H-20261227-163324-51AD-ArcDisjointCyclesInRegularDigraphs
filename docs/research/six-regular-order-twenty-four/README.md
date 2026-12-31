# Six-regular cycle packing on twenty-four vertices

Every loopless six-regular digraph without parallel arcs on twenty-four vertices has twenty-one pairwise arc-disjoint simple directed cycles. Its loopless complement gives 153 cycles at degree seventeen. Together with the [earlier orders](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8245039348) and the [48-vertex reduction](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8243802566), the remaining six-regular orders are 25 through 48.

## Distance profiles and short cycles

For a balanced orientation on twenty-four vertices with maximum common degree at most six, the following arc thresholds bound the shortest directed cycle.

| Arcs at least | Length at most | Certified cases |
| ---: | ---: | ---: |
| 98 | 6 | 131 |
| 92 | 7 | 508 |
| 58 | 9 | 1,078 |

Use the [distance-layer reduction](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/ce636ec3bbfec4127646051834c301158c0393a6/docs/research/six-regular-order-twenty-one-five-digons/README.md#bounding-arcs-by-distance-from-a-root) and the [Lean cut lemmas](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/0df739c1683b0f25f799c7667fa638754485f82b/docs/research/six-regular-order-twenty-three/DistanceBalance.lean). In a proposed counterexample, take a maximum-degree root of degree $d$ and truncate directed distances at the forbidden length $g$. The widths $n_i$ satisfy $n_0=1$, $n_1=d$, $n_g\ge d$ and $n_i n_{i+1}\ge d$. They sum to twenty-four. The upper bound on arcs is $T+C+d+\lfloor(C-gd)/2\rfloor$ where $T$ is the sum of the within-layer pair capacities and $C$ is the sum of adjacent layer products.

The [Lean file](TwentyFour.lean) checks the numerical bound and enumerates all 1,717 profiles whose bound reaches the proposed arc threshold. For each profile the [formula generator](DistanceLayers.rs) imposes degree, balance, forward cut counts and the forbiddance of short cycles. Labeling within distance layers and lexicographic minimization preserve all stated constraints. The [refined generator](DistanceLayersWithCuts.rs) additionally enforces exact cut balances and supplies a predecessor in the previous layer for each vertex at distance two through $g-1$. Its input is in the [refinement list](refined-profiles.tsv). Lean 4.35.0 Std verified all 1,717 LRAT certificates, and the generators reproduced all 1,717 DIMACS hashes. [Complete input list](distance-cases.tsv) · [Input hashes](sha256.txt) · [Verification records](verification.tsv)

## Two four-cycles at four digons

Suppose a six-regular digraph on at least twenty-four vertices has exactly four digons and admits no regular missing-arc split. There are two arc-disjoint four-cycles that avoid the digon arcs.

Suppose otherwise. In the [directional component construction](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/ac9f99b611b6c4d6f46c36a6495f9acbf250c8de/docs/research/six-regular-reduction-through-50/README.md#a-component-bound-for-four-cycles), let $k_i$ be the number of cycles in direction $i$. Then $k_1+k_2\le1$. If $r$ is the number of digon endpoints, $3n\le3r+48+4(k_1+k_2)$ gives $r\in\{7,8\}$. Write $a_i,c_i,w_i,u_i,E_i,P_i$ for the unbalanced and balanced ordinary centers, endpoint witnesses, twin centers, twin exceptions and endpoint uses in direction $i$. The witness inequality is $3a_i\le2(w_i+u_i)$, with $E_i\le u_i\le c_i$ and $P_i+E_i=w_i+2c_i+u_i$. The component inequalities are $w_i\le4+k_i$ and $2P_i+E_i\le24+4k_i$.

If $r=8$, all four digons are disjoint, so $E_i=0$ and $P_i\le12+k_i$. These inequalities imply $a_i+c_i\le7$ in each direction, contradicting $n\ge24$. Indeed $a_i+c_i\ge8$ would give $c_i\le2$ and $a_i\ge6$, contradicting the witness inequality with $w_i\le5$.

If $r=7$, the digon graph consists of a two-leaf star and two isolated edges. A direction without a cycle uses at most four slots in the star and three on each isolated edge. A direction with one cycle uses at most two extra slots. Thus $P_i\le10+2k_i$. Only the two leaves are marked, giving $E_i\le4$. The Lean arithmetic gives $a_i+c_i\le8+k_i$, and equality forces $E_i=4$ and $P_i=10+2k_i$. Since $n-r\ge17$, equality holds in both directions and one of the $k_i$ is one.

In the direction with one cycle, $P_i=12$ forces that cycle to be in the star, since a cycle on an isolated edge adds only one slot. Both isolated edges then use three slots and the star uses six, two per vertex. The center is therefore covered in the direction with one cycle. With $E_i=4$ in both directions, the two leaves each have two exceptional selections in each direction. Each of those selections provides its own two-arc path to the center in the corresponding sense, with the selecting ordinary vertex as the middle. This follows from the [exceptional cover argument](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/2ab665963acae84e264f0b7b151eb66d2e2f37a7/docs/research/six-regular-reduction-through-49/README.md#combining-the-two-directions-with-nine-digons).

Reverse the entire graph if needed so the direction with one cycle is the outgoing direction. Take a path from the center to the first leaf in that direction, together with the first leaf's return path in that direction. Take a path from the center to the second leaf supplied by the incoming direction, together with the second leaf's return path in the outgoing direction. The two return paths can use distinct middles because each leaf has two different selecting centers. The two paths from the center have middles in different directional classes. All other arcs differ because they are incident to different leaves or have opposite directions at the center. Each resulting four-cycle is simple, since a repeated ordinary middle in it would make that vertex a digon endpoint. This gives the required two cycles, a contradiction.

## Cycle deletion

For at most three digons use the [known regular splits](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/1f9a83f43728e48a577f16698af1c20be5ddfb86/docs/research/six-regular-order-twenty-one-many-digons/README.md#cycle-deletion) and lift the order-twenty-three result. With four digons either a split works or removing the digons and the two four-cycles leaves 128 arcs. The lower bounds before the eleven further deletions are $128,122,116,110,104,98,92,85,76,67,58$, leaving at least 49 arcs. With five through seventeen digons, delete the digons and choose $17-b$ shortest cycles using the table. The Lean schedules verify that each such case leaves at least 49 arcs. With eighteen through twenty digons there are at least 104 arcs immediately after deleting them. The [reconnection lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b17935b1286b59f13bebdfaf8e8bec51ccadc157/docs/research/order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition) supplies four more cycles from the remainder whenever it is used. Counting the previously deleted cycles gives at least twenty-one in total. For at least twenty-one digons, the digons suffice.

The Codex GPT-6 older-literature agent developed the two-four-cycle argument and verified the certificates and schedules. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

~~~sh
sh replay-cnf.sh "$cadical" "$lean" "$fresh_cnf_output"
sh replay-lean.sh "$topic_git_checkout" "$topic_mathlib_environment" "$fresh_lean_output"
~~~
