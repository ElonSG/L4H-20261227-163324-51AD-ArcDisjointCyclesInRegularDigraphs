# A finite reduction for five-regular cycle packing

In every loopless five-regular digraph on $n$ vertices with $b$ digons and $n>18b$, there is a vertex outside all digons that can be split by matching its incoming and outgoing neighbors along missing arcs. Consequently, to establish fifteen arc-disjoint cycles in every finite loopless five-regular digraph, it suffices to establish the bound through order 96. The [earlier results through order fifteen](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8234718478) supply the first fifteen orders.

## Counting failed splits

Let $D$ be the set of vertices incident with a digon, with $r=|D|$, and let $e$ count the arcs inside $D$. Then $r\le2b\le e$. Write ordinary for a vertex outside $D$. Suppose no ordinary vertex can be split.

For each ordinary vertex Hall's theorem gives two disjoint shores of total size six, with all arcs from the incoming shore to the outgoing shore present. The only shore-size possibilities are $(2,4),(4,2),(3,3)$. A fifth vertex on one shore would overload the degree of a vertex on the other. Put in $U_+$ every ordinary vertex admitting a $(2,4)$ obstruction. Put in $U_-$ every remaining ordinary vertex admitting a $(4,2)$ obstruction, and let $C$ be the rest. Each vertex of $C$ admits a balanced $(3,3)$ obstruction. Let $C_+\subseteq C$ consist of those with an out-neighborhood twin and $C_-\subseteq C$ of those with an in-neighborhood twin. A twin is always distinct from the vertex itself.

The two sources of any $(2,4)$ obstruction have the common out-neighborhood $T\cup\{v\}$, where $T$ is the outgoing shore and $v$ the center. An ordinary vertex with an out-twin cannot admit a $(4,2)$ obstruction. The four sources of that obstruction and its center already fill the two targets' incoming degrees, and the center's twin would provide a sixth arc. The twin is outside the four sources because a twin cannot point to its center. The two sources therefore lie in $D\cup U_+\cup C_+$. Different ordinary centers cannot share a source. If they did, they would both lie in the same common out-neighborhood and each would point to every other vertex of that set, forming a digon. Hence $2|U_+|\le r+|U_+|+|C_+|$.

Likewise the two targets of a $(4,2)$ obstruction have a common in-neighborhood and an ordinary such target cannot admit a $(2,4)$ obstruction. Each lies in $D\cup U_-\cup C_-$, and different centers cannot share a target. Thus $2|U_-|\le r+|U_-|+|C_-|$.

## Counting arcs between the digon support and balanced centers

In a balanced obstruction at an ordinary vertex, each shore must contain a member of $D$. Indeed the [balanced matching repair](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/95169167bbf80eda11484b9b8e3231af9fb64fd9/docs/research/five-regular-one-digon/README.md#both-balanced-shores-meet-the-digon) with all three incoming shore vertices ordinary gives an ordinary split. Its argument uses only that the three incoming shore vertices are ordinary; all degree counts, the triangle case and the choice among the three vertices are unchanged with additional digons elsewhere. Apply it in reverse for the outgoing shore.

If the center has an out-twin, its incoming shore must contain at least two members of $D$. The [twin repair](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/95169167bbf80eda11484b9b8e3231af9fb64fd9/docs/research/five-regular-one-digon/README.md#balanced-centers-have-no-twins) works whenever at least two vertices on that shore are ordinary. It needs only one ordinary vertex of internal indegree at most one, which exists since the shore has at most three internal arcs. The common out-neighborhood of the center and its twin fills the last slot of each target column, and the twin sends no arc to any incoming shore vertex. Analogously, a center with an in-twin must have at least two outgoing shore vertices in $D$.

At most $5r-e$ arcs leave $D$ and at most $5r-e$ enter $D$ from outside. Each balanced center uses at least one arc in each of these budgets. The out-twin centers use one additional arc from $D$, and the in-twin centers one additional arc to $D$. It follows that
$$
|C|+|C_+|\le5r-e,\qquad |C|+|C_-|\le5r-e.
$$
Also $|C_+|+|C_-|\le2|C|$. Combining the inequalities with the partition of the vertex set gives
$$
2n\le21r-3e\le36b.
$$
This contradicts $n>18b$. [Lean counting inequalities](FiniteReduction.lean)

## Applying the reduction

At order $n\ge97$, when $b\ge5$ the [degree-five density argument](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8236039887) gives fifteen cycles. When $b\le4$, we have $n>18b$, so a split gives a five-regular digraph of order $n-1$. Such a split preserves looplessness because its neighborhoods are disjoint. It preserves regularity because every lost incoming or outgoing arc at a remaining vertex is replaced by precisely one missing arc. Apply the full smaller-order result and the [Lean lifting theorem](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/87ad0f5f666110f76853984f50d42a4a3715840b/docs/research/regular-tournament-eleven-split/lean/SplitLiftsPacking.lean). The smaller graph may have more digons, which the full induction covers. The same finite reduction applies to the complementary degree $n-6$ by the loopless complement identity.

The only order omitted by the density proof for exactly seven digons was sixteen. On sixteen vertices removing the seven digons leaves 66 arcs. The [degree-five shortest-cycle bound](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8236039887) gives successive deletions of length at most seven and eight. This leaves at least 51 arcs. The [order-sixteen short-cycle replay](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/899dcdd947ccb1b61dc1edd2480db41ab4db39b6/docs/research/four-regular-all-orders/README.md#orders-sixteen-through-eighteen-and-the-induction) gives length at most eight whenever at least 42 arcs remain. Thus two further deletions of length at most eight leave at least 35 arcs. At least 33 arcs give four more cycles by the [local reconnection lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b17935b1286b59f13bebdfaf8e8bec51ccadc157/docs/research/order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition), completing the fifteen-cycle packing. It follows that at least seven digons suffice at every order.

The Codex GPT-6 older-literature agent generalized the split counting argument and combined it with the density ranges to obtain the finite reduction. Original additions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
