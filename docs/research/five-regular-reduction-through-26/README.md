# A finite reduction through order 26 for five-regular cycle packing

In every loopless five-regular digraph on $n$ vertices with $b$ digons, if $3n>16b$ then some vertex outside the digons admits a missing-arc split. This reduces the fifteen-cycle conjecture at degree five to orders at most 26, using the [all-order theorem for six or more digons](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8237056259). It also reduces the three- and four-digon cases to the preceding order whenever $n\ge17$ and $n\ge22$, respectively.

Let $D$ be the digon support with $r=|D|$. Call vertices outside it ordinary. Assume no ordinary vertex admits a split. Use the earlier partition of the ordinary vertices into the two unbalanced Hall types $A,B$ and the balanced type $C$, of sizes $a_1,a_2,c$. The [unbalanced witness count](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8237781842) gives $3a_1,3a_2\le2r$.

## Two nonordinary points on each balanced shore

Let $v$ be an ordinary vertex having a Hall obstruction with incoming shore $S$ and outgoing shore $T$ of size three each. Thus every vertex of $S$ sends to $v$ and all of $T$. Every vertex of $T$ receives from those four sources. All vertices of $S$ have at most one successor inside $S$.

Suppose at least two vertices of $S$ are ordinary. There is no digon inside $S$. If $S$ has an ordinary source, the [source repair at an ordinary vertex](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/95169167bbf80eda11484b9b8e3231af9fb64fd9/docs/research/five-regular-one-digon/README.md#both-balanced-shores-meet-the-digon) supplies a split. That argument only requires the selected source to be ordinary. It uses its five external predecessor rows, the column capacities, and the disjointness of the rows and columns at the source.

Otherwise, the induced graph on $S$ is a directed triangle or a directed path of length two with a nonordinary first vertex. Indeed an acyclic graph on three vertices has a source, and if every source is nonordinary there is a unique source. With at most one outgoing arc at every vertex, the source and its successive vertices must include the whole set. A cyclic graph on three vertices without a digon is a directed triangle.

For either of the two ordinary vertices $x\in S$, let $p$ be its unique predecessor in $S$ and let $y$ be its successor outside $\{v\}\cup T$. The row $p$ can match the column $y$: the five outgoing arcs of $p$ already go to $x,v$ and the three vertices of $T$. The fifth column $y$ is distinct from all of these targets, and from $p$ by the ordinariness of $x$. This applies also when $p$ is nonordinary.

The other four rows are outside $S\cup\{v\}$. At least two are available for column $v$, which already receives from $S$. Each column of $T$ has at most one forbidden external row, because it already receives from $S\cup\{v\}$. There is at most one external vertex sending to every vertex of $T$. If it is a predecessor of $x$ that can match to $v$, choose it there. If there is no such predecessor sending to all of $T$, use any row available for $v$. In both cases the remaining three rows match to $T$: each has a neighbor, and any two together have all three columns available, as in the [Lean matching lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/95169167bbf80eda11484b9b8e3231af9fb64fd9/docs/research/five-regular-one-digon/ColumnMatching.lean).

The only possible obstruction to this repair is a vertex outside $S\cup\{v\}$ sending to $x,v$ and all of $T$. It is the unique external vertex sending to all of $T$. It cannot obstruct both ordinary choices of $x$, since that would require six distinct outgoing arcs. Thus at least one ordinary vertex admits a split, a contradiction. Reversal gives the outgoing shore statement. We conclude that each shore of every balanced obstruction has at least two members of $D$. [Lean degree obstruction](TwoEndpoints.lean)

## Counting shore incidences

For every center in $C$, choose two incoming endpoints in $D$ and two outgoing endpoints in $D$. These are four distinct points. A given endpoint can occur among the chosen incoming endpoints of at most two balanced centers. Indeed, if it occurs for three, it sends to at least three ordinary centers. Choose one outgoing endpoint for each of those three centers. If the three corresponding internal arcs are distinct, the endpoint has at least six outgoing arcs. If two internal arcs coincide, the [repeated-pair argument](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/5fb1fb898145fd8c3b8e2a22f4563e8f2ee8a4b7/docs/research/five-regular-reduction-through-34/README.md#arcs-selected-by-two-centers) shows that the source has exactly two ordinary out-neighbors. The repeated-pair argument depends only on the two Hall obstructions and the absence of an ordinary split. Thus the bound counts all selected incoming incidences, not just one per center.

The [witness grouping](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/98ac0bf8e6dbebce5e25b0bf87aba0351887c693/docs/research/five-regular-reduction-through-30/README.md#groups-of-witnesses-in-the-digon-support) bounds each two- or three-endpoint group by two chosen incoming incidences. We prove this by showing that a group can serve at most one distinct balanced center.

For a two-endpoint group, the two endpoints share the same five out-neighbors, a set $Z$ containing their corresponding ordinary unbalanced center $w$. The center $w$ itself points to all of $Z\setminus\{w\}$. Any balanced center served by the group lies in $Z\setminus\{w\}$, and its three outgoing shore vertices also lie in $Z$. It cannot point back to $w$ because it is ordinary. If $Z$ contains fewer than two members of $D$, this contradicts the two endpoints required on its outgoing shore. If $Z$ contains at least three members of $D$, there is at most one candidate center in $Z\setminus D\setminus\{w\}$. If it has exactly two, there are at most two candidates, and each would need the other as the third point on its outgoing shore. A digon between the ordinary centers is impossible. Thus there is at most one balanced center.

For a three-endpoint group, let $p,q$ witness an ordinary center $x$, and let $x,z$ witness an ordinary center $w$. The set $Z=N^+(x)=N^+(z)$ has size five and includes $w$. The outgoing neighbors of $p,q$ other than $x$ belong to $Z$. Any balanced center served by the group therefore lies in $Z\setminus\{w\}$. Every vertex of its outgoing shore must lie in $Z$ or be $x$. Both $x$ and $w$ point to this center, so neither can be on its outgoing shore. Now the same count of the members of $D$ in $Z$ gives at most one candidate center.

We chose just two incoming endpoints per balanced center. Thus any group serves at most two of these incidences in total. The allowance of two per endpoint falls from four to two for each two-endpoint group and from six to two for each three-endpoint group. As in the earlier grouping, these decreases are two per center of $A$. This gives $2c+2a_1\le2r$. Reversal gives $2c+2a_2\le2r$. Hence
$$
n=r+a_1+a_2+c\le 2r+\min(a_1,a_2)\le 8r/3\le16b/3.
$$
Lean checks the degree obstruction and final count. The full smaller-order packing lifts along a split by the [Lean lifting lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/87ad0f5f666110f76853984f50d42a4a3715840b/docs/research/regular-tournament-eleven-split/lean/SplitLiftsPacking.lean). Together with the theorem for six or more digons, this proves the finite reduction through 26.

The Codex GPT-6 older-literature agent developed the two-endpoint matching repair and incidence argument. Original additions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

~~~sh
sh replay.sh "$topic_mathlib_environment" "$fresh_output"
~~~
