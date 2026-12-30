# A split in five-regular digraphs with one digon

Every finite loopless five-regular digraph with exactly one digon and at least eleven vertices admits a split at a vertex incident with no digon. Here five-regular means that both directed degrees are five, and a split matches the in-neighbors of a vertex to its out-neighbors by missing arcs. The split preserves both degrees, and the cycle-packing lifting lemma applies without a restriction on the resulting number of digons. Thus, whenever the order-$(n-1)$ five-regular conjecture holds in full, the order-$n$ case with exactly one digon follows. [Cycle-packing lifting theorem](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/87ad0f5f666110f76853984f50d42a4a3715840b/docs/research/regular-tournament-eleven-split/lean/SplitLiftsPacking.lean)

Call a vertex ordinary if it meets no digon. An out-twin of a vertex has the same out-neighborhood and is distinct from it. In-twins are defined by reversal.

## Obstruction sizes

Suppose there is no ordinary split. For each ordinary vertex $v$, Hall's theorem gives sets $S\subseteq N^-(v)$ and $T\subseteq N^+(v)$ with total size six and all the arcs from $S$ to $T$ present. The two sets are disjoint. A shore of size five would force degree at least six on the opposite shore through its arcs to or from both that entire shore and $v$. Therefore the possible sizes are $(2,4),(3,3),(4,2)$.

For a balanced obstruction $(3,3)$, every vertex of $S$ points to $v$ and all of $T$, so its outdegree within $S$ is at most one. Every point of $T$ receives four arcs from $S\cup\{v\}$. Thus each column in a matching to $T$ forbids at most one predecessor row outside $S\cup\{v\}$, provided equality of a row with its column does not forbid an extra entry. When splitting at an ordinary $x\in S$, its predecessor rows are disjoint from its successor columns, so equality cannot occur. By Hall, any square residual matching problem on the three columns in $T$ and three such rows works as soon as every row has at least one available column. Each two rows already have all three columns in their union. [Lean matching lemma](ColumnMatching.lean)

## Both balanced shores meet the digon

Suppose all of $S$ is ordinary. If the induced digraph on $S$ has no cycle, choose a source $x\in S$. Its five predecessor rows are all outside $S\cup\{v\}$. Its successor columns are $T\cup\{v,y\}$ for one extra successor $y$. At most two rows are forbidden for $v$, since $v$ already receives from $S$. At most four are forbidden for $y$, since $y$ already receives from $x$. At most one row $w$ is forbidden in all three columns of $T$. If it exists and can match to $y$, use it there and choose a different row for $v$. If it exists and cannot match to $y$, it must match to $v$: otherwise it would point to $x$, all of $T$, $v$ and $y$, using six arcs. Some other row can then match to $y$. If there is no such row, choose any allowable row for $y$ and a different one for $v$. In each case the other three rows match to $T$.

If $S$ has a cycle, it is a directed triangle. For $x\in S$, write $z$ for its predecessor on the triangle and $y$ for its successor. Match $z$ to $y$, which points to $z$ and cannot receive a reverse arc from it because $z$ is ordinary. The four other predecessors of $x$ are external. At least two can match to $v$. A failure occurs only if one of these predecessors $w$ points to all of $T$ and to $v$. In that case its entire out-neighborhood is $T\cup\{v,x\}$. There are only two candidates in $N^-(v)\setminus S$, and the three choices of $x$ would need three distinct out-neighborhoods. Choose a point $x$ with no such failure. Assign an all-forbidden row of $T$ to $v$ if one exists, or use any available row. The remaining three rows match to $T$.

Both cases would give an ordinary split. By reversal, under the no-split assumption neither shore of any balanced obstruction can be wholly ordinary. Since only the two digon endpoints are nonordinary and the shores are disjoint, each shore contains precisely one endpoint.

## Balanced centers have no twins

Suppose a balanced center $v$ has an out-twin $q$. Then $q\notin S\cup\{v\}$, because it cannot point to $v$. Also $q$ points to all of $T$. Each column of $T$ has now used its fifth incoming arc, and no external row other than $q$ can be forbidden in it. The row $q$ cannot be a predecessor of a vertex in $S$: such an arc would also go from $v$ to a predecessor of $v$, violating ordinariness.

At least one of the two ordinary vertices $x\in S$ has internal indegree at most one. Otherwise their internal indegrees would sum to at least four even though there are at most three internal arcs. As before $x$ has columns $T\cup\{v,y\}$. If $x$ has one predecessor $z$ in $S$, assign it to $y$. Their distinctness follows from ordinariness of $x$, and the out-neighborhood of $z$ is already $T\cup\{v,x\}$. At least two of the four external rows can match to $v$. If $x$ has no internal predecessor, choose any allowable row for $y$ and a distinct one for $v$. In both cases the remaining three rows can match to $T$, since no predecessor of $x$ equals $q$. This gives an ordinary split. Reversal excludes an in-twin as well.

## Counting centers

For an ordinary center of type $(2,4)$, its two source vertices have the same entire out-neighborhood $T\cup\{v\}$. A vertex with an out-twin cannot be an ordinary center of type $(4,2)$. In such an obstruction its four sources and itself point to both vertices of the second shore. Its twin also points to both and is outside the four sources, as otherwise it would point to the center even though it shares that center's out-neighborhood. Each target would receive six arcs. A vertex with an out-twin also cannot be an ordinary balanced center by the preceding argument. Thus both sources of each $(2,4)$ center are either nonordinary or themselves $(2,4)$ centers. Two different ordinary centers cannot share a source: that source's out-neighborhood would contain both centers, each of which points to all the others in that common out-neighborhood. They would form a digon. This injects twice the set of $(2,4)$ centers into their own set together with the two nonordinary vertices. Hence there are at most two such centers. Reversal gives at most two $(4,2)$ centers.

For a balanced obstruction with the ordered endpoints $a\in S$ and $b\in T$, let
$$
A=N^+(a)\setminus\{b\},\qquad B=N^-(b)\setminus\{a\},\qquad X=A\cap B.
$$
Both $A$ and $B$ have size four. The center is in $X$, its two ordinary predecessors in $S$ lie in $B$, and its two ordinary successors in $T$ lie in $A$. If $|X|=4$, the center and these four distinct vertices cannot fit in $X$. If $|X|=3$, each balanced center has a predecessor and successor in $X$, since each of $A$ and $B$ has only one vertex outside $X$. Were all three vertices of $X$ such centers, their induced graph would be a directed triangle. Each vertex's predecessor in that triangle would have to point to its successor by the Hall obstruction. The existing arc in the opposite direction and the ordinariness of the vertices rule this out. Therefore at most two centers use this endpoint order, and at most four are balanced.

Lean checks the ordered-endpoint counting lemma and the residual matching lemma. The other steps are the written argument above. [Balanced-center lemma](BalancedCenters.lean) · [Replay](replay.sh) · [Observed verification](lean-verification.log)

There are thus at most eight ordinary vertices and ten vertices in all under the no-split assumption, proving the claimed threshold.

The Codex GPT-6 older-literature agent extended the [oriented five-regular split proof](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8233038925) to this family. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
