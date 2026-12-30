# A finite reduction through order 24 for five-regular cycle packing

The fifteen-cycle conjecture for loopless five-regular digraphs reduces to orders at most 24. Every graph with exactly three digons on at least 16 vertices admits a regular missing-arc split outside its digons. With exactly four digons the split exists at every order at least 21. At order 20 with exactly four digons, either the split exists or there is a direct sixteen-cycle packing.

The argument uses the [order-26 reduction](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/d836b96f2e62fcb10b70d17d2809dfb8169d205f/docs/research/five-regular-reduction-through-26/README.md) and its Hall-obstruction notation. The digon count is $b$, its endpoint set is $D$ of size $r$, and all vertices outside $D$ are ordinary. Assume no ordinary vertex has a missing-arc split. Partition the ordinary vertices into the two unbalanced classes $A,B$, with $a_1,a_2$ vertices, and the balanced class $C$, with $c$ vertices. Fix two selected digon endpoints on each shore of each balanced obstruction as in the order-26 proof. In what follows, an arc $u v$ means an arc directed from $u$ to $v$.

## A zero allowance for three-endpoint groups

Suppose the digons form a matching. Use the previous groups of endpoint witnesses for $A$. In a three-endpoint group, $p,q$ are the two incoming witnesses for ordinary $x\in A$, and $x,z$ are the witnesses for ordinary $w\in A$. The three endpoints $p,q,z$ are distinct. Write $T_x$ for the outgoing Hall shore of $x$ and set $Z=N^+(x)=N^+(z)$. The set $Z$ has size five, contains $w$, and contains all four vertices of $T_x$. The out-neighborhood of both $p,q$ is $T_x\cup\{x\}$. Each of the three different digon partners of $p,q,z$ belongs to $Z$.

Suppose a balanced center $s$ uses a selected incoming endpoint from this group. Then $s\in Z\setminus\{w\}$. Its outgoing Hall shore is contained in $Z\cup\{x\}$ because its chosen endpoint points to the whole shore. Both $x$ and $w$ point to $s$, so neither can belong to that shore, since $s$ is ordinary. The outgoing shore must contain two endpoints. If there are four or more endpoints in $Z$, no ordinary vertex of $Z$ other than $w$ exists. Otherwise the five vertices of $Z$ consist of the three distinct partners and $w,s$. The shore at $s$ therefore consists of exactly those three partners.

At least two of these three partners also lie in $T_x$. Any such point receives from $p,q$ because it is in $T_x$, from $x,z$ because it is in $Z$, from $w$ because it is in $Z\setminus\{w\}$, and from $s$ because it is in the outgoing shore at $s$. These are six distinct predecessors. The degree bound rules this out. Thus each three-endpoint group has zero selected incoming incidences. Reversal gives zero selected outgoing incidences for three-endpoint groups for $B$.

## Counting groups and incidences

Let $t_1$ be the number of three-endpoint groups for $A$. There are $a_1-2t_1$ two-endpoint groups, and the disjoint groups occupy $2a_1-t_1$ vertices of $D$. A two-endpoint group can take at most two selected incidences, a three-endpoint group takes zero, and each ungrouped endpoint can take at most two by the order-26 argument. Hence
$$
2a_1-t_1\le r,\qquad
2c\le 2(r-2a_1+t_1)+2(a_1-2t_1)=2r-2a_1-2t_1.
$$
Reversal gives $2a_2-t_2\le r$ and $c+a_2+t_2\le r$ for the analogous $t_2$. For each $i$, we have both $c+a_i\le r$ and $c+3a_i\le2r$. Add these four inequalities over $i=1,2$ to get
$$
4c+4a_1+4a_2\le 6r.
$$
Therefore $2n=2(r+a_1+a_2+c)\le5r=10b$. For intersecting digons, $r\le2b-1$ and the earlier digon-endpoint argument gives $3n\le8r$. In particular, at most five intersecting digons give $n\le24$.

Under the no-split assumption, the two cases imply $n\le25$ if $b\le5$, $n\le20$ if $b\le4$, and $n\le15$ if $b\le3$. For five-regular graphs of order above 25, first handle $b\ge6$ by the [all-order result for six or more digons](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8237056259). When $b\le5$, split an ordinary vertex. The [split lifting lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/87ad0f5f666110f76853984f50d42a4a3715840b/docs/research/regular-tournament-eleven-split/lean/SplitLiftsPacking.lean) transfers a packing from the smaller graph. Use the full five-regular conjecture at the preceding order, since a split can create digons.

## The equality case

A graph of order 25 with at most five digons and no ordinary split must have five disjoint digons. A graph of order 20 with exactly four digons and no ordinary split must have four disjoint digons. In both cases $n=5b$ and the four inequalities $c+a_i\le r$ and $c+3a_i\le2r$ are equalities. Hence $a_1=a_2=c=b$ and $t_1=t_2=0$ by $c+a_i+t_i\le r$. For each unbalanced class, the $b$ two-endpoint groups each take exactly two incidences, since there are $2b$ incidences in all and the groups partition $D$. Each group serves at most one distinct balanced center. Thus for each unbalanced class its groups correspond bijectively to the balanced centers.

Fix a two-endpoint group $P$ for $A$, its center $a\in A$, and the balanced center $s\in C$ it serves. Write $Q$ for the two-endpoint group for $B$ that serves $s$, and write $w\in B$ for its center. The two witnesses in $P$ have a common out-neighborhood of size five. It contains $a$, $s$, and the three vertices of the outgoing Hall shore at $s$. All five are distinct because $a$ points to $s$ and $s$ is ordinary.

Every vertex $p$ of $P$ points to both witnesses in $Q$. It belongs to their common in-neighborhood, which consists of $w$ and the four incoming Hall vertices of $w$. Since $p$ is nonordinary, $p$ belongs to this incoming shore and thus points to $w$. The vertex $w$ therefore occupies the third position on the outgoing shore of $s$, whose two selected vertices are $Q$. For every endpoint $p\in P$, its digon partner $p'$ belongs to this common out-neighborhood of $P$. Its three ordinary vertices are $a,s,w$, so $p'$ belongs to $Q$. All of $a,s,w$ point to $p'$. This proves the existence of three directed paths
$$
p\to a\to p',\qquad p\to s\to p',\qquad p\to w\to p'.
$$
Distinct groups $P$ have different centers in each of the three classes. Opposite endpoints of any digon belong to distinct groups $P$, since out-neighborhood twins cannot point to one another in a loopless graph.

For each digon and each class $A,B,C$, join the two paths through that class in opposite directions to form a directed four-cycle. These cycles are simple since their intermediate vertices are ordinary and come from distinct groups. No arc is repeated. Every arc leaving an endpoint for an intermediate vertex is determined by its endpoint and class, and every arc from an intermediate vertex to an endpoint is determined by its endpoint and class as well, since each endpoint has a unique digon partner. The digons use only arcs between endpoints. This gives $4b$ arc-disjoint cycles in the equality case, twenty at order 25 and sixteen at order 20. An order-25 graph with an ordinary split follows from the full order-24 conjecture. This proves the reduction through 24.

Lean checks the six-predecessor obstruction, the order and equality bounds, and the construction of four arc-disjoint simple cycles per digon from the three paths in each direction. The construction uses the frozen definition of `PacksDirectedCycles`. The Hall-group argument and the derivation of the paths are given above. [Counting lemmas](Bounds.lean) · [Cycle construction](MatchingDigons.lean)

The Codex GPT-6 older-literature agent developed the three-endpoint exclusion, the count, and the boundary construction. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

~~~sh
sh replay.sh "$topic_git_checkout" "$topic_mathlib_environment" "$fresh_output"
~~~
