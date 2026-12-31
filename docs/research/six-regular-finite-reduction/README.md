# A finite reduction for six-regular cycle packing

Every finite loopless six-regular digraph without parallel arcs on $n$ vertices and with $b$ digons has a regular missing-arc split at a vertex outside every digon if $n>22b$. Consequently the twenty-one-cycle packing conjecture at degree six reduces to orders through 176.

## Hall classes

Write $D$ for the set of endpoints of digons and $r=|D|\le2b$. Call a vertex outside $D$ ordinary. Assume no ordinary vertex can split. The Hall obstructions at an ordinary vertex have shore sizes $(2,5),(3,4),(4,3),(5,2)$. Partition the ordinary vertices into classes corresponding to these four types, assigning priority to either unbalanced type $(2,5)$ or $(5,2)$. Write $a_1,a_2$ for the two unbalanced class sizes and $c_1,c_2$ for the $(3,4),(4,3)$ class sizes. Fix a matching obstruction for each ordinary vertex.

For each $(3,4)$ center, its three-vertex incoming shore contains an endpoint in $D$. Otherwise the [local repair for an ordinary incoming shore](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b4fec9090043480e930af03c440f118f2da7df8f/docs/research/six-regular-oriented-split/README.md#trial-splits-inside-the-smaller-shore) would give a split. Select one such endpoint. We show $c_1\le2r$ by bounding how many centers can select an endpoint, and then accounting for the exceptional case of three selections.

## Three centers using a common endpoint

An endpoint selected by four distinct centers would have those centers among its six outgoing neighbors. The four outgoing Hall targets at each center also belong to that six-point set. At least two must therefore be other centers, so the four centers would induce at least eight arcs. Ordinary vertices induce an oriented graph, and four such vertices have at most six arcs. Thus at most three centers can select any given endpoint.

Let one endpoint be selected by exactly three centers and write $C$ for their set. Each of the three outgoing shores contains another center, since four of the endpoint's six targets are needed and only three lie outside $C$. Each center thus has at least one successor in $C$. The induced graph on $C$ is oriented, so it must be a directed triangle. Each outgoing shore consequently consists of its center's successor on the triangle and the same three vertices $Z$ outside $C$.

No incoming shore of one of these centers can contain another triangle vertex. The successor cannot be an incoming neighbor because the center is ordinary. If the predecessor were on the incoming shore, the Hall arcs would include its arc to the successor. This is the reverse of the triangle arc, again impossible. All three points of $C$ point to every vertex of $Z$. Each vertex of $Z$ also receives from the three incoming witnesses of any of the three centers, so those witnesses are the same set $W$ for all three centers. They have identical out-neighborhood $C\cup Z$.

If a witness in $W$ is ordinary, its six in-neighbors are outside $W\cup C\cup Z$. The other witnesses do not point to it, and its ordinariness excludes all successors from its incoming rows. The three columns of $Z$ already receive from $W\cup C$ and admit all six rows in the missing-arc matching. Each of the other three columns, in $C$, receives from all of $W$, so at most three of the six rows forbid that column. Choose distinct rows for those three columns greedily and match the remaining three rows to $Z$. This is an ordinary split. Therefore $W\subseteq D$.

Such triples $W$ are disjoint when distinct. They consist of twins, meaning vertices with the same out-neighborhood. If two intersect, their common out-neighborhood is the same six-point set. In a triple of witnesses associated with $C,Z$, all out-neighborhood twins must be in $W$ because every column of $Z$ already receives six arcs from $W\cup C$, and a vertex of $C$ cannot be a twin of a witness because it cannot point to itself. Thus overlapping triples coincide. Each triple serves at most three distinct centers in all, since each common out-neighborhood would otherwise give the same four-center contradiction. Sum the capacities over these disjoint triples at three per triple and the other endpoints at two each. This proves $c_1\le2r$. Reversal proves $c_2\le2r$.

## The unbalanced witnesses

At a $(2,5)$ center $v$, the two incoming witnesses have common out-neighborhood $T\cup\{v\}$ for its five-vertex outgoing shore $T$. Different ordinary centers cannot share a witness, since then each center would point to the other in the witness's common out-neighborhood, producing a digon. The two witnesses of each such center, across all centers in that class, are therefore distinct.

An ordinary such witness $x$ cannot be a $(5,2)$ center. The five incoming witnesses and $x$ saturate the indegree of each of its two outgoing Hall targets. The out-twin of $x$ also points to these targets and cannot be an incoming witness of $x$, because it cannot point to $x$. The indegree would exceed six.

The ordinary witness $x$ cannot be a $(4,3)$ center either. Its four incoming witnesses, itself, and its out-twin again exhaust all six predecessors of each of its three outgoing Hall targets. Here the original $(2,5)$ center $v$ belongs to the common out-neighborhood of $x$ and its twin. Its outgoing arcs include all five other vertices of that neighborhood. Thus $v$ points to at least two of the three targets. It is distinct from $x$, its twin, and the four incoming witnesses of $x$: as an out-neighbor of ordinary $x$, it cannot also point to $x$. This exceeds indegree six at those targets.

It follows that each ordinary witness of a $(2,5)$ center is in its own unbalanced class or in the $(3,4)$ class. Thus $2a_1\le r+a_1+c_1$. Reversal gives $2a_2\le r+a_2+c_2$. Summing gives
$$
n=r+a_1+a_2+c_1+c_2\le3r+2(c_1+c_2)\le11r\le22b.
$$

If $n\ge177$ and $b\le8$, there is an ordinary split. If $b\ge9$, the [degree-six density theorem](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8240098078) gives twenty-one cycles at $n\ge85$. The [Lean lifting theorem](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/87ad0f5f666110f76853984f50d42a4a3715840b/docs/research/regular-tournament-eleven-split/lean/SplitLiftsPacking.lean) then transfers the full smaller-order result in each split case. This proves the finite reduction.

Lean checks the four-center count, equality of the saturated witness sets, the incidence bound, and the order bound. The Hall and graph arguments are given above. [Lean replay](SixFinite.lean) The Codex GPT-6 older-literature agent developed the incidence argument and the finite reduction. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

~~~sh
sh replay.sh "$topic_git_checkout" "$topic_mathlib_environment" "$fresh_output"
~~~
