# Six-regular cycle packing reduces to orders through 72

A finite nonempty loopless six-regular digraph without parallel arcs has a regular missing-arc split outside its digons whenever $n>5r$, where $n$ is its order and $r$ counts the vertices incident with digons. This improves the [previous bound $n>11r$](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8240376609).

Let $D$ be the set of digon endpoints and call vertices outside $D$ ordinary. Suppose no ordinary vertex splits. Use the same partition into Hall classes $A_1,C_1,C_2,A_2$ with shore sizes $(2,5),(3,4),(4,3),(5,2)$, assigning priority to either unbalanced type. Write $a_i,c_i$ for the class sizes. A vertex has an out-twin if another vertex has the same outgoing neighborhood. Define $u_1$ to count the out-twin centers in $C_1$, and $u_2$ to count the in-twin centers in $C_2$.

## The smaller shore at a twin center

Let $v\in C_1$ have out-twin $w$, and let $S,T$ be its three incoming and four outgoing Hall vertices. Each $x\in S$ sends to $v$ and all of $T$, so has at most one outgoing arc inside $S$. Each vertex of $T$ has the five distinct predecessors in $S\cup\{v,w\}$. Here $w\notin S$, since $v\notin N^+(v)=N^+(w)$, and $w$ cannot point to any vertex of $S$, since $v$ is ordinary. Thus when trying a split at $x\in S$, at most one external predecessor row of $x$ forbids each column of $T$. Across all such trials there is at most one external vertex $h$, distinct from $w$, that points to all of $T$.

Assume $S$ has at least two ordinary vertices $x_1,x_2$. If one has two incoming arcs inside $S$, the other has internal indegree zero. Indeed, both of the other vertices then use their only possible internal outgoing arc to point to the first, and the first cannot send an arc back to an ordinary predecessor. If both ordinary vertices have internal indegree one, then at least one does not receive from a full blocker that also sends to $v$: the only possible full blocker $h$ could then send to the four vertices of $T$, to $v$, and to at most one vertex of $S$. Thus we can choose an ordinary $x\in S$ with internal indegree zero, or with internal indegree one and no predecessor row that sends to both $v$ and every vertex of $T$.

The split columns at $x$ are $T\cup\{v,y\}$, where $y$ is its extra successor. If there is an internal predecessor $z$, assign it to $y$. Ordinariness gives $z\ne y$, and $z$ already sends to $x,v$ and all of $T$. Use the full blocker for $v$ if it occurs. Otherwise use any available external row, since at most three external predecessors can send to $v$.

With internal indegree zero, all rows are external. If a full blocker occurs and can use $y$, assign it there and choose a different available row for $v$. If the blocker cannot use $y$, it already sends to $x,y$ and all of $T$, so assign it to $v$. Some other row is available for $y$ because $x$ already sends to $y$, leaving at most five incoming arcs there from the six trial rows. If no full blocker occurs, choose a row for $y$ and then a different available one for $v$.

Four rows remain in each case. Every column of $T$ forbids at most one of them and each row has an available column. Any two or more rows have all four columns in the union of their available columns. Hall's theorem gives the remaining matching, contradicting the assumption on ordinary splits. Therefore each out-twin center in $C_1$ has at least two digon endpoints in its smaller shore. Reversal gives the corresponding statement in $C_2$.

## Counting endpoint selections

For each center in $C_1$, choose one endpoint from its incoming Hall shore, or two distinct endpoints if it has an out-twin. The [previous local repair](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b4fec9090043480e930af03c440f118f2da7df8f/docs/research/six-regular-oriented-split/README.md#trial-splits-inside-the-smaller-shore) ensures at least one endpoint exists. Let $w_1$ count the digon endpoints that serve as witnesses of $A_1$ centers.

Each of these $w_1$ endpoints can be selected by at most one $C_1$ center. Indeed, let $p$ be such an endpoint with its associated $A_1$ center $v$ and outgoing Hall shore $U$ of size five. Then $N^+(p)=U\cup\{v\}$, and $v$ sends to every vertex of $U$. Any selecting $C_1$ center $s$ belongs to $N^+(p)$ and is distinct from $v$. Hence $s\in U$ and $v\to s$. Its outgoing Hall shore lies in $N^+(p)\setminus\{s,v\}=U\setminus\{s\}$, since $s$ is ordinary and cannot send back to $v$. Its shore has size four and must equal that entire set. Two such centers would therefore send to one another.

An endpoint selected by three or more centers belongs to one of the disjoint [saturated triples](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/437ab8cdf2fc8f39043612780aac2e29a29b9633/docs/research/six-regular-finite-reduction/README.md#three-centers-using-a-common-endpoint). These triples consist of three out-twins with exactly the same six outgoing neighbors. At most three $C_1$ centers can select members of a given triple: each would belong to the common out-neighborhood together with its four outgoing Hall targets, and four such ordinary centers would induce at least eight arcs. Each center makes at most two selections, so the total per triple is at most six. None of the $w_1$ endpoints can belong to a saturated triple, since for a witness $p$ of $A_1$ the argument of the preceding paragraph applies to every $C_1$ center having $N^+(p)$ as a set containing its center and outgoing Hall shore. The remaining endpoints each have capacity two. Summing proves $c_1+u_1+w_1\le 2r$.

The [unbalanced witness argument](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/437ab8cdf2fc8f39043612780aac2e29a29b9633/docs/research/six-regular-finite-reduction/README.md#the-unbalanced-witnesses) gives $2a_1\le w_1+a_1+u_1$. The witnesses are distinct and the ordinary ones are either in $A_1$ or have out-twins in $C_1$. Combining gives $a_1+c_1\le 2r$. Reversal gives $a_2+c_2\le 2r$. Thus $n=r+a_1+a_2+c_1+c_2\le 5r\le 10b$, where $b$ is the number of digons.

## Four-cycles through the digon endpoints

Use the endpoint selections above, on the outgoing side for $A_1,C_1$ and on the incoming side for $A_2,C_2$. On the outgoing side, call an endpoint $p$ covered if, for every digon partner $q$, there is a path $p\to s\to q$ with an ordinary middle vertex $s$ in $A_1\cup C_1$.

Each witness endpoint $p$ of an $A_1$ center $v$ is covered. Its digon partner $q$ lies in $N^+(p)$ and differs from the ordinary $v$. The vertex $v$ sends to every other vertex of $N^+(p)$. Each endpoint selected by at least two $C_1$ centers is covered as well. Fix its partner $q$. Any such center $s$ lies in $N^+(p)\setminus\{q\}$, and its four outgoing Hall vertices lie in $N^+(p)\setminus\{s\}$. If two centers both avoid $q$ in their outgoing Hall shores, each points to all four vertices of $N^+(p)\setminus\{s,q\}$ and hence to the other center. This is impossible for ordinary centers. Finally each member of a saturated triple is covered by the same argument applied to the triple's three common centers, whose incoming Hall shores are all the triple. Their actual endpoint selections are immaterial to these paths.

Set $s_i=2r-w_i-c_i-u_i$. On the outgoing side, at most $s_1$ endpoints are uncovered. Indeed, the capacities are six for a saturated triple, one for each $A_1$ witness endpoint, and two for each remaining endpoint. These sum to $2r-w_1$. There are exactly $c_1+u_1$ selections. Every uncovered endpoint lies in the last category and uses at most one of its two slots, so it accounts for at least one unit of unused capacity. Reversal shows at most $s_2$ endpoints fail to have paths in the opposite direction through $A_2\cup C_2$. The earlier witness inequalities imply
$$
s_1+s_2\le 4r-a_1-a_2-c_1-c_2=5r-n.
$$

Choose a maximal matching of $d$ digon pairs. It has $d\ge r-b$: every unmatched endpoint is incident to a digon, and a digon cannot have two unmatched endpoints. Thus there are at least $r-2d$ distinct digons outside the matching. On the outgoing side, at least $d-s_1$ matched pairs are covered at both endpoints. Join the corresponding paths $p\to s\to q$ and $q\to t\to p$. Their middle vertices are distinct since a shared ordinary middle vertex would make a digon with $p$. Thus each pair gives a simple directed four-cycle. These cycles are arc-disjoint because each arc uses one endpoint of its assigned matching pair. Reversal gives a second collection using the disjoint middle classes $A_2,C_2$, so no arc of this second collection can occur in the first. Neither collection uses a digon arc. We obtain at least
$$
2d-s_1-s_2 \ge n-3r-2b \ge n-8b
$$
arc-disjoint four-cycles in addition to all the digons, conditional on no ordinary split.

## Applying the split and four-cycle bounds

For $n\ge85$ and $b\le8$, the no-split inequality fails, since $10b\le80$. For $n\ge85$ and $b\ge9$, the [degree-six density bound](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8240098078) already gives twenty-one cycles.

For $73\le n\le84$ and $b\le7$, the split bound applies. For $b\ge10$, the density bound applies at all these orders. With no split and $b=8$, choose two of the guaranteed four-cycles, and with $b=9$ choose one. Remove them and all the digons. In both cases the remaining orientation is balanced and has maximum directed degree at most six. Starting at $6n-24$ arcs in the first case, or $6n-22$ in the second case, delete seven successive shortest cycles. At each step the [two-step girth bound](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/4bd95a7cca8d15e100a16c5db1459cf4e229a889/docs/research/six-regular-density/README.md#packing-with-many-digons) gives the lower-bound update $M\mapsto\lceil(291M-291n)/253\rceil$ on arc counts. The [Lean replay](SixFiniteTight.lean) checks all twelve orders and both starting counts. Each final remainder has at least $2n+1$ arcs, so the [reconnection lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b17935b1286b59f13bebdfaf8e8bec51ccadc157/docs/research/order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition) supplies four further cycles. Each case yields twenty-one cycles in total.

The [Lean split lifting theorem](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/87ad0f5f666110f76853984f50d42a4a3715840b/docs/research/regular-tournament-eleven-split/lean/SplitLiftsPacking.lean) transfers a packing from the full smaller-order result in the split branch. Induction therefore reduces the degree-six conjecture to orders through 72.

Lean checks the residual matching criterion, the choice of ordinary trial, the incidence bound, the four-cycle count and the deletion schedules. The graph argument is given above. The Codex GPT-6 older-literature agent developed this refinement. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

~~~sh
sh replay.sh "$topic_git_checkout" "$topic_mathlib_environment" "$fresh_output"
~~~
