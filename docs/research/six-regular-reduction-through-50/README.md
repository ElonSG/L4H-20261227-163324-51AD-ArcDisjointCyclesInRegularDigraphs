# Six-regular cycle packing reduces to orders through 50

The twenty-one-cycle packing conjecture for finite nonempty loopless six-regular digraphs without parallel arcs reduces to orders through 50. We use every regular missing-arc split, including at a digon endpoint when the matching avoids the diagonal. The [Lean lifting theorem](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/87ad0f5f666110f76853984f50d42a4a3715840b/docs/research/regular-tournament-eleven-split/lean/SplitLiftsPacking.lean) applies to such a split.

Write $b$ for the digon count and $D$ for the endpoint set with $r=|D|$. A vertex outside $D$ is ordinary. Assume no split exists at any vertex. Use the ordinary Hall classes $A_1,C_1,C_2,A_2$ for shore sizes $(2,5),(3,4),(4,3),(5,2)$. Give either unbalanced type priority over a balanced type. Write $a_i,c_i$ for their sizes, $w_i$ for the numbers of endpoint witnesses of the unbalanced classes, and $u_1,u_2$ for the out-twin centers in $C_1$ and the in-twin centers in $C_2$, respectively. A twin has the same neighborhood in the indicated direction.

## The smaller balanced shore has at least two endpoints

Consider a $(3,4)$ center $v$. The [ordinary trial repair](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b4fec9090043480e930af03c440f118f2da7df8f/docs/research/six-regular-oriented-split/README.md#trial-splits-inside-the-smaller-shore) excludes a wholly ordinary incoming shore. Suppose the smaller shore is $S=\{x,y,e\}$ with $x,y$ ordinary and $e\in D$. Write $T$ for its four-point outgoing shore. Each member of $S$ sends to $v$ and all of $T$, leaving only one extra successor. Call a vertex outside $S\cup\{v\}$ a full blocker if it sends to all of $T$. There are at most two. In the absence of full blockers there is at most one bad pair of external rows sending to the same three columns of $T$. These are the possibilities in the [four-column matching argument](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b4fec9090043480e930af03c440f118f2da7df8f/docs/research/six-regular-oriented-split/README.md#four-columns-after-removing-the-extra-rows).

Suppose full blockers exist. If an ordinary trial vertex $x$ is a source inside $S$, its matching can fail only if both full blockers send to $x$ and both forbid the same extra column $f$. Their out-neighborhoods are then $T\cup\{x,f\}$. If $f$ is neither $v$ nor $y$, the other ordinary trial $y$ has at most one internal predecessor, since $x$ does not send to it, and neither blocker sends to it. Thus $y$ splits. Otherwise the two blockers both send only to $T$ and vertices in $\{x,y,v\}$.

If neither ordinary trial is a source, both have one internal predecessor. If one had two, the other members of $S$ would use their only extra arcs on it, and it could not send back to the other ordinary trial vertex. At a trial with one internal predecessor, use it for the extra successor. The trial then works if it has no full blocker as a predecessor, or only one that can use $v$. For both trials to fail, either two blockers both send to $x,y$, or one blocker sends to $v,x$ and the other to $v,y$. A blocker with arcs to $v,x$ has no room for $y$, and vice versa. In either double failure, both blockers send only to $T$ and vertices in $\{x,y,v\}$.

If no full blocker exists, a trial with at most one internal predecessor can fail only if both bad rows $p,q$ occur and both send to $v$. For a source trial they also must both send to its extra successor. If both ordinary trials have at most one internal predecessor, failure at both gives $N^+(p)=N^+(q)=Q\cup\{v,x,y\}$ for their common three-point subset $Q\subset T$. If one ordinary trial has two internal predecessors, the other is a source whose extra successor is that first vertex. Failure of the source again gives those same neighborhoods.

In the full blocker case take $R=T$, and in the bad pair case take $R=Q$. Let $p,q$ be the two external blockers. Every vertex of $R$ receives from exactly $x,y,e,v,p,q$. No arc goes from $R$ to $R$, and no vertex of $R$ sends to the ordinary predecessors $x,y,v$. At a trial vertex in $R$, the rows $p,q$ therefore only forbid diagonal matches. The row $v$ forbids at most three columns, since it sends to all of $R$ and cannot itself be a column. The row $e$ forbids at most three, since it sends to $T\cup\{v\}$, has at most one further successor, and may forbid a diagonal. The ordinary rows $x,y$ each forbid at most two. Assign $v,e,x,y$ in this order, with at least one available column each time. The final two rows have only their distinct possible diagonals forbidden, so they also match. This split contradicts the hypothesis. By reversal every $(4,3)$ center also has two endpoints in its smaller shore.

## Marked endpoints account for the twin exceptions

In the undirected graph of digons, mark all vertices of a component that is not a star and all leaves of a star with at least two edges. A two-vertex component has no marked endpoint. We show that an out-twin center of type $(3,4)$ whose smaller shore contains just two digon endpoints contains at least one marked endpoint. Reversing the digraph gives the same statement for in-twin centers.

Write the smaller shore as $S=\{e,f,x\}$ with $e,f\in D$ and $x$ ordinary, and $T$ for the four-point outgoing shore. Each column of $T$ receives from $S\cup\{v,w\}$, where $v$ is the center and $w$ is its twin. The two twins cannot point to any point of $S$, since $v$ is ordinary. If $x$ has no predecessor within $S$, the source trial works with at most one full blocker among its rows. If it has just one, the only obstruction to the trial is a full blocker $p$ sending to both $x$ and $v$. In that case the six incoming rows at a vertex $z\in T$ are $S\cup\{v,w,p\}$. Its outgoing columns omit $T$ by saturation and omit the ordinary vertices $v,x$. The row $p$ only forbids a diagonal. The rows $v,w$ forbid at most two and three columns respectively, the rows $e,f$ each at most two, and the row $x$ at most one. Hence any one to three rows have at least three columns available in their union, any four have at least four, and any five include $x$ or $p$, giving at least five. For all six rows only the column $p$ could be unavailable to the row $p$, and $x$ can match it since $p\to x$ and $x$ is ordinary. Hall's theorem gives a split.

It remains that $e,f$ each send to $x$, using their only successor outside $T\cup\{v\}$. All their digon partners therefore lie in $T$. Suppose both $e,f$ are unmarked. They are centers of stars, where either endpoint of a single-edge component can play this role. They are in different components because two unmarked vertices in the same component would be partners, which is impossible as neither can be in $T$. Their partners in $T$ are distinct leaves, each with just one partner in $S$. If there are at least three such leaves, some leaf has at most one successor in $T$ since each of the four vertices of $T$ has at most one predecessor in $T$. If there are only two leaves $p,q$, the components are isolated edges. Both leaves sending to at least two vertices of $T$ would use all four remaining incoming slots in $T$, forcing both arcs between $p,q$ as they cannot send to themselves. That would contradict their isolated digons. In either case a leaf has at most one successor in $T$. The [mate trial](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/3977ce3181c8840a72726a2bd2ab510afe4c39a1/docs/research/six-regular-two-digons/README.md#a-twin-center-needs-three-digon-endpoints) splits that leaf, using that its only partner is its point of $S$. This contradicts no split.

## Endpoint selections and paths

For each $C_1$ center, select two endpoints from its smaller shore, or three for an out-twin center if its shore consists of endpoints. Each endpoint is selected at most twice. Otherwise the [saturated witness configuration](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/437ab8cdf2fc8f39043612780aac2e29a29b9633/docs/research/six-regular-finite-reduction/README.md#three-centers-using-a-common-endpoint) would give three witnesses $W$ and a triangle of ordinary centers $C$. The witnesses have common out-neighborhood $C\cup Z$, where $Z$ has size three. Every vertex $z\in Z$ receives from exactly $W\cup C$. Its outgoing columns avoid $C$ by ordinariness and $Z$ by saturation. Thus the three witness rows forbid only diagonals. Each center row forbids at most two columns, since it sends to all of $Z$ and to its successor in the triangle, and the center itself is not a column. Match the center rows greedily and then match the remaining three witness rows to three columns avoiding the diagonals. This contradicts no split.

An endpoint witnessing a center of $A_1$ is used as a witness once and can be selected by at most one $C_1$ center, by the [earlier witness bound](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/2a75c4c0edc80fce94bc3d989005f9b53e998eae/docs/research/six-regular-reduction-through-72/README.md#counting-endpoint-selections). Thus each endpoint has at most two uses in total, counting its selections and its use as a witness. A witness endpoint or an endpoint with two selections is covered: it has a two-arc path to every digon partner through an ordinary center in $A_1\cup C_1$, by the [covered-endpoint argument](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/2a75c4c0edc80fce94bc3d989005f9b53e998eae/docs/research/six-regular-reduction-through-72/README.md#four-cycles-through-the-digon-endpoints). A single selection still gives a path to all but at most one digon partner. The four target vertices of its center's larger shore are all successors of the endpoint. They omit the center itself and can omit only one further successor.

In direction $i$, put $P_i=w_i+2c_i+u'_i$, where $u'_i$ counts twin centers receiving three selections. Put $E_i=u_i-u'_i$. Each of the $E_i$ exceptional centers has a marked selection. A component with $h$ edges and $v$ vertices has at most $2(2h-v)$ marked vertices. A single edge has none. A larger star has $v=h+1$ and $h\le2(h-1)$ leaves. Another tree has $v=h+1\ge4$ vertices, so $v\le2(h-1)$. A connected component containing a cycle has $v\le h$, so $v\le2(2h-v)$. Summing marked vertex capacities yields
$$
E_i\le4(2b-r),\qquad P_i\le2r.
$$
The [matching bound on unbalanced witnesses](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/3977ce3181c8840a72726a2bd2ab510afe4c39a1/docs/research/six-regular-two-digons/README.md#counting-the-two-hall-directions) gives $3a_i\le2(w_i+u_i)$. That argument uses directed degree six and the ordinariness of the unbalanced centers. Together with $E_i\le c_i$ it gives
$$
3(a_i+c_i)\le2P_i+2E_i-c_i\le 2P_i+E_i.
$$
Hence $3n\le 3r+16b\le22b$.

## A component bound for four-cycles

In one direction, write $P$ for the number of uses on a digon component, $L$ for the number of its marked selections and $h$ for the number of its digons. We construct $k$ arc-disjoint four-cycles in the component with $2P+L\le6h+4k$. All cycles use two ordinary middle vertices from the indicated Hall classes and avoid digon arcs. Joining two opposite paths at both ends of a digon gives a simple four-cycle, since a shared middle vertex would make a digon with an ordinary vertex.

For a single digon, if both endpoints have two uses, both are covered and provide one four-cycle. Otherwise $P\le3$. As $L=0$, this gives the bound.

For a component that is not a star, take a maximum matching of size $d$. A matched pair whose two endpoints have two uses gives a four-cycle. The other matched pairs each account for a distinct unit of unused capacity. If there are $v$ vertices, the resulting number $k$ therefore satisfies $P+d\le2v+k$. Moreover $2v-d\le2h$: a connected component with a cycle has $v\le h$, and a tree that is not a star has two disjoint edges. Since $L\le P$, $2P+L\le6h+3k$ follows. The cycles are arc-disjoint because the matched endpoint pairs are disjoint.

For a star with $h\ge2$ leaves, let $m$ be the number of uses at its center and $P_0=P-m$ the total uses at its leaves. Here $L\le P_0$. If $m=0$, then $P_0\le2h$ suffices. If $m=1$, there is a path from the center to all but at most one leaf through an ordinary middle vertex. If one of these leaves has two uses, its return path completes a four-cycle. In the absence of such a leaf, $P_0\le h+1$ and $2P+L\le3h+5\le6h$. If $m=2$, the center is covered. A leaf with two uses completes a four-cycle, so in the absence of such a cycle $P_0\le h$ and $2P+L\le3h+4\le6h$. Whenever we take a cycle, $2P+L\le6h+4$ by capacity alone. Take just one cycle in a star.

All three cases therefore give $2P+L\le6h+4k$. They also give a witness bound of $w\le h+k$ within the component. Indeed, witnesses are distinct, and a component with more witnesses than edges must be a tree with all its vertices witnesses. All endpoints are then covered and the construction gives at least one cycle.

Summing gives $2P_i+E_i\le6b+4k_i$ and $w_i\le b+k_i$ in each direction. Cycles from different components use disjoint endpoint sets. The two directions use ordinary middle vertices from disjoint classes, so all $k_1+k_2$ cycles may be used together.

If $k_i=0$ and $E_i=4(2b-r)$, every component attains equality in its marked-vertex bound, and every marked vertex is used twice for selections. From the component count, equality is possible only for isolated edges, stars with two leaves and trees on four vertices that are not stars. The last case gives a four-cycle because all its vertices are covered. In a two-leaf star the two leaves are covered, and any use of the central endpoint gives a path to at least one leaf, also giving a four-cycle. Hence the witnesses must all be on isolated edges and at most one witness can occupy each isolated edge. There are $2b-r$ two-leaf stars since each contributes one to that difference, so
$$
w_i\le b-2(2b-r).
$$

## A four-cycle uses paths from both directions

If an endpoint $p$ is covered in both directions, choose any digon partner $q$. The first direction supplies a path $p\to x\to q$ with $x$ in $A_1\cup C_1$. The second supplies $q\to y\to p$ with $y$ in $A_2\cup C_2$. Distinct middles give a simple four-cycle using no digon arcs. Write $k$ for the maximum number of arc-disjoint four-cycles that avoid all digon arcs. The separate directional constructions give $k_1+k_2\le k$. A doubly covered endpoint also gives $k\ge1$.

Consider $b=9,r=15$ when $k=0$. Suppose the two directions contribute at least 36 ordinary vertices. The weighted component bound gives at most eighteen ordinary vertices in each direction, so both attain eighteen. In both directions, $3(a_i+c_i)\le2P_i+E_i\le6b$ now forces equality. Therefore every component has $2P+L=6h$ on both sides.

A star with at least two leaves can attain this equality without a cycle only when the middle has no uses and every leaf has two. Indeed, when the middle has one or two uses the bounds $3h+5$ and $3h+4$ are strictly less than $6h$ for $h\ge2$. The two directions would then cover each leaf, giving a four-cycle. In a component that is not a star, the inequality $P+d\le2v$ is strict enough to rule out equality if $v\le h$, since $d\ge1$. Thus the component is a tree and equality forces $d=2$ and $P=2v-2$. In each direction at most two vertices have fewer than two uses, and every vertex with two uses is covered. If $v\ge5$, at least one vertex is covered in both directions. Consequently every component is either a single edge or a four-vertex path, the unique four-vertex tree that is not a star. These components contribute respectively zero and two to $2b-r$. This contradicts $2b-r=3$.

## Applying the component bound

Suppose $51\le n\le72$. The [density theorem](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8240098078) applies when $b\ge10$. Assume $b\le9$ and no split. The order bound $3n\le3r+16b$ and $r\le2b$ force $b\ge8$ unless $b=7,r=14,n=51$. In that case the digons are pairwise disjoint, so $E_i=0$ and $P_i\le28$. The side bound $3(a_i+c_i)\le56$ gives at most eighteen ordinary vertices in each direction, for a total order of at most fifty. Thus $b\ge8$. Adding the two bounds $3(a_i+c_i)\le2P_i+E_i\le6b+4k_i$ gives
$$
3n\le3r+12b+4(k_1+k_2).
$$
If $b=8$ and $k\le1$, then $r\le16$ gives $3n\le148$, a contradiction.

Suppose $b=9$ and $k=0$. Both sides contribute at most eighteen ordinary vertices, by $3(a_i+c_i)\le54$. Thus $r\ge15$. If $r=15$, both sides must attain eighteen, and the preceding argument supplies one four-cycle. We may therefore assume $r\ge16$. For $r\ge16$, the incidence bounds force $E_i+4r=72$ if a side contributes eighteen ordinary vertices. For $r\ge17$ they also force that equality if a side contributes seventeen. More precisely, Lean checks these implications from
$$
\begin{aligned}
3(a_i+c_i)+c_i&\le2P_i+2E_i,\
2P_i+E_i&\le54,\
P_i&=w_i+2c_i+u'_i,\
w_i&\le9,\
u'_i+E_i&\le c_i,\
E_i+4r&\le72.
\end{aligned}
$$
In both cases, the sharper witness bound at equality contradicts the same inequalities. Thus for $r=16$ there are at most seventeen ordinary vertices in each direction, and for $r\ge17$ there are at most sixteen. Since $r\le18$, both give $n\le50$. We have proved that for $n\ge51$ and no split there are at least two four-cycles when $b=8$, or at least one when $b=9$.

Remove the digons and the required two or one four-cycles. This leaves at least $6n-24$ or $6n-22$ arcs in a balanced orientation of maximum degree at most six. In both cases seven shortest-cycle deletions using the [two-step girth bound](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/4bd95a7cca8d15e100a16c5db1459cf4e229a889/docs/research/six-regular-density/README.md#packing-with-many-digons) leave at least $2n+1$ arcs. The [reconnection lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b17935b1286b59f13bebdfaf8e8bec51ccadc157/docs/research/order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition) supplies four more cycles for twenty-one in all. The [previous reduction](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8240657244) handles orders above 72 once the lower orders are proved. Induction therefore reduces the conjecture to orders through 50.

[Lean replay](SixThroughFifty.lean) checks the component and order counts and the finite deletion schedules. The matching and graph arguments are given above. The Codex GPT-6 older-literature agent developed the refinements and combined them with the earlier density theorem. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

~~~sh
sh replay.sh "$topic_git_checkout" "$topic_mathlib_environment" "$fresh_output"
~~~
