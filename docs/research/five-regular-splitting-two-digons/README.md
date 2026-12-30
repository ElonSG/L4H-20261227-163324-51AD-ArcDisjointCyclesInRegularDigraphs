# Splitting five-regular digraphs with exactly two digons

Every loopless five-regular digraph on at least 18 vertices with exactly two digons admits a split at a vertex outside them. The conclusion reduces the packing case to the full five-regular result at one fewer vertex. The [earlier inequalities on digon incidences](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8237554222) give a split at order at least 26 when specialized to two digons.

Let $D$ be the set of digon endpoints, of size three or four, and write ordinary for vertices outside $D$. Suppose no ordinary vertex can be split. Use the earlier partition into Hall-center types $(2,4),(4,2),(3,3)$, assigning any vertex which admits an unbalanced obstruction to an unbalanced class. Write $a_1,a_2,c$ for their counts. The two unbalanced classes each have size at most $|D|$ by the [witness argument](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/80b19e71ab33aada8d71ca2aecd3ae4598aeaf7d/docs/research/five-regular-reduction-through-63/README.md#witnesses-for-the-unbalanced-obstructions). For each balanced center choose an ordered arc $a\to b$ with $a\in S\cap D$ and $b\in T\cap D$, where $S,T$ are its Hall shores.

## A chosen arc has at most one balanced center

Set $A=N^+(a)\setminus\{b\}$, $B=N^-(b)\setminus\{a\}$, and $X=A\cap B$. Each set $A,B$ has four elements and all centers assigned to $a\to b$ belong to $X$. If $|X|=4$, the two incoming and two outgoing shore vertices other than $a,b$, together with the center, would have to be five different elements of this size-four set. If $|X|=3$, each center has a predecessor and a successor in $X$. If there are two ordinary centers $x,y$, there is an arc between them, since each has two distinct incident neighbors in $X$. Relabel the centers so that $x\to y$. With $z$ the third point of $X$, we obtain $z\to x\to y\to z$, whereas the Hall obstruction at $x$ requires $z\to y$. This is impossible because $y$ is ordinary.

It remains to exclude two centers in $X=\{x,y\}$. Write $A\setminus X=\{s,t\}$ and $B\setminus X=\{u,v\}$. These four vertices and $a,b$ are six different vertices. We prove $u,v,s,t\in D$.

Throughout the proof a split at an ordinary point is a matching of its five predecessor rows to its five successor columns, along missing arcs. The row and column labels at an ordinary point are disjoint, so equality cannot obstruct a match. A column whose existing predecessors are all outside the remaining rows is available to every such row.

### If there is no arc between the centers

The incoming shores at both centers are $\{a,u,v\}$ and the outgoing shores are $\{b,s,t\}$. Every vertex of $\{a,u,v\}$ has out-neighborhood $\{b,x,y,s,t\}$. Every vertex of $\{b,s,t\}$ has in-neighborhood $\{a,u,v,x,y\}$.

If $u$ is ordinary, none of its predecessors can be among $\{a,u,v,x,y\}$. The columns $b,s,t$ are therefore available to every row. The columns $x,y$ each have at most two forbidden rows because they already receive three arcs from $\{a,u,v\}$. Match those two columns to distinct rows, then use the three unrestricted columns. Hence $u\in D$ and the same holds for $v$. Reversal gives $s,t\in D$.

### If there is an arc between the centers

Relabel so that $x\to y$. The incoming shore at $x$ is $\{a,u,v\}$, and the outgoing shore at $y$ is $\{b,s,t\}$. Its other choices consist of the following. The outgoing shore at $x$ either contains both $s,t$ or contains $y$ and one of $s,t$. The incoming shore at $y$ either contains both $u,v$ or contains $x$ and one of $u,v$. In every case the column $b$ already receives from $a,u,v,x,y$. We show that ordinary $u$ or ordinary $v$ could split.

If both remaining shores use the two exterior points, the two vertices $u,v$ both have out-neighborhood $\{b,x,y,s,t\}$. The three columns $b,s,t$ are saturated by $a,u,v,x,y$. None of these can be a predecessor of an ordinary $u$ or $v$: the two vertices are loopless and have no arc to each other, $a$ already uses its five slots in $\{b\}\cup A$, and both $x$ and $y$ receive from $u$ and $v$. Apply the same matching as in the case without an arc between the centers.

If both remaining shores use one center, choose names so that the outgoing shore at $x$ is $\{b,y,s\}$ and the incoming shore at $y$ is $\{a,x,u\}$. The vertex $u$ points to $b,x,y,s,t$, while $v$ points to $b,x,y,s$ and one further vertex $z$. The columns $b,s$ each receive exactly from $a,u,v,x,y$. If $u$ is ordinary, among these five vertices only $v$ could be its predecessor. If $v$ is such a predecessor, assign it to $t$, since its fifth successor is then $u$. Otherwise choose a row for $t$, which has at most two forbidden rows since it already receives from $a,u,y$. Choose distinct remaining rows for $x,y$, each of which has at most two forbidden rows. The final two rows match $b,s$. If $v$ is ordinary, none of $a,u,v,x,y$ is its predecessor. Choose a row for $z$ (it already receives from $v$), distinct remaining rows for $x,y$, and any remaining rows for $b,s$.

If the outgoing shore at $x$ uses both exterior points and the incoming shore at $y$ is $\{a,x,u\}$, the columns $b,s,t$ are saturated by $a,u,v,x,y$. The out-neighborhood of $u$ is $\{b,x,y,s,t\}$, and $v$ points to $b,x,s,t$ and one more point $z$. For ordinary $u$, if $v$ is its predecessor then $v$ can be assigned to $y$, because its fifth successor is then $u$. The remaining rows can match $x$ and the three unrestricted columns. If $v$ is absent, choose rows for $x,y$ and finish with the unrestricted columns. For ordinary $v$, among the five predecessors saturating $b,s,t$, only $y$ can be a row. If it is absent, match $x,z$ and finish with $b,s,t$. If it is present, it can match to $x$ because $x\to y$. Assign it to $x$ if another row can match to $z$, or to $z$ if it is the only row that can match there. In the latter case another row can match $x$. In either case the other rows match $b,s,t$.

Finally, suppose the outgoing shore at $x$ is $\{b,y,s\}$ and the incoming shore at $y$ uses both exterior points. Then $u,v$ both have out-neighborhood $\{b,x,y,s,t\}$. The columns $b,s$ are saturated by $a,u,v,x,y$, none of which can be a predecessor of ordinary $u$ or $v$. The column $t$ already receives from $a,u,v,y$, so at most one row is forbidden there. Choose a row for $t$, distinct remaining rows for $x,y$ (each has at most two forbidden rows), and finish with $b,s$.

These cases prove $u,v\in D$. Reversal proves $s,t\in D$ by the same four cases. This would give six different vertices of $D$, contradicting the presence of exactly two digons. Thus a chosen arc has at most one balanced center.

## Counting the two-digon case

Let $e$ count arcs inside $D$. The chosen-arc bound gives $c\le e$. Since each undirected pair supports at most one arc except for the two digons, $e\le5$ for $|D|=3$ and $e\le8$ for $|D|=4$. The first case gives $n\le3|D|+e\le14$.

Suppose $|D|=4$ and reverse all arcs if needed so that $a_1\ge a_2$. Write $k$ for the number of arcs from the first unbalanced class to $D$. At least $a_1$ of the first class's witnesses are in $D$, because its $2a_1$ distinct witnesses each lie in $D$ or the first unbalanced class. Each endpoint can send at most three arcs within $D$. The total number of arcs within $D$ sent by these witnesses is therefore at least $e-3(4-a_1)$. Each first-class center points to all the same targets in $D$ as either witness, and a center has only two witnesses. Thus $2k\ge e-3(4-a_1)$.

There are at least $a_2$ arcs into $D$ from the second class, by reversing its distinct witness count. The chosen ordered pairs for balanced centers give at least $c$ additional arcs into $D$. The total count into $D$ from ordinary vertices is $20-e$. Therefore $k+c+a_2+e\le20$. With $n\ge18$, the integer inequalities force
$$
n=18,\qquad e=c=6,\qquad a_1=a_2=4,\qquad k\le4.
$$
[Lean finite bounds](TwoDigons.lean)

In this last case all four endpoints are witnesses to the first unbalanced class. Since $k<e$, some first-class center uses two distinct endpoints as twins. They cannot be partners of the same digon, since out-neighborhood twins do not send arcs to each other. Their common out-neighborhood must include their respective partners, so the two arcs to each other's partners exhaust the $e-4=2$ arcs in $D$ outside the digons. Each twin therefore has exactly two out-neighbors in $D$. Every one of the six arcs in $D$ is used by a balanced center's chosen ordered pair, since $e=c=6$. The twins must send to two different balanced centers each, with no overlap between the two pairs of centers. They also both send to the one first-class center for which they are witnesses. These arcs fill the ordinary part of each twin's out-neighborhood, contradicting their equality. This finishes the proof.

The Codex GPT-6 older-literature agent developed the two-center exclusion and final counting. Original additions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

~~~sh
sh replay.sh "$topic_mathlib_environment" "$fresh_output"
~~~
