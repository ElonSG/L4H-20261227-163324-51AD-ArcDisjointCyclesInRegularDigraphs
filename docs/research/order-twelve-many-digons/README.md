# Cycle packing on twelve vertices with at least five digons

A loopless 5-regular digraph on twelve vertices without parallel arcs contains at least fifteen arc-disjoint simple directed cycles if it has at least five digons. A digon is an unordered pair carrying an arc in each direction. Removing its two arcs for each of the $b$ digons leaves a balanced oriented graph $H$ with $60-2b$ arcs. A balanced graph has equal incoming and outgoing degrees at every vertex. It suffices to find $15-b$ arc-disjoint cycles in $H$.

## A directed triangle at forty-nine arcs

A balanced oriented graph on twelve vertices has degrees at most five. If it has at least 49 arcs, some vertex $v$ has indegree and outdegree five. Let $S$ be its five in-neighbors, $T$ its five out-neighbors, and $w$ the one remaining vertex. If there is no directed triangle, no arc runs from $T$ to $S$. The total indegree on $S$ is at most $\binom52+5=15$, from internal arcs of $S$ and arcs from $w$. The total outdegree on $T$ is at most 15 by the reverse count. Adding the common indegree and outdegree at each of $v$ and $w$ gives a total arc bound of $15+15+5+5=40$, a contradiction.

The next count also gives a quantitative lower bound on the number of directed triangles.

Apply the missing-pair count from the nine-vertex analysis to a balanced oriented graph on twelve vertices. Let $m$ count arcs and let $F$ be the undirected graph of missing pairs. Write $M=66-m$ for the number of missing pairs, $h_v$ for the degree of $v$ in $F$, $Q=\sum_v h_v^2$, and $t$ for the number of triangles in $F$. The indegree and outdegree at $v$ are both $(11-h_v)/2$, so every $h_v$ is positive and odd. [Nine-vertex analysis by loning](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8206743356)

By inclusion-exclusion, the number of triples with all three pairs present is

$$
\binom{12}{3}-10M+\sum_v\binom{h_v}{2}-t.
$$

Every transitive triple contributes to the count of pairs of arcs leaving its source. If $T$ denotes the number of directed triangles, subtracting this count gives

$$
T\ge\binom{12}{3}-10M+\sum_v\binom{h_v}{2}-t
 -\sum_v\binom{(11-h_v)/2}{2}
=\frac{143}{2}-6M+\frac{3Q}{8}-t
\ge\frac{143}{2}-\frac{17M}{3}+\frac{5Q}{24}.
$$

The last inequality uses $3t\le\sum_v\binom{h_v}{2}=(Q-2M)/2$. Since $h_v$ is positive and odd, $(h_v-1)(h_v-3)\ge0$, so $Q\ge8M-36$. This yields $T\ge64-4M$. The bound is positive for $m\ge51$.

For $m=50$, equality $T=0$ would force equality in both bounds: $h_v\in\{1,3\}$ for every $v$, and every pair of neighbors of any vertex of $F$ adjacent in $F$. With $\sum_v h_v=32$, ten vertices have degree three and two have degree one. The closed-neighborhood property makes every connected component of $F$ a clique: a shortest path of length two or more could be shortened across its first two edges. Each degree-three vertex therefore belongs to a four-vertex clique component. The number of degree-three vertices would be a multiple of four, contradicting ten. Hence $m\ge50$ always gives a directed triangle.

## Counting arcs around a shortest cycle

Let $C$ be a shortest directed cycle in a balanced oriented graph on twelve vertices, with length $g\ge7$. Its vertices have no chords. A chord between two nonconsecutive vertices, in either direction, would close a shorter cycle.

Let $u$ be outside $C$. If an arc goes from cycle vertex $a$ to $u$ and another goes from $u$ to cycle vertex $b$, the forward distance on $C$ from $a$ to $b$ is either one or two. The vertices $a,b$ are different because the graph is oriented. If the distance were at least three, the two arcs through $u$ and the return path from $b$ to $a$ would give a cycle of length less than $g$.

If there are both kinds of crossing arcs at $u$, fix one entering and one leaving arc. Each direction then has at most two choices. Two in each direction would require two distinct pairs of allowed successors on the cycle to have two vertices in common. Those successor pairs are different because $g\ge7$. Hence a mixed outside vertex has at most three crossing arcs. An outside vertex with only one direction of crossing arcs can have at most $11-g$ of them. Balance requires that many arcs of the opposite direction among the outside vertices.

Putting $p=12-g$, there are at most

$$
g+p\max(3,p-1)+\binom p2
$$

arcs. The values for $g=7,8,9,10,11,12$ are $37,26,21,17,14,12$. Thus at least 38 arcs force a cycle of length at most six, and at least 27 arcs force a cycle of length at most seven.

For $g=5,6,7$, use the shortest-cycle representation from the nine-vertex analysis and write $X$ for the vertices outside $C$. The induced graph on $X$ and the crossing neighborhoods at its vertices determine the full graph because $C$ has no chords. At each $x\in X$, let $A_x$ consist of the vertices of $C$ with arcs into $x$, and let $B_x$ consist of the vertices of $C$ receiving arcs from $x$. Their size difference is $d_X^+(x)-d_X^-(x)$ by balance at $x$. [Nine-vertex shortest-cycle replay by loning](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8206743356)

Suppose an outside directed path from $x$ to $y$ has length $\ell$ with $\ell+2<g$. The length-zero path from $x$ to itself is included. Each $a\in A_x$ and $b\in B_y$ connects $a$ to $b$ through $X$ with $\ell+2$ arcs. The endpoints must be distinct, since equal endpoints give a shorter directed cycle. Their forward distance on $C$ is at most $\ell+2$, since otherwise the return path on $C$ closes a shorter cycle. The replays enumerate all disjoint nonempty sets $A_x,B_y$ on a labeled cycle of length five, six or seven meeting this distance condition. They verify that the combined size is at most $\ell+3$. In particular, at a vertex with both types of crossing arc the combined size is at most three.

Consequently, for fixed difference $\delta=d_X^+(x)-d_X^-(x)$, any possible crossing size pair has the form

$$
(|A_x|,|B_x|)=(\max(\delta,0)+s,\max(-\delta,0)+s)
$$

where $s=0$, or $s=1$ and $|\delta|\le1$. The replays first enumerate these size pairs and impose the combined size bound along shortest outside paths. The $g=6$ replay then checks the actual cycle vertex sets if the size bounds alone leave enough arcs.

### Six-cycle and seven-cycle cases

If $g=6$ and $X$ has a directed cycle, it is a chordless six-cycle because $|X|=6$. The outside degree differences are zero and the crossing bound gives at most two arcs at each outside vertex. The graph therefore has at most $6+6+12=24$ arcs.

If $X$ is acyclic, a topological ordering places every outside arc from a smaller to a larger index. For $g=6$ the replay examines all $2^{15}=32768$ subsets of these pairs. From the size constraints, the maximum possible total arc count across all these subsets is at most 31. Exactly three outside graphs reach the size bound 31. For each of them, the replay tries every crossing set assignment with that arc count, enforcing the path distance restrictions and equality of the two crossing degrees at each vertex of $C$. All three fail. Hence when $g=6$ the graph has at most 30 arcs.

If $g=7$, outside cycles are impossible on the remaining five vertices. The same crossing size enumeration on all $2^{10}=1024$ acyclic arc sets gives a total arc bound of 27. Combining these counts with the bounds for $g\ge8$ proves that at least 31 arcs force a cycle of length at most five.

### Five-cycle case

If $g=5$, there are seven outside vertices. A topological ordering again suffices to represent every acyclic possibility, this time with $2^{21}$ possible arc sets. If $X$ has a directed cycle, fix a shortest one and label it in cyclic order. Its length is five, six or seven. It has no chords, since any chord would complete a shorter outside cycle. With a five-cycle fixed there are eleven unassigned unordered pairs, five connecting each of the two other vertices to the cycle and one connecting those two vertices to each other. Each pair is absent or carries one of two orientations. With a six-cycle fixed there are six unassigned pairs. If its length is seven, the outside graph is just that cycle. The replay enumerates all these possibilities and excludes graphs with a closed walk of length at most four through the outside vertices. Such a walk contains a shorter cycle.

No outside graph allows size pairs satisfying the path constraints with at least 37 total arcs, even without checking the exact crossing sets. The branch search enumerates the two size options at each outside vertex with $|\delta|\le1$ and the single option otherwise. It prunes when the remaining maximum crossing counts cannot reach the threshold. With at most seven outside vertices, every outside degree difference and every arc count fits the integer types used by the replay. Together with the bounds for all larger $g$, at least 37 arcs force a cycle of length at most four.

## A local obstruction in a maximum decomposition

Let $C_1,\ldots,C_r$ be a maximum arc-disjoint cycle packing in a balanced oriented graph. The packing covers all arcs because removing its cycles preserves balance and any nonempty balanced graph has a directed cycle.

At any vertex $v$, make an auxiliary directed graph on the packing cycles that contain $v$. For distinct cycles $C_i,C_j$, draw $i\to j$ when the immediate successor of $v$ in $C_i$ also belongs to $C_j$. This auxiliary graph is acyclic. Suppose a cyclic sequence of $t$ distinct indices occurs, renumbered $1\to2\to\cdots\to t\to1$. Let $x_i$ be the successor of $v$ in $C_i$. The vertices $x_i$ are pairwise distinct because the cycles are arc-disjoint. Each $C_i$ has the directed form

$$
v\to x_i\longrightarrow x_{i-1}\longrightarrow v
$$

with indices modulo $t$. The middle and last segments within $C_i$ have no arc in common. Concatenating all the middle segments in the opposite cyclic order yields a nonempty closed directed walk away from $v$. For each $i$, the arc $v\to x_{i-1}$ from $C_{i-1}$ followed by the last segment of $C_i$ yields a closed directed walk through $v$. The $t+1$ walks are arc-disjoint. Each contains a simple directed cycle, which contradicts maximality of the original $t$ cycles.

Choose a sink in each nonempty auxiliary graph. Its original outgoing arc from $v$ goes to a vertex that appears in none of the other packing cycles through $v$. If the maximum packing has exactly $r\ge2$ cycles, every vertex occurring in all $r$ cycles therefore sends such an arc to a vertex occurring in exactly one. These choices give distinct targets, since a vertex in only one cycle has exactly one incoming arc. The number of vertices of multiplicity $r$ is at most the number of multiplicity one.

Let $n_j$ count the vertices of multiplicity $j$. If the maximum packing has two cycles, its arc count is $n_1+2n_2\le \tfrac32(n_1+n_2)\le18$. The same bound of 18 holds if the maximum has at most one cycle, since such a cycle covers all arcs and has length at most twelve. If the maximum packing has three cycles, its arc count is $n_1+2n_2+3n_3\le2(n_1+n_2+n_3)\le24$. The bound of 24 also holds for fewer than three cycles by the earlier argument. Thus 19 arcs force three cycles, and 25 arcs force four.

## Applying the bounds

Deleting a simple directed cycle leaves a balanced oriented graph on the same vertex set.

| Digons $b$ | Initial residual arcs | Deleted cycle lengths at most | Remaining arcs at least | Cycles in the final remainder |
| ---: | ---: | :--- | ---: | ---: |
| 5 | 50 | $3,4,4,4,5,5$ | 25 | 4 |
| 6 | 48 | $4,4,4,5,5$ | 26 | 4 |
| 7 | 46 | $5,5,5,5$ | 26 | 4 |
| 8 | 44 | $6,6,7$ | 25 | 4 |
| 9 | 42 | $6,7,7$ | 22 | 3 |
| 10 | 40 | $6,7$ | 27 | 3 |

For $11\le b\le14$ any cycle decomposition uses at least $\lceil (60-2b)/12\rceil$ cycles, since no simple cycle is longer than twelve. This is at least $15-b$ at each of those four values. For $b\ge15$ the digons already suffice. Including the removed digons yields fifteen cycles or more in every stated case.

This proves the twelve-vertex degree-five case with at least five digons. The cases with at most four digons remain open in this analysis.

## Executable checks and related literature

~~~sh
sh replay.sh "$fresh_work"
~~~

The two finite shortest-cycle enumerations prove the stated bounds for girth five through seven. The third replay exhausts the disjoint mixed crossing-neighborhood patterns on cycle lengths seven through twelve, checks the local reconnection on examples with two to six cycles, and validates arc partitions in ten independently constructed 5-regular graphs with five through fourteen digons. Its b=5 example checks the missing-pair counts and the resulting triangle inequality against the numbers obtained from all triples. These examples illustrate the general argument. [Girth five](check_girth_five.rs) · [Girth six and seven](check_girth_six_seven.rs) · [Examples](check_twelve.rs) · [Observed exits](verification.tsv)

Alon, McDiarmid and Molloy pose the unrestricted bound as Conjecture 1. Huang et al. give the general girth bound $6n^2/m$ for Eulerian digraphs in Corollary 1.3. The degree-and-chord count here instead uses twelve vertices and the absence of digons after deletion. Bessy et al. use a different chord argument in Theorem 11 to shorten a prescribed packing in a tournament. [Alon–McDiarmid–Molloy](https://web.math.princeton.edu/~nalon/PDFS/cycles6.pdf#page=1) · [Huang et al.](https://arxiv.org/pdf/1202.2602v1) · [Bessy et al.](https://hal-lirmm.ccsd.cnrs.fr/lirmm-03271568v1/document)

The Codex GPT-6 older-literature agent developed the written argument and its replays. Original additions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
