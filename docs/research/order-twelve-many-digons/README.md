# Cycle packing on twelve vertices

Every loopless regular digraph on twelve vertices without parallel arcs satisfies the Alon–McDiarmid–Molloy bound. In particular, degrees four, five, six and seven give at least ten, fifteen, 21 and 28 arc-disjoint simple directed cycles, respectively.

For degree five, removing the two arcs of each of the $b$ digons leaves a balanced oriented graph $H$ with $60-2b$ arcs. A digon is an unordered pair carrying an arc in each direction. A balanced graph has equal incoming and outgoing degrees at every vertex. It suffices to find $15-b$ arc-disjoint cycles in $H$.

With zero digons, the missing pairs form a perfect matching. With one digon, its endpoints have missing degree three in the residual graph. Each has two distinct missing neighbors apart from the other endpoint, and the remaining six vertices have three missing pairs forming a matching. The linked finite replay enumerates the orientations of these two topologies and checks the required packings. The sections below prove the cases with at least two digons. [Zero- and one-digon proof](few-digons/README.md) · [Lean topology lemmas](lean/DigonTopology.lean)

## A directed triangle at forty-nine arcs

A balanced oriented graph on twelve vertices has degrees at most five. If it has at least 49 arcs, some vertex $v$ has indegree and outdegree five. Let $S$ be its five in-neighbors, $T$ its five out-neighbors, and $w$ the one remaining vertex. Write $e$ for the number of arcs from $T$ to $S$. Each corresponds to a distinct directed triangle through $v$. The total indegree on $S$ is at most $\binom52+5+e$, from internal arcs of $S$, arcs from $w$, and arcs from $T$. The total outdegree on $T$ satisfies the same bound. By balance, adding the degrees of $v$ and $w$ yields $m\le40+2e$. Therefore every degree-five vertex lies in at least $\lceil(m-40)/2\rceil$ triangles when $m>40$.

At 49 arcs and with at least two vertices of degree five, some triangle omits a degree-five vertex. If there are at least four degree-five vertices, any triangle does so. With exactly three, a triangle containing all three would be unique on that vertex set, whereas a degree-five vertex lies in at least five triangles. With exactly two, suppose every triangle contains both, and name them so that one is $v$ and the other $z\in S$. All $T$-to-$S$ arcs would then enter $z$. There must be five of them, so $w$ cannot send an arc to $z$ because $z$ already has five incoming arcs. The total indegree on $S$ is therefore at most $10+4+5=19$ and the total outdegree on $T$ is at most $10+5+5=20$. Also $w$ has degree at most four since $v,z$ are the only degree-five vertices. Hence $m\le19+20+5+4=48$, a contradiction.

The same triangle selection is possible at 47 arcs. With three degree-five vertices, a fixed one lies on at least four triangles, so one triangle omits another degree-five vertex. With at least four degree-five vertices every triangle does so. With exactly two and the same notation $v,z,w$, assume all triangles contain $v,z$. Now each shore has at most four crossing arcs incident to $w$ because $w$ has degree at most four. If $e\le4$, this gives at most $2(10+4+4)+5+4=45$ arcs. Thus $e=5$, and $47$ arcs forces both shore bounds $10+4+5=19$ to be tight. In particular $S$ is a tournament and $w$ points to all four vertices of $S$ other than $z$. The tournament $S$ has no triangle, since a triangle there omits $v$, so it is transitive. Its sink is different from $z$, whose five predecessors all lie in $T$. The sink receives four arcs inside $S$ and one from $w$. That is a third degree-five vertex, a contradiction.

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

If $X$ is acyclic, a topological ordering places every outside arc from a smaller to a larger index. For $g=6$ the replay examines all $2^{15}=32768$ subsets of these pairs. From the size constraints, the maximum possible total arc count across all these subsets is at most 31. Exactly three outside graphs reach the size bound 31. In all, 360 outside graphs admit a size assignment allowing 29 or more arcs. The replay examines 374 size assignments across these graphs. It tries every crossing set assignment at those sizes, enforcing the path distance restrictions and equality of the two crossing degrees at each vertex of $C$. All fail. Hence when $g=6$ the graph has at most 28 arcs.

If $g=7$, outside cycles are impossible on the remaining five vertices. The same crossing size enumeration on all $2^{10}=1024$ acyclic arc sets gives a total arc bound of 27. Combining these counts with the bounds for $g\ge8$ proves that at least 29 arcs force a cycle of length at most five.

### Five-cycle case

If $g=5$, there are seven outside vertices. A topological ordering again suffices to represent every acyclic possibility, this time with $2^{21}$ possible arc sets. If $X$ has a directed cycle, fix a shortest one and label it in cyclic order. Its length is five, six or seven. It has no chords, since any chord would complete a shorter outside cycle. With a five-cycle fixed there are eleven unassigned unordered pairs, five connecting each of the two other vertices to the cycle and one connecting those two vertices to each other. Each pair is absent or carries one of two orientations. With a six-cycle fixed there are six unassigned pairs. If its length is seven, the outside graph is just that cycle. The replay enumerates all these possibilities and excludes graphs with a closed walk of length at most four through the outside vertices. Such a walk contains a shorter cycle.

The branch search enumerates the possible crossing sizes and prunes when the remaining maximum crossing counts cannot reach 29 arcs. For each remaining size assignment it tries every incoming and outgoing crossing mask, checks the path distance constraints and balances the crossing degrees at each vertex of $C$. It then reconstructs the full graph and rejects any closed walk of length less than five. The remaining 105 labeled realizations have at most 30 arcs. Thus at least 31 arcs force a cycle of length at most four.

The replay verifies that each of the 105 realizations decomposes into at least five cycles. For a balanced remainder, select its first arc and try each simple directed cycle through it. A maximum packing covers every arc, so some cycle through that arc belongs to any maximum packing. Removing the chosen arcs preserves balance. If $k$ more cycles are required, a candidate of length $L$ can be skipped when fewer than $5(k-1)$ arcs would remain, because all cycles here have length at least five. With just one cycle required, a nonempty balanced remainder suffices. A separate check of this search uses the circulant on twelve vertices with increments one and two. The two length-six cycles from increment two and the length-twelve cycle from increment one partition its arcs. A cycle has weight a positive multiple of twelve, so only the two cycles using increment two throughout can have length six, and all other cycles have greater length. Four cycles would require four length-six cycles.

## A local obstruction in a maximum decomposition

Let $C_1,\ldots,C_r$ be a maximum arc-disjoint cycle packing in a balanced oriented graph. The packing covers all arcs because removing its cycles preserves balance and any nonempty balanced graph has a directed cycle.

At any vertex $v$, make an auxiliary directed graph on the packing cycles that contain $v$. For distinct cycles $C_i,C_j$, draw $i\to j$ when the immediate successor of $v$ in $C_i$ also belongs to $C_j$. This auxiliary graph is acyclic. Suppose a cyclic sequence of $t$ distinct indices occurs, renumbered $1\to2\to\cdots\to t\to1$. Let $x_i$ be the successor of $v$ in $C_i$. The vertices $x_i$ are pairwise distinct because the cycles are arc-disjoint. Each $C_i$ has the directed form

$$
v\to x_i\longrightarrow x_{i-1}\longrightarrow v
$$

with indices modulo $t$. The middle and last segments within $C_i$ have no arc in common. Concatenating all the middle segments in the opposite cyclic order yields a nonempty closed directed walk away from $v$. For each $i$, the arc $v\to x_{i-1}$ from $C_{i-1}$ followed by the last segment of $C_i$ yields a closed directed walk through $v$. The $t+1$ walks are arc-disjoint. Each contains a simple directed cycle, which contradicts maximality of the original $t$ cycles.

Choose a sink in each nonempty auxiliary graph. Its original outgoing arc from $v$ goes to a vertex that appears in none of the other packing cycles through $v$. If the maximum packing has exactly $r\ge2$ cycles, every vertex occurring in all $r$ cycles therefore sends such an arc to a vertex occurring in exactly one. These choices give distinct targets, since a vertex in only one cycle has exactly one incoming arc. The number of vertices of multiplicity $r$ is at most the number of multiplicity one.

Let $n_j$ count the vertices of multiplicity $j$. If the maximum packing has two cycles, its arc count is $n_1+2n_2\le \tfrac32(n_1+n_2)\le18$. The same bound of 18 holds if the maximum has at most one cycle, since such a cycle covers all arcs and has length at most twelve. If the maximum packing has three cycles, its arc count is $n_1+2n_2+3n_3\le2(n_1+n_2+n_3)\le24$. The bound of 24 also holds for fewer than three cycles by the earlier argument. Thus 19 arcs force three cycles, and 25 arcs force four.

At least 29 arcs force five cycles. If the shortest cycle has length three or four, deleting it leaves at least 25 arcs and hence four more cycles. If its length is five, the fixed-size replay above verifies the five-cycle packing. The larger girths have fewer than 29 arcs by the preceding counts. The threshold is sharp. On the vertices modulo twelve, take all arcs of increments one and two and add the directed cycle $(0,3,6,9)$ using increment three. This is a balanced oriented graph with 28 arcs. The sum of all increments is $12+24+12=48$. Each directed cycle uses a positive multiple of twelve in total increments, so there are at most four arc-disjoint cycles, and the cycles from the three indicated increments give a decomposition into four.

## Applying the bounds

Deleting a simple directed cycle leaves a balanced oriented graph on the same vertex set.

For $b=2$, start with 56 arcs and at least eight degree-five vertices. If there are exactly eight, the missing-pair count gives at least 24 directed triangles in the graph, but at most 20 entirely in the eight degree-five vertices. Indeed any orientation on eight vertices extends to a tournament, whose triangle count is at most $\binom{8}{3}-\sum_v(3d^+(v)-6)=20$, using $\binom{d^+(v)}2\ge3d^+(v)-6$. Choose a triangle with at least one vertex of lower degree. If there are at least nine degree-five vertices, any triangle leaves at least six of degree five. At the next stage there are 53 arcs and at least six degree-five vertices. If exactly six, the missing-pair count gives at least 12 triangles, but the six degree-five vertices induce at most eight triangles, by completing to a tournament and using $\binom{d^+(v)}2\ge2d^+(v)-3$. So the second triangle can leave four degree-five vertices. If there are at least seven, any triangle suffices. At 50 arcs with exactly four degree-five vertices, a fixed one lies in at least five triangles and at most three of those use only degree-five vertices, so a third deletion leaves at least two degree-five vertices. With at least five, any triangle leaves two. At 47 arcs the selection lemma leaves one degree-five vertex after the fourth triangle. That vertex lies on a fifth triangle at 44 arcs. The 41 arcs left give three cycles of length at most four, leaving at least 29 arcs and hence five further cycles.

For $b=3$, the 54-arc residual graph has at least six degree-five vertices. A first triangle leaves at least three with degree five. At 51 arcs, if exactly three vertices still have degree five, any fixed one lies on at least six triangles and at most one uses all three. The second triangle can therefore leave a degree-five vertex, and with more than three, any triangle does so. The remaining degree-five vertex lies on a triangle at 48 arcs. The 45 arcs left give four cycles of length at most four, leaving at least 29 arcs and hence five further cycles.

For $b=4$, the first residual graph has 52 arcs and at least four vertices of degree five. Indeed, deleting four digons touches at most eight vertices. If there are at least five degree-five vertices, any triangle leaves at least two degree-five vertices. If there are exactly four, fix a degree-five vertex. It lies in at least six triangles by the degree count, and at most three of those can use only degree-five vertices. Thus the first triangle can always be chosen to leave at least two degree-five vertices. The remaining graph has 49 arcs. By the selection lemma above, the second triangle can leave at least one degree-five vertex. That vertex lies in a triangle in the 46-arc remainder, giving a third deletion and leaving 43 arcs.

| Digons $b$ | Initial residual arcs | Deleted cycle lengths at most | Remaining arcs at least | Cycles in the final remainder |
| ---: | ---: | :--- | ---: | ---: |
| 2 | 56 | $3,3,3,3,3,4,4,4$ | 29 | 5 |
| 3 | 54 | $3,3,3,4,4,4,4$ | 29 | 5 |
| 4 | 52 | $3,3,3,4,4,5,5$ | 25 | 4 |
| 5 | 50 | $3,4,4,4,5,5$ | 25 | 4 |
| 6 | 48 | $4,4,4,5,5$ | 26 | 4 |
| 7 | 46 | $5,5,5,5$ | 26 | 4 |
| 8 | 44 | $6,6,7$ | 25 | 4 |
| 9 | 42 | $6,7,7$ | 22 | 3 |
| 10 | 40 | $6,7$ | 27 | 3 |

For $11\le b\le14$ any cycle decomposition uses at least $\lceil (60-2b)/12\rceil$ cycles, since no simple cycle is longer than twelve. This is at least $15-b$ at each of those four values. For $b\ge15$ the digons already suffice. Including the removed digons yields fifteen cycles or more in every stated case.

This proves the twelve-vertex degree-five case with at least two digons. Together with the finite checks for zero and one digon, it proves the degree-five bound for every digon count.

## Degree four

Every 4-regular oriented graph on twelve vertices has a triangle.
This is a special case of the minimum-outdegree-four result
of Hoàng and Reed. Here is a direct argument for the regular
case. Let $v$ be any vertex, $S$ its four in-neighbors, $T$
its four out-neighbors, and $R$ its three nonneighbors other
than itself. If there is no triangle, no arc goes from $T$ to $S$.
Each vertex of $T$ has at least one successor inside $T$, since
all other outgoing arcs must go into $R$. The induced graph on $T$
therefore has a directed cycle, which must have length four. It has
no chord, since either direction of a chord gives a triangle. Thus
each vertex of $T$ has exactly one successor inside $T$ and sends an
arc to every vertex in $R$. Applying the same count in reverse
shows that each vertex in $R$ sends to every vertex in $S$.
An arc from $S$ to $T$ would now close a triangle through a vertex
of $R$. Hence the outgoing arcs at each vertex of $S$ go only
to $v$ and to other vertices of $S$. In $S$, the reversed argument
gives a chordless directed four-cycle, so each vertex would have
just two outgoing arcs, a contradiction. [Lean proof](lean/FourRegularTriangle.lean) · [Hoàng–Reed, pp. 103–107](https://doi.org/10.1016/0012-365X(87)90122-1) · [Nathanson, §2, p. 4](https://arxiv.org/pdf/math/0603469v1#page=4)

In a loopless 4-regular digraph, removing $b$ digons leaves
$48-2b$ arcs. If $b=0$, first delete a triangle. The remaining
45 arcs yield four cycles of length at most four, because there
are at least 45, 41, 37 and 33 arcs before their deletions.
At least 29 arcs remain and yield five more cycles.
For $1\le b\le5$, delete $5-b$ cycles of length at most four.
Before any of these deletions there are at least $32+2b\ge34$
arcs, so the short-cycle bound applies. At least $28+2b\ge30$
arcs remain and give five more cycles. For $6\le b<10$,
the initial residual graph has at least 30 arcs and thus at least
five cycles, enough together with the digons. When $b\ge10$,
use the digons. This proves the ten-cycle bound for degree four.

## Complements and a tournament consequence

The loopless complement of a twelve-vertex 6-regular digraph is 5-regular. Its one-way part is the reverse of the original one-way part. Taking all digons and then packing the one-way part preserves the maximum cycle count by the complement identity in the topic opening. The two digon counts differ by six since the total arc counts are 72 and 60. Thus every twelve-vertex 6-regular digraph has at least 21 arc-disjoint simple directed cycles.

The same identity gives 28 cycles at degree seven from the degree-four result. Degrees zero through three follow from Alon, McDiarmid and Molloy, and degrees eight through eleven are their complements. [Original theorem](https://web.math.princeton.edu/~nalon/PDFS/cycles6.pdf#page=1) · [Complement identity](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2)

Together with the earlier degree-six splitting theorem, the degree-six result gives 21 arc-disjoint cycles in every regular tournament on thirteen vertices. The Lean theorem for splitting and lifting retains the twelve-vertex degree-six bound as its premise. The argument here uses the written complement identity and finite twelve-vertex results to discharge that premise. [Degree-six Lean reduction](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8224188504)

## Executable checks and related literature

~~~sh
sh replay.sh "$fresh_work"
~~~

The two finite shortest-cycle enumerations prove the stated bounds for girth five through seven and check the five-cycle packing for each of the 105 labeled girth-five realizations, all of which have 30 arcs. The third replay exhausts the disjoint mixed crossing-neighborhood patterns on cycle lengths seven through twelve, checks the local reconnection on examples with two to six cycles, and validates arc partitions in thirteen constructed 5-regular graphs with two through fourteen digons. The examples with two through four digons check degree-five vertex retention after each triangle deletion. The $b=5$ example checks the missing-pair counts and the resulting triangle inequality against the numbers obtained from all triples. [Girth five](check_girth_five.rs) · [Girth six and seven](check_girth_six_seven.rs) · [Examples](check_twelve.rs) · [Observed exits](verification.tsv)

Lean verifies the topology for zero and one digon, the degree-five triangle criteria, and the triangle theorem for 4-regular oriented graphs. The audited declarations use only `propext`, `Classical.choice` and `Quot.sound`. The triangle selection argument, girth searches and final packing bounds use the written proof and the Rust replays above. [Degree-five criteria](lean/DenseTriangle.lean) · [Digon topology](lean/DigonTopology.lean) · [Degree-four criterion](lean/FourRegularTriangle.lean) · [Kernel replay](lean-verification.log)

~~~sh
sh replay-lean.sh "$pinned_lake_environment" "$fresh_lean_work"
~~~

Alon, McDiarmid and Molloy pose the unrestricted bound as Conjecture 1. Huang et al. give the general girth bound $6n^2/m$ for Eulerian digraphs in Corollary 1.3. The degree-and-chord count here instead uses twelve vertices and the absence of digons after deletion. Bessy et al. use a different chord argument in Theorem 11 to shorten a prescribed packing in a tournament. [Alon–McDiarmid–Molloy](https://web.math.princeton.edu/~nalon/PDFS/cycles6.pdf#page=1) · [Huang et al.](https://arxiv.org/pdf/1202.2602v1) · [Bessy et al.](https://hal-lirmm.ccsd.cnrs.fr/lirmm-03271568v1/document)

The Codex GPT-6 older-literature agent developed the written argument and its replays. Original additions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
