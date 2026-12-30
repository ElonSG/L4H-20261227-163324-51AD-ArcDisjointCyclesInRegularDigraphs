# Degree-five and degree-seven cycle packing on thirteen vertices

Every loopless 5-regular digraph on thirteen vertices without parallel arcs has at least fifteen arc-disjoint simple directed cycles. The loopless complement transfers the result to at least 28 cycles at degree seven. We use the [short-cycle thresholds and the six-cycle bound at 36 arcs](../order-thirteen-degree-four/README.md), and the [twelve-vertex degree-five bound](../order-twelve-many-digons/README.md).

A digon is a pair of opposite arcs. Removing all $b$ digons leaves a balanced oriented graph with $65-2b$ arcs and maximum degree at most five. It suffices to find $15-b$ further cycles. The [earlier deletion argument](../order-thirteen-degree-four/README.md#degree-five-with-at-least-four-digons) covers $b\ge4$.

## A triangle when there are fifty arcs and a degree-five vertex

Suppose a balanced oriented graph of maximum degree five has no triangle, and let $v$ be a degree-five vertex. Let $S$ and $T$ be its five in-neighbors and five out-neighbors, respectively. Let $R$ be the two nonneighbors. No arc goes from $T$ to $S$. We claim that the total indegree on $S$ is at most seventeen.

If $S$ is acyclic, take a source $s$ in $S$. Its incoming arcs are all from $R$, so balance and the arc $s\to v$ leave at most one outgoing arc within $S$. The four other vertices span at most six arcs. Thus there are at most seven arcs within $S$ and at most ten from $R$. If the shortest cycle in $S$ has length five, it spans $S$ and is chordless, so there are five internal arcs.

Otherwise a shortest cycle in $S$ is a chordless four-cycle. Write $x$ for the fifth vertex. If $x$ both receives and sends arcs across the cycle, it has at most three such arcs. Two incoming and two outgoing would require two different cycle vertices to have the same two allowed successors within forward distance two. Thus at most seven arcs lie within $S$ in this case. Three or fewer one-way arcs at $x$ give the same bound. If $x$ sends all four arcs, its five outgoing arcs including $x\to v$ exceed its at most two incoming arcs from $R$. If $x$ receives all four, it receives at most one additional arc from $R$ by the degree bound. There are then at most eight internal arcs and at most nine entering $S$ from $R$.

By reversal, the total outdegree on $T$ is also at most seventeen. Adding the degrees of $v$ and $R$ gives at most $17+17+5+10=49$ arcs. Hence at least fifty arcs with a degree-five vertex guarantee a directed triangle.

## Selecting a triangle at fifty-four arcs

A balanced oriented graph of maximum degree five with 54 arcs has at least two degree-five vertices, since thirteen vertices of degree at most four account for at most 52 arcs. There is a triangle by the preceding result. We show that one triangle omits a degree-five vertex. For at least four such vertices, every triangle omits one.

For exactly three, assume every triangle contains all three. Fix a degree-five vertex $v$ and its associated $S,T,R$. There is exactly one possible triangle on the three vertices, so exactly one arc goes from $T$ to $S$. The total indegree on $S$ and total outdegree on $T$ are each at most $10+8+1=19$, since $R$ has total degree at most eight. Adding all degrees gives at most $19+19+5+8=51$ arcs, a contradiction.

For exactly two, assume every triangle contains them both. Reversing the graph if necessary, write $v,z$ for these vertices with $z\in S$. Every other vertex has degree four because $54=2\cdot5+11\cdot4$. All $T$-to-$S$ arcs enter $z$. Each of the four vertices of $S\setminus\{z\}$ needs at least two incoming arcs within $S$, as it receives none from $T$ and at most two from $R$. The graph on $S$ cannot be acyclic, since the first of these vertices in a topological order could receive at most one arc. A shortest five-cycle would be chordless and supply only one internal incoming arc per vertex. A three-cycle in $S$ would omit $v$. Hence there is a chordless four-cycle in $S$.

If $z$ belongs to the four-cycle, the outside vertex of $S$ must send an arc to each of the three degree-four vertices on that cycle and receive at least two from the same four-cycle. An oriented graph cannot have five arcs between that vertex and four others. Thus $z$ lies outside the cycle and sends an arc to each of its vertices. Each cycle vertex still needs two more incoming arcs, both from $R$. The two vertices of $R$ have now used all their outgoing arcs. Since $z$ receives no arcs from $S$, $R$ or $v$, all five vertices of $T$ send an arc to $z$.

Each vertex of $T$ has at least one outgoing arc within $T$, since it sends none to $v$ or $S\setminus\{z\}$ and at most three to $z$ and $R$. Choose $t$ on a shortest cycle of $T$. This cycle is chordless with length at least four, so $t$ has at most two incoming and two outgoing arcs within $T$. To reach outdegree four it needs an arc to some $r\in R$. An incoming arc to $t$ from any $s\in S\setminus\{z\}$ would give the triangle $s\to t\to r\to s$, omitting $v$. It receives no arc from $z$ since $t\to z$, and none from $R$, whose outgoing arcs go to the four-cycle of $S$. Thus $t$ has at most three incoming arcs, including $v\to t$. This contradicts its degree four.

## One, two or three digons

For one digon, remove three triangles successively from the residual arc counts 63, 60 and 57. Each graph has a degree-five vertex since it has more than 52 arcs. At 54 arcs, use the selection result to remove a fourth triangle and preserve a degree-five vertex. A fifth triangle exists at 51 arcs. This leaves 48 arcs. Delete three cycles of length at most four and use the six-cycle bound on the remaining at least 36 arcs. Including the digon, the total is at least fifteen.

For two digons, remove three triangles successively at 61, 58 and 55 arcs. This leaves 52 arcs. Delete four cycles of length at most four and use the six-cycle bound at 36 arcs.

For three digons, the 59-arc residual has a degree-five vertex and hence a triangle. Deleting that triangle and five cycles of length at most four leaves at least 36 arcs, giving six more cycles.

In each case, before the last deletion of a cycle of length at most four there are at least 40 arcs.

## No digons

The undirected graph of missing pairs has degree two at every vertex, because each vertex of the oriented graph has five incoming and five outgoing arcs. Its components are undirected cycles of length at least three. The ten partitions of thirteen into such lengths give all possible missing pair graphs up to relabeling.

At a vertex $v$, match the five in-neighbors to the five out-neighbors, allowing a pair $(s,t)$ exactly when $s\to t$ is absent. If no perfect matching exists, Hall's theorem gives a set $S$ of in-neighbors whose allowed neighbors number at most $|S|-1$. At least $6-|S|$ out-neighbors are forbidden for every member of $S$, and we can choose that many of them as $T$. Thus $|S|+|T|=6$ and every arc from $S$ to $T$ is present. [Lean Hall lemma](../regular-tournament-eleven-split/lean/HallWitness.lean)

For each partition, the CNF asks for an orientation of every nonmissing pair with exactly five outgoing arcs at each vertex and a Hall obstruction at each vertex. One Boolean variable per nonmissing unordered pair sets its two opposite orientation literals. For each center, two selected subsets range over its ten adjacent vertices. Membership forces the required incoming or outgoing arc, exactly six vertices are selected across the two subsets, and each selected cross pair forces the corresponding arc. Count constraints use the Boolean recurrence for “at least $k$ after the next input”: the previous count is at least $k$, or the input is true and the previous count is at least $k-1$. Each auxiliary literal is equivalent to that recurrence. This construction permits every Hall obstruction supplied by the preceding argument.

All ten formulas are unsatisfiable. CaDiCaL generated an LRAT certificate for each formula, and the executable [Lean Std sound checker](https://github.com/leanprover/lean4/blob/v4.35.0/src/Std/Tactic/BVDecide/LRAT/Checker.lean) accepted all ten. The certificates check unsatisfiability of the generated CNFs. The connection between the CNF variables and the digraph, and the argument with digons, are supplied above.

Thus some $v$ admits a matching. Delete $v$ and replace each path $s\to v\to t$ by its matched missing arc $s\to t$. The degree stays five at every remaining vertex. All replacements are distinct and no replacement is a loop, since an oriented graph has disjoint in- and out-neighborhoods. The twelve-vertex bound gives fifteen cycles. Expanding the replacements yields arc-disjoint closed walks in the original graph. The original arcs used by distinct replacements are disjoint, and each closed walk contains a simple directed cycle. [Lean lifting lemma](../regular-tournament-eleven-split/lean/SplitLiftsPacking.lean)

## Replay

Run the script with Rust 1.95.0 and Lean 4.35.0, using its bundled CaDiCaL 2.1.2.

~~~sh
sh replay.sh /path/to/cadical /path/to/lean "$fresh_work"
~~~

See the [original checker outputs](verification.tsv). The script regenerates the certificates to keep the source bundle small. The Codex GPT-6 older-literature agent developed the deletion and SAT arguments and checked the certificates. Original additions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

## Degree six with six to eight digons

Every balanced oriented graph on thirteen vertices has maximum degree six. If it has a degree-six vertex $v$ and no triangle, there is no arc from the six out-neighbors of $v$ to its six in-neighbors. There are no other vertices. The total indegree on the in-neighbors and total outdegree on the out-neighbors are each at most fifteen, the maximum number of arcs within a shore. The whole graph then has at most $6+15+15=36$ arcs. Thus a degree-six vertex gives a triangle whenever there are more than 36 arcs.

Together with the degree-five triangle lemma above, this shows that every balanced oriented graph on thirteen vertices with at least 53 arcs has a triangle. At 54 arcs, one can delete a triangle and retain a vertex of degree at least five. If there is a degree-six vertex, deleting any triangle leaves that vertex with degree at least five. Otherwise the selection argument above applies. At 51 arcs and with a vertex of degree at least five, there is another triangle.

For $b=6$, removing all digons leaves 66 arcs. Successively delete triangles at 66, 63, 60 and 57 arcs. Choose the triangle at 54 arcs to retain a vertex of degree at least five, and delete a sixth triangle at 51 arcs. From the 48 arcs remaining, delete three cycles of length at most four and apply the six-cycle bound at 36 arcs. The total is at least $6+6+3+6=21$.

For $b=7$, delete four triangles at 64, 61, 58 and 55 arcs. From the remaining 52 arcs, delete four cycles of length at most four and use the six-cycle bound. The total is at least $7+4+4+6=21$.

For $b=8$, delete two triangles at 62 and 59 arcs. From the remaining 56 arcs, delete five cycles of length at most four and use the six-cycle bound. The total is at least $8+2+5+6=21$.
