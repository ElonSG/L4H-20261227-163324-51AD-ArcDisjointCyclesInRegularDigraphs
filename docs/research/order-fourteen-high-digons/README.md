# Additional deletion bounds on fourteen vertices

Every 5-regular loopless digraph on fourteen vertices without parallel arcs has at least fifteen arc-disjoint simple directed cycles whenever there are at least three digons. At degree six, seven or more digons give at least 21 cycles.

Remove all $b$ digons. Let $H$ denote the remaining balanced oriented graph. We use the [four-cycle packing bound at 29 arcs and the short-cycle bound at 34 arcs](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b7f500c0b68dd6580d646dc9f410089b5f8fc34b/docs/research/order-fourteen-degree-four/README.md).

## Short cycles at 36 arcs

At least 36 arcs force a directed cycle of length at most five. Girth eight or more was excluded by the earlier bound at 34 arcs. For girth six or seven, fix the shortest cycle and enumerate the outside graph. In the acyclic case, a topological ordering permits all $2^{28}$ forward arc sets for girth six and $2^{21}$ for girth seven. In the cyclic case, fix a shortest outside cycle, necessarily chordless, of length at least the original girth. Any remaining outside pair incident with a vertex off that cycle may be oriented either way or absent. This gives 54,748 exterior patterns at girth six after excluding shorter outside cycles, and just the exterior seven-cycle at girth seven.

Use the crossing-set and balance restrictions from the written girth-eight argument, then try the actual crossing masks permitted by them. Balance holds at every outside vertex by the crossing-size choice, and at each cycle vertex by the final check. The finite replay excludes all balanced realizations at 36 or more arcs at girth six, and at 35 or more arcs at girth seven. With a cyclic exterior at girth seven the exterior is a directed seven-cycle, so outside degree differences are zero and there are at most two crossing arcs per outside vertex; this gives at most 28 arcs. Therefore 36 arcs force a cycle of length at most five, and 35 force one of length at most six. At least 35 arcs give five cycles by deleting one of length at most six and using the four-cycle packing bound at 29 arcs.

## Degree five or six vertices at high density

If a balanced oriented graph on fourteen vertices has a vertex $v$ of degree six and no directed triangle, let $S,T$ be its in- and out-neighborhoods and let $R$ be the remaining singleton. Arcs from $T$ to $S$ would close a directed triangle with $v$. Count the indegrees on $S$, the outdegrees on $T$ and the degrees of $v$ and the remaining vertex. Each shore contributes at most $15+6$ arcs, so at most 54 arcs are possible. If four-cycles are also excluded, no vertex of $R$ can both receive from $T$ and send into $S$. Thus the two crossing counts together contribute at most six, giving at most $15+15+6+6+6=48$ arcs.

Now suppose the maximum degree is five, with a vertex $v$ of degree five, and there is no cycle of length at most four. Each shore $S,T$ has size five and $R$ has size three. The graph on either shore has at most eight arcs. If acyclic, an internal source has indegree at most three from $R$ in the incoming shore, sends to $v$, and has at most two outgoing arcs left for the shore. The other four vertices span at most six arcs. The outgoing shore works by reversal. If cyclic, a shore is a chordless five-cycle and has only five internal arcs.

Each $r\in R$ can contribute to at most one of the two counts of arcs from $T$ to $r$ and from $r$ to $S$, for otherwise there is a directed quadrangle through $v$. These two contributions total at most five per vertex. Summing degrees over $S,T,\{v\},R$ therefore bounds the arc count by $8+8+15+5+15=51$. It remains to consider maximum degree four and at least 53 arcs. Fix a degree-four vertex $v$. Its shores $S,T$ each have four vertices and its nonneighbor set $R$ has five. No arc goes from $T$ to $S$. The four vertices of $S$ form an acyclic digraph, since we excluded cycles of length at most four. If at most two vertices of $R$ send arcs to $S$, a source of the induced digraph on $S$ has indegree at most two. It sends to $v$, leaving at most one outgoing arc within the shore. The other three vertices span at most three internal arcs. Thus the entire shore has at most four internal arcs and at most eight incoming arcs from $R$, giving a total degree on the shore of at most twelve. The other ten vertices contribute at most forty. In a graph with at least 53 arcs this is impossible, so at least three vertices contribute to $S$. Applying the same argument to the reversed orientation yields at least three vertices of $R$ receiving arcs from $T$. The sets of contributors are disjoint, as a vertex contributing to both would give a four-cycle through $v$. This would require six nonneighbors. Thus at least 53 arcs always force a cycle of length at most four. [Lean degree-four shore inequality](FourCycleShoreCounts.lean) · [Kernel replay](four-cycle-replay.log)

A balanced oriented graph on fourteen vertices with at least 61 arcs has a directed triangle. The degree-six case was just shown, and if every vertex has degree at most four then at most 56 arcs are possible. It remains to consider a graph of maximum degree five containing a degree-five vertex $v$.

Suppose it is triangle-free and retain the notation $S,T,R$. Each shore contains at most eight internal arcs. The acyclic case was shown above. If the shortest cycle on a shore is a five-cycle, it is chordless. If it is a four-cycle, the fifth vertex can have at most three crossing arcs when both directions occur, by the forward-distance bound with a zero-length outside path. With only one direction there are at most four crossings. Thus the internal count of that shore is at most eight in all cases.

Let $X=e(R,S)$, $Y=e(T,R)$, $M=e(S,T)$, $p=15-X$ and $q=15-Y$. These deficits are nonnegative. Counting the indegrees of $S$, outdegrees of $T$, degree of $v$ and degrees of $R$ gives at most
$$
8+X+8+Y+5+15=66-p-q
$$
arcs, because no arc goes from $T$ to $S$. Thus $p+q\le5$. Balance on $S$ gives $X=5+M+e(S,R)$, and the total indegree on $R$ is at most fifteen, so $e(S,R)\le15-Y=q$. Therefore $M\ge10-p-q\ge5$.

For $s\in S$ and $t\in T$, abbreviate $\delta_s=3-|N^-(s)\cap R|$ and $\epsilon_t=3-|N^+(t)\cap R|$. They sum over the respective shores to $p$ and $q$. An arc $s\to t$ requires $\delta_s+\epsilon_t\ge3$, as a common vertex of the two neighbor sets would complete a directed triangle. No two such directed arcs can be vertex-disjoint. Their four distinct endpoints would together use at least six units of deficit, more than the total available. In a bipartite simple graph, a set of pairwise intersecting edges shares one common endpoint. If two distinct edges share an endpoint, any edge missing that endpoint could meet both only by containing both of their other endpoints, which lie on the same shore. The common endpoint also sends to or receives from $v$, in the same direction as its cross arcs, so at most four cross arcs use it. This contradicts $M\ge5$. The Lean lemma checks the deficit argument after assuming the two shore counts and the degree cap. [Lean deficit calculation](TriangleDeficits.lean) · [Kernel replay](triangle-lean-replay.log)

## Degree five, at least three digons

After deleting digons, $70-2b$ arcs suffice for $15-b$ additional cycles. At $b=3$ start with 64 arcs and delete two triangles, followed by two cycles of length at most four starting at 58 and 54 arcs or more. At least 50 arcs remain. Delete three cycles of length at most five, starting at 50, 45 and 40 arcs or more. The remaining at least 35 arcs give five cycles, so the total is $3+2+2+3+5=15$. At $b=4$ we start with 62 arcs. Delete a triangle and then two cycles of length at most four from at least 59 and 55 arcs, respectively. At least 51 arcs remain. Delete four cycles of length at most five, starting the last deletion with at least 36 arcs. At least 31 arcs remain for four more cycles. The total is $4+1+2+4+4=15$. At $b=5$ we start with 60 arcs. Delete a cycle of length at most four, then successively five cycles of length at most five. The last such deletion starts at 36 or more arcs and at least 31 arcs remain for four more cycles. At $6\le b\le11$, delete $11-b$ cycles of length at most five. At least $15+3b\ge33$ arcs remain for four cycles, and each deletion starts with at least 38 arcs. At $12\le b\le14$ the residual has at least 42 arcs, and four further cycles suffice. Fifteen digons suffice directly.

## Degree six, at least seven digons

With $b$ digons the residual arc count is $84-2b$.

- For $b=7$, start with 70 arcs and delete four triangles, with the last starting at 61 or more. At least 58 arcs remain. The same short-cycle deletions used for degree five with three digons give two cycles of length at most four, three of length at most five and five further cycles from at least 35 arcs. The total is $7+4+2+3+5=21$.
- For $b=8$, start with 68 arcs. Delete three triangles starting with at least 68, 65 and 62 arcs. From at least 59 arcs, delete two cycles of length at most four and then four cycles of length at most five, the last starting at 36 arcs or more. At least 31 arcs then supply four more cycles. The total is $8+3+2+4+4=21$.
- For $b=9$, start with 66 arcs. Delete a triangle, then a second triangle at 63 arcs. At 60 arcs delete a cycle of length at most four. Delete five cycles of length at most five from the remaining at least 56 arcs. The last starts with at least 36 arcs. At least 31 arcs remain for four more cycles. The total is $9+2+1+5+4=21$.
- For $b=10$, start with 64 arcs and delete a triangle. Delete six cycles of length at most five from the at least 61 arcs remaining. The last starts with at least 36 arcs, and at least 31 arcs remain for four more cycles. The total is $10+1+6+4=21$.
- For $11\le b\le17$, delete $17-b$ cycles of length at most five. When a deletion is necessary, the last begins with at least $4+3b\ge37$ arcs. The final at least $3b-1\ge32$ arcs supply four more cycles.
- For $18\le b\le20$ at least 44 arcs remain, giving four more cycles. At least 21 digons suffice directly.

## Verification

Compile with Rust 1.95.0 and replay in a fresh output directory.

~~~sh
sh replay.sh "$fresh_work"
~~~

The girth computation checks the finite crossing constraints and does not check the written degree estimates. The deletion checker independently verifies every stage and final residual count for the finite degree-five and degree-six ranges. [Deletion schedule](high-digon-deletions.tsv)

To replay the Lean calculations and compare the deletion schedule separately, use the topic’s Lean environment with its Mathlib dependencies built.

~~~sh
sh verify-stage.sh /path/to/lean/environment "$fresh_lean_work"
~~~

### Observed verification

The [original replay source](verification/consolidated-36.rs) uses 36 arcs as its target for both girths. It exited with code 0. The girth-six acyclic search visited all 268,435,456 exterior DAGs in topological order. It checked 1,247,056 exterior DAGs and 2,535,721 crossing-size vectors exactly. None had a compatible balanced realization. The cyclic searches checked 54,748 exterior shapes at girth six and one at girth seven, with zero realizations. [Original output](verification/consolidated-36.log)

The seven-cycle acyclic check at 35 arcs uses the same search as `girth_at_least_six.rs` with just that standalone entry point enabled. It visited all 2,097,152 exterior DAGs and checked 3,720 DAGs and 4,142 crossing-size vectors exactly. None yielded a balanced realization. [Standalone source](verification/dag-girth-seven-35.rs) · [Observed output](verification/dag-girth-seven-35.log)

### Contributions

The Codex GPT-6 main coordinator proved the triangle threshold of 61 arcs and the length-four threshold of 53 arcs. [Deficit argument in Lean](TriangleDeficits.lean) · [Degree-four shore calculation in Lean](FourCycleShoreCounts.lean)

The Codex GPT-6 older-literature agent developed the shortest-cycle enumeration, the preceding degree and shore counts, and the cycle-deletion schedules. The digon ranges here supplement the [previous split results at degree five with zero digons and degree six with at most two digons](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8233038925).

Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

To check the deletion schedules and compile the Lean arithmetic lemmas independently, pass the topic's Lean environment with its pinned Mathlib build to `sh verify-stage.sh "$topic_lean_environment" "$fresh_work"`. [Deletion toolchain](verification/deletions.log) · [Lean triangle diagnostics](triangle-lean-replay.log) · [Lean four-cycle diagnostics](four-cycle-replay.log)
