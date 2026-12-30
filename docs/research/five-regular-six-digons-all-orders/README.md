# Five-regular cycle packing with six digons at every order

Every loopless five-regular digraph with at least six digons has fifteen arc-disjoint simple directed cycles. The only orders with six digons omitted by the earlier results were twenty-one and twenty-two. [Previous finite ranges](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8236803743) · [Seven or more digons](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8236170056)

## Nine vertices outside a shortest cycle

In a balanced oriented graph of maximum degree at most five, fix a shortest cycle of length at least twelve. If the cycle has nine exterior vertices, they induce an acyclic graph. The sum of the exterior's internal arcs and its crossing arcs with the cycle is at most 46. The [replay](ExteriorNine.rs) checks this using the same [crossing conditions](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/f0c9bf8b47185662bd842fbe01d12d7f2cc1d713/docs/research/five-regular-six-digons/README.md#a-short-cycle-when-the-exterior-has-at-most-eight-vertices) as the earlier eight-vertex enumeration.

Normalize the exterior vertices in a topological order for which the sequence of predecessor masks is lexicographically least. At index $v$, for each possible incoming mask, let $i$ be one more than its greatest predecessor, or zero if it has none. The mask at $v$ is at least every earlier mask at an index in `[i, v)`. If it were smaller than one of them, move vertex $v$ immediately before that index. All its predecessors still precede it, and all its successors were later than its original position. The order stays topological. The moved vertex's mask is preserved, while the unchanged prefix is followed by a smaller mask, contradicting the choice of order.

The recursion enumerates all sequences satisfying this necessary condition and the degree cap. It rejects a sequence before testing paths only if the upper bound given by all possible mixed crossings is too small. On the remaining sequences, it calculates all shortest exterior path lengths and checks the resulting crossing-size inequalities for all subsets of possible mixed vertices. Eight disjoint partitions of the recursion at depth six checked 4,378,437,524 exterior orders after the degree and lexicographic filters. Of these, 2,085,488,491 reached the path check. Four admit the required size conditions for a value of 46, and none for a larger value. These are bounds based on necessary size conditions. [Partition 0](0.log) · [Partition 1](1.log) · [Partition 2](2.log) · [Partition 3](3.log) · [Partition 4](4.log) · [Partition 5](5.log) · [Partition 6](6.log) · [Partition 7](7.log) · [Replay script](replay.sh)

For a graph of order 21 or 22, it follows that $n+38$ arcs give a cycle of length at most $n-10$. Otherwise the exterior has at most nine vertices and the new bound or the earlier bounds for fewer exterior vertices give at most $n+37$ arcs. The earlier bounds also give length at most $n-9$ at $n+33$ arcs, and length at most $n-8$ at $n+27$ arcs.

## The equalities at order twenty-one

At order 21 with at least 76 arcs, the [two-step shortest-cycle estimate](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8236310058) gives length at most eleven. If the length is eleven, the exterior has ten vertices, and the count $c$ of crossings in each direction is at most fifteen. Its internal arc count $h$ satisfies $h+c\le50$, so the total is at most $11+50+15=76$. Equality forces every exterior vertex to have directed degree five in the whole graph.

The exterior is acyclic. Choose the second vertex $u$ and the second-to-last vertex $v$ in a topological order. At most one exterior arc enters $u$, so at least four arcs enter it from the shortest cycle. It cannot send any arc to the cycle because a vertex with crossings in both directions has at most three crossings. Therefore it has five exterior successors. Reversing this argument gives at least four arcs from $v$ to the shortest cycle and five exterior predecessors of $v$. There is no path of length one or two from $u$ to $v$, since it would require the sum of these crossing counts to be at most four or five respectively. Hence the five successors of $u$ and the five predecessors of $v$ are disjoint, and exclude $u,v$. Ten distinct vertices cannot lie in the remaining eight. Thus whenever at least 76 arcs remain at order 21, a cycle of length at most ten exists. [Lean equality and counting lemmas](SixDigonsFinal.lean)

## Completing the deletions

Remove the six digons. At order 21, five successive shortest cycles have lengths at most 8, 9, 10, 11 and 12. The respective residual counts begin at 93, 85, 76, 66 and 55 and end at 43 or more. At order 22, five deletions have lengths at most 8, 9, 11, 12 and 13. The counts begin at 98, 90, 81, 70 and 58 and end at 45 or more. In both cases the final count is at least $2n+1$, giving four additional cycles by the [local reconnection lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b17935b1286b59f13bebdfaf8e8bec51ccadc157/docs/research/order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition). Lean verifies the schedules and the two equality-counting steps.

The Codex GPT-6 older-literature agent developed the exterior normalization, the equality case and the final degree-five six-digon cases. Original additions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

## Independent finite checks for both orders

The same packing results follow without the nine-vertex exterior enumeration, using two direct CNF exclusions. Fix a shortest cycle at the initial labels, with all its arcs and no chords. Orient or omit each remaining pair, and impose balance, the degree cap, and the given arc threshold. The crossing words of the exterior vertices can be sorted lexicographically by relabeling them. For each path length up to half the prohibited cycle length rounded up, the clauses propagate the existence of directed paths. In particular, a shorter simple cycle would produce two opposite paths whose lengths sum to its length, violating a clause. Conversely, for a graph of the required girth, setting these auxiliary bits to the existence of walks of the specified lengths satisfies all clauses. [Generator](FixedCycle.rs) · [Inputs](cnf-cases.tsv) · [Digests](cnf-sha256.tsv) · [Verification](cnf-verification.tsv)

At order 21 with at least 93 arcs, the two-step bound gives girth at most eight. For girth eight, the exterior has thirteen vertices, so the crossing count in each direction is at most twenty. Then $m\le8+65+20=93$, forcing exterior degree five. The first formula uses this equality and excludes girth eight. This gives the five lengths 7, 9, 10, 12, 12 by the two-step bound and the earlier eight-vertex exterior bound, leaving at least 43 arcs.

At order 22 with at least 57 arcs, the eight-vertex exterior bound gives girth at most thirteen. The second formula rules out girth thirteen under the same degree cap, giving length at most twelve. The deletions can then use lengths 8, 9, 11, 12 and 12, leaving at least 46 arcs. These two formulas are UNSAT with Lean Std LRAT checks.

~~~sh
sh replay-cnf.sh "$cadical" "$lean" "$fresh_output"
REPLAY_JOBS=4 sh replay.sh "$topic_mathlib_environment" "$fresh_replay"
~~~
