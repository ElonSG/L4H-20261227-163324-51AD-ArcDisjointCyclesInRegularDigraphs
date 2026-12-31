# Six-regular cycle packing on eighteen vertices with at least five digons

Every loopless six-regular digraph without parallel arcs on eighteen vertices with at least five digons has twenty-one pairwise arc-disjoint simple directed cycles.

## Four short-cycle thresholds

In a balanced orientation on eighteen vertices with common degree at most six, these arc thresholds guarantee a shortest cycle of at most the indicated length.

| Arcs at least | Length at most | Maximum degrees checked |
| ---: | ---: | --- |
| 73 | 4 | 5, 6 |
| 64 | 5 | 4, 5, 6 |
| 54 | 6 | 3, 4, 5, 6 |
| 48 | 7 | 3, 4, 5, 6 |

Smaller maximum degrees give fewer arcs than the respective threshold. For the unrestricted checks, the [order-seventeen encoding](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/fa2fbbf63ee1b91b2902798298afba48766d8b5a/docs/research/six-regular-order-seventeen/README.md#short-cycle-checks) labels a maximum-degree vertex 0 and uses lexicographic minimization in its incoming, outgoing and remaining neighbor blocks. The formula enforces the degree cap, balance and the arc threshold. It propagates directed paths and forbids pairwise opposition when the lengths sum to at most the cutoff. The auxiliary variables can be filled using the existence of directed walks in any graph without such a short directed cycle.

At maximum degree five and the 73-arc threshold, let $I,O$ be the incoming and outgoing shores of vertex 0 and let $Z$ be the seven other vertices. Call $P$ the vertices of $Z$ receiving an arc from $O$, and $Q$ the vertices of $Z$ sending an arc to $I$. If a vertex belongs to both sets, it gives a quadrangle through vertex 0. Thus these sets are disjoint in a proposed counterexample. Reversal exchanges $P,Q$, so assume $|P|\le|Q|$, and consequently $|P|\le3$. By moving $P$ to the first positions of $Z$, the formula may set all arcs from $O$ to $Z\setminus P$ and from $P$ to $I$ to false. The new lexicographic comparisons stay inside $I,O,P,Z\setminus P$ and preserve the normalization.

If $P$ is empty, each member of $O$ can send arcs only inside $O$. Indeed, an arc to $I$ would close a triangle with vertex 0, and an arc to 0 would be a digon. Therefore, summing over $O$, all internal arcs cancel and no arc leaves the set. There are already five incoming arcs from 0, which contradicts balance. Therefore $1\le|P|\le3$. Also the number of arcs from $I$ to $O$ is at most $5|P|-5$: the incoming cut of $O$ includes the five arcs from 0 and all arcs from $I$, while its outgoing cut goes only to $P$. This proves the counting constraint used in the three partitioned formulas.

CaDiCaL returned UNSAT on all fifteen formulas and Lean 4.35.0 Std's executable LRAT checker verified each certificate against its exact DIMACS input. [Root cases](root-cases.tsv) · [Partition cases](partition-cases.tsv) · [Generators](ShortCycles.rs) and [partition generator](PartitionQuad.rs) · [DIMACS digests](sha256.txt) · [Certificate records](verification.tsv)

## Cycle packing

With $5\le b\le17$ digons, remove all of them to obtain a balanced orientation with $108-2b$ arcs and maximum degree at most six. Then delete $17-b$ shortest cycles. The [Lean replay](EighteenSixDigons.lean) checks that the lower bound on arcs at each step is at least 48 and the final lower bound is at least 37. For example, with five digons start at 98 arcs and the twelve length bounds are $4,4,4,4,4,4,4,5,5,6,6,7$. They leave at least 41 arcs. At $18\le b\le20$ there are at least 68 arcs after removing the digons and no more deletions are needed. At least twenty-one digons supply a packing directly. In the other cases the [reconnection lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b17935b1286b59f13bebdfaf8e8bec51ccadc157/docs/research/order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition) supplies four residual cycles. This makes at least twenty-one.

At most two digons give the required packing by the earlier split theorems and the [full order-seventeen result](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8241706070). For degree six at order eighteen the remaining cases have exactly three or four digons. The loopless complement gives corresponding results at degree eleven.

The Codex GPT-6 older-literature agent developed the normalization by the two sets of exterior vertices, the deletion schedules and the finite checks. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

~~~sh
sh replay-cnf.sh "$cadical" "$lean" "$fresh_cnf_output"
sh replay-lean.sh "$topic_git_checkout" "$topic_mathlib_environment" "$fresh_lean_output"
~~~
