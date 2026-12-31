# Six-regular cycle packing on nineteen vertices except exactly three digons

Every loopless six-regular digraph without parallel arcs on nineteen vertices with at most two or at least four digons has twenty-one arc-disjoint simple directed cycles. The same conclusion for exactly three digons remains open in this note. In the cases proved here, the loopless complement gives seventy-eight cycles at degree twelve.

## Five short-cycle thresholds

Let $G$ be a balanced orientation on nineteen vertices with maximum common degree at most six. The indicated arc thresholds ensure a directed cycle no longer than the stated length.

| Arcs at least | Length at most |
| ---: | ---: |
| 86 | 4 |
| 69 | 5 |
| 58 | 6 |
| 51 | 7 |
| 46 | 8 |

Normalize a vertex of maximum degree $d$ and number it first. Its incoming and outgoing shores $I,O$ each have size $d$, and $Z$ consists of the remaining $18-2d$ vertices. In a counterexample to any threshold the graph has neither a triangle nor a quadrangle. No arc goes from $O$ to $I$, and the set $P$ of vertices of $Z$ that receive an arc from $O$ is disjoint from the set $Q$ of vertices of $Z$ that send an arc to $I$. Reversal exchanges the sets, so assume $|P|\le |Q|$. Also $P$ is nonempty, since all outgoing cut arcs from $O$ go to $P$, while there are $d>0$ incoming arcs from the root. Thus $1\le |P|\le9-d$.

Place $P$ first among the vertices of $Z$. Choose an arc from $O$ into $P$ and label its endpoints first in their respective blocks. Every vertex of $P$ receives an arc from $O$ by definition. The incoming cut of $O$ contains at least the root's $d$ arcs and all arcs from $I$ into $O$. The outgoing cut contains at most $d|P|$ arcs. Thus the number of arcs from $I$ into $O$ is at most $d(|P|-1)$. The [partitioned formula](RootWitness.rs) uses the resulting zero entries, the chosen arc, and this crossing inequality. It uses lexicographic minimization within each label block while fixing the distinguished positions. A counterexample has a representation satisfying these constraints.

The [unpartitioned formula](ShortCycles.rs) is used in a few degree-six cases. It labels the root and its in-neighbors, out-neighbors and nonneighbors, then uses the same lexicographic minimization in the three blocks. Both formulas represent an orientation by its arc variables. Each degree counter records whether a prefix has at least a given number of chosen arcs. Equality of final incoming and outgoing counters enforces balance. The total arc count is the sum of the outgoing counters for each degree level.

To enforce absence of cycles of length at most the indicated bound, the formulas use layers for directed walks, propagating a previous layer and one more arc. Opposite walks whose lengths sum to any length from three to the bound are forbidden. In a counterexample no such closed walk exists because a closed directed walk contains a simple directed cycle of no greater length. Thus taking the true reachability values satisfies the auxiliary clauses. The normalized counterexample would satisfy the formula. Lean 4.35.0 Std's executable LRAT checker verified all 59 unsatisfiability certificates against the corresponding DIMACS inputs. [Cases](cases.tsv) · [Input hashes](sha256.txt) · [Verification records](verification.tsv)

## Cycle deletion

If there are no digons, the [oriented split lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b4fec9090043480e930af03c440f118f2da7df8f/docs/research/six-regular-oriented-split/README.md) gives a split. If there is one digon, the [split bound](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8240657244) applies since nineteen exceeds five times the number of digon endpoints. If there are two digons, the [two-digon split theorem](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8241099003) applies. In all three cases the [eighteen-vertex packing theorem](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8242155791) gives the result after lifting the cycles through the split.

For $4\le b\le17$ digons, remove all of them to obtain a balanced orientation with $114-2b$ arcs. Delete $17-b$ shortest cycles. The [Lean replay](NineteenExceptThree.lean) checks that each threshold applies at the corresponding lower bound and that at least 39 arcs remain. With four digons the successive lower bounds before the deletions are $106,102,98,94,90,86,82,77,72,67,61,55,48$, leaving at least 40 arcs. At every step an actual count at least as large still satisfies the threshold used at that step. For $18\le b\le20$, the orientation already has at least 39 arcs, and if $b\ge21$ use the digons alone. In all cases that retain a remainder the [reconnection lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b17935b1286b59f13bebdfaf8e8bec51ccadc157/docs/research/order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition) gives at least four further cycles. The digons and deletions therefore yield the claimed packing.

The Codex GPT-6 older-literature agent established the short-cycle thresholds and verified the deletion schedules. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

~~~sh
sh replay-cnf.sh "$cadical" "$lean" "$fresh_cnf_output"
sh replay-lean.sh "$topic_git_checkout" "$topic_mathlib_environment" "$fresh_lean_output"
~~~
