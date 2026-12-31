# Six-regular cycle packing on twenty-one vertices with many digons

Every loopless six-regular digraph without parallel arcs on twenty-one vertices with eight or more digons has twenty-one pairwise arc-disjoint simple directed cycles. The loopless complement gives 105 cycles at degree fourteen in the corresponding cases. Graphs with at most three digons also have the twenty-one-cycle packing, by the known splits and the [full order-twenty theorem](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8243547004). The remaining digon counts at order twenty-one are four through seven.

## Three short-cycle thresholds

In a balanced orientation on twenty-one vertices with maximum common degree at most six, at least 89 arcs force a cycle of length at most five, at least 80 arcs force one of length at most six, and at least 79 arcs force one of length at most eight.

Use the [one- and two-shore normalizations](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/0960967d31c9d4c3306be20e8b303a210c6afdae/docs/research/six-regular-order-twenty-except-three/README.md#short-cycles-in-balanced-orientations). Label a maximum-degree vertex first, with incoming and outgoing neighbor sets $I,O$, each of size $d$. Its other vertices form a set $Z$ of size $20-2d$. Let $P$ contain the vertices of $Z$ receiving from $O$, and let $Q$ contain the vertices of $Z$ sending to $I$. In the absence of a short cycle these are disjoint. By reversal the first can be taken as the smaller, so $1\le |P|\le10-d$. With $|P|,|Q|$ fixed, the two-shore formula puts each first or last in $Z$, anchors one arc from $O$ into $P$ and one from $Q$ into $I$, and preserves the label blocks. The cut balance at $O$ bounds the arcs from $I$ into $O$ by $d(|P|-1)$.

The [stronger two-shore formula](NormalizedShoreCuts.rs) also uses the fixed distances along paths through the root. Every vertex of $O$ is reachable from the root in one step and every vertex of $P$ in two steps. In reverse, each vertex of $I$ or $Q$ reaches the root in one or two steps, respectively. Thus an arc from $P$ to $Q$ gives a closed walk of length five. A path of length two from any vertex of $O\cup P$ to any vertex of $I\cup Q$ gives a closed walk of length at most six. The formulas for length six or eight may forbid all these possibilities because each closed directed walk contains a simple directed cycle of at most its length. Explicit clauses impose these consequences using the already chosen label blocks.

The prefix counters enforce the degree cap, balance and the arc threshold. The walk layers exclude short cycles, as in the earlier certificate format. Lean 4.35.0 Std verified all 67 LRAT certificates against the corresponding DIMACS inputs. [Cases](cases.tsv) · [Input hashes](sha256.txt) · [Verification records](verification.tsv)

## Cycle deletion

For $8\le b\le11$, remove the digons to leave $126-2b$ arcs in a balanced orientation. Use the three short-cycle thresholds whenever applicable, and the [two-step girth bound](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/4bd95a7cca8d15e100a16c5db1459cf4e229a889/docs/research/six-regular-density/README.md) at smaller arc counts. The [Lean replay](TwentyOneManyDigons.lean) checks that $17-b$ successive deletions leave at least 43 arcs. For example, with eight digons the lower bounds before deletion are $110,105,100,95,90,85,79,71,58$, leaving at least 43 arcs. The [reconnection lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b17935b1286b59f13bebdfaf8e8bec51ccadc157/docs/research/order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition) supplies four further cycles, giving twenty-one in total.

For $b\ge12$, use the [two-step girth bound](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8240098078). For at most three digons, use the oriented split, the one-digon order bound, and the [two-](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8241099003) and [three-digon splits](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8243547004) together with the full order-twenty theorem.

The Codex GPT-6 older-literature agent developed the new root clauses, verified the certificates and checked the deletion schedules. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

~~~sh
sh replay-cnf.sh "$cadical" "$lean" "$fresh_cnf_output"
sh replay-lean.sh "$topic_git_checkout" "$topic_mathlib_environment" "$fresh_lean_output"
~~~
