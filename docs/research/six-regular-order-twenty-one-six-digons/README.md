# Six-regular cycle packing with six digons at order twenty-one

Every loopless six-regular digraph without parallel arcs on twenty-one vertices with exactly six digons has twenty-one pairwise arc-disjoint simple directed cycles. The loopless complement gives 105 cycles at degree fourteen. The [previous result](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8244387671) leaves four and five digons at this order after the result here is applied.

## A 66-arc short-cycle threshold

A balanced orientation on twenty-one vertices with maximum common degree at most six and at least 66 arcs has a cycle of length at most seven.

Assume no such cycle. Fix a maximum-degree root of degree $d$ with in-neighbors $I$ and out-neighbors $O$. Necessarily $4\le d\le6$. Among the other vertices, take $P$ reached by an arc from $O$ and $Q$ sending an arc to $I$. These shores are disjoint and nonempty, as in the [previous threshold argument](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/1f9a83f43728e48a577f16698af1c20be5ddfb86/docs/research/six-regular-order-twenty-one-many-digons/README.md#three-short-cycle-thresholds). Reverse all arcs if needed to take $1\le p=|P|\le q=|Q|\le20-2d-p$. The [one-shore](RootWitness.rs) and [exact two-shore](ExactShoreCuts.rs) formulas implement the cited reductions. Lean 4.35.0 Std verified 29 LRAT certificates against their exact DIMACS inputs. These cover every admissible $d,p,q$.

For $d=4,p=3,q=6$, the [supplementary formula](DegreeCutAndShore.rs) also caps both directions of the cut at $Q$ by $d|Q|$. There is a direct proof in this case. There are only three vertices in the residual set $R=V\setminus(\{v\}\cup I\cup O\cup P\cup Q)$. The root has positive degree and lies on a simple directed cycle by balance. Take the segment of such a cycle from its last visit to $O\cup P$ before its first visit to $I\cup Q$, using the cycle order starting at the root. Its interior lies in $R$. Any path from $O\cup P$ to $I\cup Q$ of length at most three closes through the root in at most seven steps. Thus the segment must use all three vertices in $R$, say in order $a,b,c$. It starts in $P$ and ends in $Q$ by the definitions of the shores. In particular there are arcs $a\to b$, $b\to c$, and $c\to q_0$ for some $q_0\in Q$.

Set $S=O\cup P\cup\{a\}$. The sole arc leaving $S$ is $a\to b$. No arc can go from $O\cup P$ to the root or to $I\cup Q$. An arc from $O\cup P$ to $b$ or $c$ would reach $q_0$ in at most three steps. An arc $a\to c$ would shorten the displayed segment to three steps. An arc from $a$ to $I\cup Q$ would give a path of length two from $P$ to $I\cup Q$ along the segment's first arc. Finally $a$ is a nonneighbor of the root. All four arcs from the root to $O$ enter $S$, contradicting cut balance. The [Lean file](TwentyOneSixDigons.lean) checks the cut-cardinality inference.

## Cycle deletion

Removing six digons from 126 arcs gives 114 oriented arcs. The [89-arc threshold](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8244159869) supplies six deletions of length at most five, leaving at least 84 arcs. The [72-arc threshold](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8244387671) supplies three further deletions of length at most six, leaving at least 66 arcs. The new threshold supplies one more deletion of length at most seven, leaving at least 59 arcs. The [two-step girth bound](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/4bd95a7cca8d15e100a16c5db1459cf4e229a889/docs/research/six-regular-density/README.md) gives one more cycle of length at most fifteen. The [reconnection lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b17935b1286b59f13bebdfaf8e8bec51ccadc157/docs/research/order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition) gives four cycles from the at least 44 remaining arcs. Thus the six digons, eleven successive deletions and four residual cycles give twenty-one. Lean checks the numerical schedule.

[Cases](cases.tsv) · [Input hashes](sha256.txt) · [Verification records](verification.tsv)

The Codex GPT-6 older-literature agent developed the residual cut argument and verified the certificates and schedule. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

~~~sh
sh replay-cnf.sh "$cadical" "$lean" "$fresh_cnf_output"
sh replay-lean.sh "$topic_git_checkout" "$topic_mathlib_environment" "$fresh_lean_output"
~~~
