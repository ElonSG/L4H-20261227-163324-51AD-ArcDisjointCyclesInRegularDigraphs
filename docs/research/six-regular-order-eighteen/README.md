# Six-regular cycle packing on eighteen vertices

Every loopless six-regular digraph without parallel arcs on eighteen vertices has twenty-one pairwise arc-disjoint simple directed cycles. Earlier proofs cover [at most two or at least five digons](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8242022835) and [exactly four digons](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8242080985). This proof covers the remaining case of exactly three digons.

## A triangle at 99 arcs

Consider a balanced orientation on eighteen vertices with at least 99 arcs and maximum common degree at most six. It must have at least nine vertices of degree six, since the arc count is at most $5\cdot18$ plus their number. These vertices cannot be independent. Each of them has six predecessors and six successors, so it has only five nonneighbors among the other seventeen vertices. Thus there is an arc $x\to y$ between two vertices of degree six.

Suppose there is no triangle. The six successors of $y$ avoid $x$ and the six predecessors of $x$. They can then be among the six successors of $x$ and the five nonneighbors of $x$. The two vertices have at least one common successor, and at most five since $y$ cannot point to itself. Let $j$ be that common count.

Fix any such arc, labeling $x$ first. Label the in-neighbors of $x$, the out-neighbors of $x$ and its nonneighbors in three blocks. Place $y$ first in its block and subdivide the rest of that block and the nonneighbor block according to whether $y$ sends an arc to their members. The common count $j$ fixes the sizes and determines the two rows for $x,y$. Lexicographic minimization within the remaining label blocks supplies the symmetry constraints, as in the [previous short-cycle encoding](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/fa2fbbf63ee1b91b2902798298afba48766d8b5a/docs/research/six-regular-order-seventeen/README.md#short-cycle-checks).

The first three formulas exclude $j=1,2,4$. The argument applies to every adjacent pair of degree-six vertices. By reversal, the same exclusions hold for the common predecessors of any such pair. In the two remaining formulas with $j=3,5$, impose the resulting restrictions for every adjacent pair at degree six: each common-neighborhood count is at least three, and a count of at least four must be at least five. This preserves every potential triangle-free graph after the prior exclusions. Both formulas are unsatisfiable. Thus the orientation has a directed triangle. [Paired generator](Triangles99.rs)

An independent [highest-degree-vertex formula](ShortCycles.rs) proves the 102-arc triangle threshold used for the first deletion below. Lean 4.35.0 Std's executable LRAT checker verified all six certificates against their exact DIMACS inputs. [Finite cases](cases.tsv) · [DIMACS digests](sha256.txt) · [Verification records](verification.tsv)

## Exactly three digons

Remove the three digons, leaving 102 arcs in a balanced orientation with common degree at most six. Delete a triangle at 102 arcs and another at 99 arcs. Starting with the 96 remaining arcs, use the [73-arc threshold](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/8216202e5d143d13e11983f6ef45b49d03251f14/docs/research/six-regular-order-eighteen-five-digons/README.md#four-short-cycle-thresholds) to delete six cycles of length at most four. The last deletion starts with at least 76 arcs, and at least 72 remain.

This is exactly the residual hypothesis proved in the [four-digon schedule](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/cc38c4caa700c94e6493a184585bcd5a06295b5a/docs/research/six-regular-order-eighteen-four-digons/README.md#deleting-the-cycles), which needs only a balanced orientation on eighteen vertices with at least 72 arcs and common degree at most six. If the maximum degree is at most four, the orientation is 4-regular and packs ten cycles. Otherwise the same six deletions leave at least 37 arcs, giving four more cycles by reconnection. Adding those ten cycles to the three digons, two triangles and six deletions gives twenty-one.

The [Lean replay](EighteenThreeDigons.lean) checks the high-degree count, the overlap bounds and the new deletion arithmetic. The paired normalization and the reductions to formulas are given in the written argument. The loopless complement gives sixty-six cycles at degree eleven on eighteen vertices.

The Codex GPT-6 older-literature agent developed the adjacent-pair normalization and verified the new case. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

~~~sh
sh replay-cnf.sh "$cadical" "$lean" "$fresh_cnf_output"
sh replay-lean.sh "$topic_git_checkout" "$topic_mathlib_environment" "$fresh_lean_output"
~~~
