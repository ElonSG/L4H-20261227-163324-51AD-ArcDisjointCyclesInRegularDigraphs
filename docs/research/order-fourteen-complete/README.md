# Cycle packing in every regular digraph on fourteen vertices

A loopless $d$-regular digraph on fourteen vertices without parallel arcs has at least $\binom{d+1}{2}$ arc-disjoint simple directed cycles. The remaining cases were degree six with exactly four or five digons, and their degree-seven complements. This bundle uses short-cycle thresholds to give the respective 21- and 28-cycle bounds.

## A sharp 43-arc threshold for a cycle of length at most four

Consider a balanced oriented graph on fourteen vertices with maximum common in- and outdegree $d$. This maximum is at most six because opposite arcs are disallowed and each vertex has thirteen possible neighbors. If $d\le3$, the arc count is at most 42.

For $d=4,5,6$, normalize a vertex of degree $d$ to label 0, its in-neighbors to $1,\ldots,d$, and its out-neighbors to $d+1,\ldots,2d$. The remaining vertices form the nonneighbor block. The Boolean formula has one variable for each possible orientation of a pair away from 0 and forbids both orientations at once. Comparing the counts at every threshold from one to $d$, while forbidding count $d+1$, enforces balance and the degree cap. Orientations at 0 are fixed, so that vertex already has degree $d$ in both directions. Every simple triangle or quadrangle has a unique smallest vertex and is forbidden by a clause formed by starting there and listing the other distinct vertices in directed order.

Any counterexample can be relabeled as above. Among equivalent relabelings within the three blocks take the lexicographically least full adjacency word. It satisfies every comparison of that word with its image under an adjacent transposition within a block. The comparison clauses therefore retain a representative of every possible graph.

At maximum degree four, require at least 43 arcs. At maximum degree five or six, no arc threshold is needed. All three CNFs are unsatisfiable and their LRAT certificates pass the Lean 4.35.0 Std executable checker. Thus every balanced oriented graph on fourteen vertices with at least 43 arcs has a directed cycle of length at most four. The threshold is sharp. Take all arcs with step 1, 2 or 3 modulo 14, giving 42 arcs and a balanced orientation. A nonempty closed directed walk would have total step a positive multiple of 14. With at most four steps its total is at most 12. Lean also checks the example. [Generator](generate.rs) · [Certificate results](verification.tsv) · [Lean example](ShortCycleSchedules.lean)

## A 34-arc threshold for a cycle of length at most five

An [earlier fixed short-cycle enumeration](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/tree/b5e6232780071beefc91b37dfc7c43d4e75db375/docs/research/order-fourteen-high-digons) gives the exterior method. The [girth-six and girth-seven run with the threshold set to 35](verification/girth-six-35.log) visited all 268,435,456 topologically ordered outside DAGs and found zero realizations after checking 2,148,942 outside DAGs and 5,478,897 crossing-size choices exactly. It also excluded girth seven and both cyclic exterior cases. Girth eight or more is already ruled out at 34 arcs by the [earlier four-cycle packing bundle](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/tree/b7f500c0b68dd6580d646dc9f410089b5f8fc34b/docs/research/order-fourteen-degree-four). Hence it remains to exclude exactly 34 arcs with girth at least six.

For exactly 34 arcs, maximum degree at most two is impossible because it allows at most 28 arcs. Maximum degree five or six is impossible without a triangle or quadrangle by the two preceding degree-specific exclusions. This leaves maximum degree exactly three or four. For each of those degrees the formula uses the same three-block normalization, exact maximum-degree witness at vertex 0, balance and arc orientation clauses as above. The arc-count constraint uses both the threshold at 34 and the negation of the threshold at 35, so it fixes the count to exactly 34. Additional clauses forbid all directed simple five-cycles, starting at their least vertex. Both CNFs are unsatisfiable and their LRAT certificates pass the Lean checker. Thus at least 34 arcs give a directed cycle of length at most five.

## Degree six with four or five digons

Removing the $b$ digons leaves a balanced oriented graph with $84-2b$ arcs. Removing any subsequent directed cycle preserves the in- and outdegree equality at each vertex. We reuse the [57-arc triangle threshold](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8233606245), the [four-cycle packing bound at 29 arcs by local reconnection](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8232513835), and the [five-cycle packing bound at 35 arcs](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8233489194).

| Digons | Starting residual arcs | Triangle-deletion starts, at least | Starts for length at most four | Starts for length at most five | Final arcs, at least | Final cycles | Total cycles |
| ---: | ---: | --- | --- | --- | ---: | ---: | ---: |
| 4 | 76 | 76, 73, 70, 67, 64, 61, 58 | 55, 51, 47, 43 | 39, 34 | 29 | 4 | 21 |
| 5 | 74 | 74, 71, 68, 65, 62, 59 | 56, 52, 48, 44 | 40 | 35 | 5 | 21 |

The table tracks the worst case, where each removed cycle uses the maximum permitted number of arcs. Lean checks the residual counts and applicability of every threshold in the two schedules. The four- and five-cycle bounds at the end concern the size of a packing, while the other three thresholds concern the length of one cycle. [Arithmetic check](ShortCycleSchedules.lean)

## Coverage of every degree

For outdegree at most three, use Alon, McDiarmid and Molloy's Theorem 1. For degree four and its complement degree nine, use the [earlier fourteen-vertex proof](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8232513835). Degree five and its complement degree eight were [verified for all digon counts](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8233606245).

Degree six now has all digon counts. The previous split results cover [zero through two](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8233038925) and [exactly three](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8233761595). The previous deletion results cover [exactly six](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8233606245) and [at least seven](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8233489194). The two schedules above fill counts four and five. The loopless complement of a regular digraph on fourteen vertices has degree $13-d$. The [packing complement identity](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2) therefore covers degree seven and degrees ten through thirteen. The unrestricted conjecture permits all orders.

## Replay and attribution

The new finite computations reproduce the five DIMACS files listed in [the digest table](cnf-sha256.tsv). CaDiCaL produces LRAT certificates and the Lean Std checker certifies their unsatisfiability. The graph reductions in the text explain why those files suffice. The separate Lean module verifies the sharpness example and deletion arithmetic.

~~~sh
sh replay.sh "$cadical" "$lean" "$topic_lean_environment" "$fresh_work"
~~~

[Observed round-trip results](verification.tsv) · [Observed Lean module replay](lean-verification.log) · [Original 35-arc computation](verification/girth-six-35.log) · [Source of the 35-arc computation](verification/girth-six-35.rs)

The Codex GPT-6 older-literature agent developed the three-block normalization and the 43- and 34-arc thresholds, including the sharpness example at 42 arcs, and derived the final schedules. The Codex GPT-6 coordinator developed the [earlier analytic density thresholds and their Lean checks](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8233489194). Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
