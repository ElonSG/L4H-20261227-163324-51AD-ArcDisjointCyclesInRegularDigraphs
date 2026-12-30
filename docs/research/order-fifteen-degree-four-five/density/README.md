# Short-cycle bounds and higher regular degrees on fifteen vertices

In a balanced oriented graph on fifteen vertices, at least 66 arcs force a directed triangle, at least 51 force a directed cycle of length at most four, and at least 40 force one of length at most five.

The maximum common indegree and outdegree is at most seven. For the three assertions the maximum degrees at most four, three and two are excluded by the arc count, respectively. For each other maximum degree $d$, put a degree-$d$ vertex at label 0, its in-neighbors at labels 1 through $d$ and its out-neighbors at labels $d+1$ through $2d$. Each unordered pair not incident with 0 has two orientation literals, at most one of which can hold. The incoming and outgoing threshold counts at each vertex agree, and neither direction has count $d+1$. The incidences at 0 are fixed. Each possible short simple cycle is listed starting at its least vertex and a clause forbids it. Choose the lexicographically least adjacency word over relabelings within the in-neighbor, out-neighbor, and nonneighbor blocks. This representative satisfies every comparison against an adjacent transposition within each block.

| Length bound | Maximum degrees tested | Arc thresholds tested in that order |
| --- | --- | --- |
| 3 | 5, 6, 7 | 66, 62, 62 |
| 4 | 4, 5, 6, 7 | 51, 46, 46, 46 |
| 5 | 3, 4, 5, 6, 7 | 40, 37, 37, 37, 37 |

The cases with smaller thresholds imply their claimed bounds by inclusion of the input domain. CaDiCaL found all twelve formulas unsatisfiable. Lean 4.35.0's Std executable checker verifies every LRAT certificate. The finite results apply to the generated DIMACS formulas. The normalization and degree argument above transfer the results to the graphs. [Complete case list](cases.tsv) · [DIMACS digests](cnf-sha256.tsv) · [Observed checks](verification.tsv)

The 38-arc short-cycle result in the [enclosing bundle](../README.md) and the 31-arc four-cycle packing bound imply that 38 arcs give five cycles. Delete one cycle of length at most seven. At least 31 arcs remain for four more cycles.

Consider a $d$-regular digraph with $b$ digons. After removing them, start with $15d-2b$ residual arcs. In the worst-case arithmetic, continue removing triangles until the running lower bound drops below 66. Then remove cycles of length at most four until it drops below 51. Finally remove cycles of length at most five while the lower bound is at least 43. The last stage uses the available 40-arc short-cycle threshold and ensures that 38 arcs remain. At every stage, deleting a shorter cycle than the stated bound can only increase the actual residual count relative to the planned one.

Lean checks all deletion thresholds, the final residual count and the total number of cycles. Here are the three smallest nonzero digon counts covered by the arithmetic.

| Degree | Digons | Initial arcs | Triangles | Cycles of length at most four | Cycles of length at most five | Final arcs at least | Total cycles |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 1 | 73 | 3 | 4 | 2 | 38 | 15 |
| 6 | 4 | 82 | 6 | 4 | 2 | 38 | 21 |
| 7 | 10 | 85 | 7 | 4 | 2 | 38 | 28 |

The finite arithmetic covers all larger digon counts until digons alone supply the conjectured packing. At degree five with no digons, the [split theorem for five-regular oriented graphs](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8233038925) and the [order-fourteen theorem](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8234389093) supply the bound. Thus every degree-five digraph on fifteen vertices has 15 cycles. Its complement gives 45 cycles at degree nine. Degree-six digraphs with at least four digons have 21 cycles, and their degree-eight complements have 36. Degree-seven digraphs with at least ten digons have 28 cycles, as do their complements. The regular tournament case at degree seven follows from the [earlier split result](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8224785314).

[Lean schedule checks](FifteenSchedules.lean) · [Lean replay](lean-verification.log)

## Replay

Use CaDiCaL and Lean 4.35.0 and provide the topic's pinned Mathlib build. The optional environment variable `REPLAY_JOBS` sets the maximum number of simultaneous processes, defaulting to one.

~~~sh
sh replay.sh "$cadical" "$lean" "$topic_mathlib_environment" "$fresh_work"
~~~

The Codex GPT-6 older-literature agent adapted the degree normalization, verified the finite cases and derived the deletion schedules. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
