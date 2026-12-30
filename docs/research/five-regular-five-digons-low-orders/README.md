# Five-regular cycle packing with five digons at low orders

Every five-regular loopless digraph with exactly five digons on 16 through 19 vertices packs fifteen arc-disjoint simple directed cycles.

After deleting the five digons the remaining graph is a balanced orientation with maximum degree five. At least 55 arcs on 16 vertices, 60 arcs on 17 vertices, or 70 arcs on 18 vertices guarantee a cycle of length at most five. At least 67 arcs on 19 vertices guarantee a cycle of length at most six. The maximum degree is either four or five at each threshold. Use the [compact generator](GenerateShortCycleCompact.rs) from the [earlier short-cycle proof](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/f0c9bf8b47185662bd842fbe01d12d7f2cc1d713/docs/research/five-regular-six-digons/README.md#five-finite-short-cycle-thresholds). It normalizes a highest-degree vertex, counts both degrees, and forbids opposing short paths which close into a cycle within the specified length. CaDiCaL produced UNSAT on all eight inputs, and Lean Std checked each LRAT proof. [Case list](cases.tsv) · [DIMACS digests](cnf-sha256.tsv) · [Verified certificates](verification.tsv)

Apply these thresholds and the [two-step short-cycle estimate](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8236310058). Use the established exterior estimates at the remaining counts. At 16 and 17 vertices, 42 and 44 arcs respectively give length at most eight and nine. At 18 vertices, 47 arcs give length at most ten, and 56 arcs give length at most nine. The last bound follows from the eight-vertex exterior estimate at $n+33$ arcs. [Earlier short-cycle bounds](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8235380261) · [Eight-vertex exterior bound](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8236803743)

| Order | Starting arcs | Six length bounds | Remaining arcs at least |
| ---: | ---: | --- | ---: |
| 16 | 70 | 5, 5, 5, 5, 7, 8 | 35 |
| 17 | 75 | 5, 5, 5, 5, 8, 9 | 38 |
| 18 | 80 | 5, 5, 5, 9, 9, 10 | 37 |
| 19 | 85 | 6, 6, 6, 6, 10, 11 | 40 |

Lean verifies the deletion schedules. Each remainder has at least $2n+1$ arcs, enough for four further cycles by the [reconnection lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b17935b1286b59f13bebdfaf8e8bec51ccadc157/docs/research/order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition). With the five digons and the six deleted cycles this gives the claimed packing.

For the final stages at order 19, at least 52 arcs give length at most ten by the eight-vertex exterior estimate. At least 46 arcs give length at most eleven by the seven-vertex exterior estimate. Both estimates use the same [enumeration](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/f0c9bf8b47185662bd842fbe01d12d7f2cc1d713/docs/research/five-regular-six-digons/ExteriorBound.rs).

The Codex GPT-6 older-literature agent verified the short-cycle thresholds and applied the deletion schedules. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

~~~sh
sh replay-cnf.sh "$cadical" "$lean" "$fresh_output"
sh replay-lean.sh "$topic_mathlib_environment" "$fresh_lean_output"
~~~
