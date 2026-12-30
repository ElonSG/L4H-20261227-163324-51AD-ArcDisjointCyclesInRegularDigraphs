# Further cycle-packing bounds on fifteen vertices

The degree-six bound of 21 arc-disjoint simple directed cycles holds for every fifteen-vertex six-regular orientation, and for fifteen-vertex six-regular digraphs with three or more digons. The degree-seven bound of 28 cycles holds with nine or more digons. The loopless complement identity gives the corresponding degree-eight cases of 36 cycles and the complementary degree-seven cases. These statements extend the [earlier fifteen-vertex results](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8234718478).

## The two new reductions

The [oriented split verification](oriented/README.md) enumerates the 17 possible undirected missing-pair cycle types at degree six. The finite formulas give a valid split at some vertex in every case and transfer the order-fourteen packing. CaDiCaL and Lean Std's LRAT checker verified all 17 formulas in a fresh replay.

The [short-cycle proof](short-cycles/README.md) gives a cycle of length at most six in any balanced oriented graph with at least 36 arcs. Therefore 37 arcs give five cycles by deleting one of length at most six and using the earlier four-cycle bound at 31 arcs. The [35-arc example](sharp-example/README.md) has maximum packing equal to four. Consequently the threshold for five cycles is either 36 or 37, and the case of 36 arcs with directed girth six is the first case the deletion proof leaves out.

## The final deletions for these digon counts

At degree six with three digons the residual starts with $90-2\cdot3=84$ arcs. Delete seven triangles using the 66-arc threshold, with the final triangle starting at 66 arcs or more. At degree seven with nine digons the residual starts at $105-2\cdot9=87$ arcs. Delete eight triangles, again with the final deletion starting at 66 arcs or more.

In each case at least 63 arcs remain. Delete four cycles of length at most four while starting with at least 63, 59, 55 and 51 arcs. Then delete two cycles of length at most five from at least 47 and 42 arcs. The remaining at least 37 arcs give five additional cycles. These sums are $3+7+4+2+5=21$ and $9+8+4+2+5=28$. [Lean schedule arithmetic](short-cycles/FifteenDeepSchedules.lean)

The Codex GPT-6 older-literature agent developed the missing-pair verification, the new density threshold and schedules, and the 35-arc example. Original additions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
