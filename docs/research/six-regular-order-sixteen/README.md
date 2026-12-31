# Six-regular cycle packing on sixteen vertices

Every loopless six-regular digraph without parallel arcs on sixteen vertices has twenty-one pairwise arc-disjoint simple directed cycles.

## Verified length thresholds

In a balanced orientation on sixteen vertices with maximum common degree at most six, the thresholds below give upper bounds on the shortest cycle length. For each threshold the finite formulas exclude the absence of cycles up to the indicated length, using the highest common degrees listed. Any smaller degree gives fewer arcs than the threshold.

| Arcs at least | Shortest length at most | Maximum degrees checked |
| ---: | ---: | --- |
| 81 | 3 | 6 |
| 58 | 4 | 4, 5, 6 |
| 51 | 5 | 4, 5, 6 |
| 46 | 6 | 3, 4, 5, 6 |
| 40 | 7 | 3, 4, 5, 6 |

Label a maximum-degree vertex 0, its incoming neighbors first and its outgoing neighbors next. Within these two blocks and the remaining vertices choose a lexicographically least orientation. The symmetry comparisons against adjacent transpositions in each block hold at this choice. The CNF uses the two cumulative degree counts at each vertex to enforce balance and the maximum degree. The sum of the outgoing count bits counts the arcs. To exclude a short simple cycle, the formula forbids opposing short paths whose lengths sum to at most the specified cutoff. Any such cycle would give the two opposing paths. A graph without such a cycle extends to a satisfying assignment by setting each auxiliary path bit according to the existence of directed walks of the corresponding length. Any two opposing walks would produce a closed walk containing a simple cycle of no greater length.

CaDiCaL returned UNSAT on all fifteen formulas in the table. Lean 4.35.0 Std's executable LRAT checker verified each certificate against its DIMACS input. [Case list](root-cases.tsv) · [Generator](GenerateShortCycleCompact.rs) · [DIMACS digests](root-sha256.txt) · [Verified certificates](root-verification.tsv)

## Applying the thresholds

Removing $b$ digons leaves a balanced orientation with $96-2b$ arcs and maximum common degree at most six. For $5\le b\le17$, delete $17-b$ shortest cycles using the table. The arc-count update is monotone because a larger arc count can only improve the length bound. The [Lean replay](SixteenSixDigons.lean) checks that each deletion starts at the required threshold and at least 33 arcs remain at the end. At the lowest digon count, five, start with 86 arcs. The twelve length bounds are $3,3,4,4,4,4,4,4,5,5,6,7$. They leave exactly 33 arcs in the lower-bound calculation.

With $18\le b\le20$ the balanced orientation already has at least 56 arcs, and with $b\ge21$ the digons suffice. In the cases requiring 33 residual arcs, the [reconnection lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b17935b1286b59f13bebdfaf8e8bec51ccadc157/docs/research/order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition) supplies four further cycles. Counting the digons and the deleted cycles gives at least twenty-one.

### Four and three digons

At four digons, the 88-arc orientation loses three triangles at the 81-arc threshold and has exactly 79 arcs. Its maximum degree is at least five. When that degree is six, the supplemental 78-arc threshold forces a triangle. At maximum degree five the exact 79-arc certificate gives the same conclusion. Delete this fourth triangle. The table then permits nine further deletions from 76 arcs, leaving at least 33.

At three digons the 90-arc orientation loses four triangles at the 81-arc threshold and has exactly 78 arcs. Now use either the degree-six 78-arc threshold or the exact 78-arc degree-five certificate. After the fifth triangle, five deletions of length at most four take the arc count from 75 to at least 55. If the maximum degree at that point is five or six, the supplemental 55-arc threshold permits one more deletion of length at most four. The main table then supplies three further deletions starting from at least 51 arcs and leaving at least 33 arcs.

If the maximum degree after those first five length-four deletions is at most four, four more length bounds are $5,5,6,6$. Their starting counts are at least 55,50,45,39, respectively. The first uses the 51-arc threshold. The second and third only need new checks for maximum degree four, since a smaller degree cannot give 50 or 45 arcs. The final check uses maximum degree three or four. These deletions also leave at least 33 arcs. In either branch the three digons, fourteen deletions and four residual cycles give twenty-one.

Each supplemental threshold has a Lean-checked LRAT certificate. The two exact-count cases use the same representation and add the upper bound so the count equals 78 or 79. [Threshold cases](root-cases.tsv) · [Exact-count cases](exact-cases.tsv) · [Exact-count generator](ExactShortCycles.rs) · [Verification](root-verification.tsv)

### At most two digons

The [earlier split results](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8241099003) and the full order-fifteen result give the packing. These cases, together with the schedules above, cover all degree-six digraphs on sixteen vertices. The loopless complement transfers the result to degree nine.

The Codex GPT-6 older-literature agent developed the order-sixteen schedules and verified the short-cycle thresholds. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

~~~sh
sh replay-cnf.sh "$cadical" "$lean" "$fresh_cnf_output"
sh replay-lean.sh "$topic_git_checkout" "$topic_mathlib_environment" "$fresh_lean_output"
~~~
