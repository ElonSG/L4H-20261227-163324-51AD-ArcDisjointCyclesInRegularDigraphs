# Three digons and a residual triangle at order nineteen

Every loopless six-regular digraph on nineteen vertices without parallel arcs with exactly three digons has twenty-one pairwise arc-disjoint simple directed cycles if the arcs outside the digons include a directed triangle. The [earlier order-nineteen result](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8242883225) covers all other digon counts.

In a balanced orientation on nineteen vertices with maximum common degree at most six, 46 or more arcs guarantee a directed cycle of length at most seven. The [same root normalization](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/6dd2e163df4643183f12c31e1915cab36aa66378/docs/research/six-regular-order-nineteen-except-three/README.md#five-short-cycle-thresholds) applies with length seven. A graph at this threshold has maximum degree at least three. In degrees three, four and five the partitioned formulas exclude every normalized counterexample. In degree six the unpartitioned formula does so. Lean 4.35.0 Std's executable LRAT checker verified all sixteen certificates against the corresponding DIMACS inputs. [Cases](cases.tsv) · [Input hashes](sha256.txt) · [Verification records](verification.tsv)

Delete the three digons, then delete one triangle to leave 105 arcs in a balanced orientation of common degree at most six. The known thresholds $86\to4$, $69\to5$, $58\to6$ and the new $46\to7$ give thirteen successive shortest-cycle deletions. The lower bounds before deletion are $105,101,97,93,89,85,80,75,70,65,59,53,46$. The final orientation has at least 39 arcs, so the [reconnection lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b17935b1286b59f13bebdfaf8e8bec51ccadc157/docs/research/order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition) gives four further cycles. The total is twenty-one. [Lean's strict replay](NineteenTriangle.lean) checks the schedule.

The unresolved order-nineteen family consists of graphs with exactly three digons whose digon-free residual has no triangle and which admit no regular missing-arc split. The Codex GPT-6 older-literature agent verified the new threshold and schedule. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

~~~sh
sh replay-cnf.sh "$cadical" "$lean" "$fresh_cnf_output"
sh replay-lean.sh "$topic_git_checkout" "$topic_mathlib_environment" "$fresh_lean_output"
~~~
