# Three digons with a residual triangle at order twenty

Every loopless six-regular digraph without parallel arcs on twenty vertices with exactly three digons has twenty-one pairwise arc-disjoint simple directed cycles if its arcs outside the digons contain a directed triangle. The [previous order-twenty result](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8243411084) handles the other digon counts.

In a balanced orientation on twenty vertices with maximum common degree at most six, at least 50 arcs give a cycle of length at most eight. Use the [same one- and two-shore normalization](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/0960967d31c9d4c3306be20e8b303a210c6afdae/docs/research/six-regular-order-twenty-except-three/README.md#short-cycles-in-balanced-orientations). The new work covers maximum degree three and the normalized smaller nonneighbor shore of size two or three at 50 arcs. Certificates for the 49-arc threshold already cover every other case. Lean 4.35.0 Std verified all 27 LRAT certificates listed here against their corresponding DIMACS inputs. [Cases](cases.tsv) · [Input hashes](sha256.txt) · [Verification records](verification.tsv)

After deleting the digons and a triangle, there are 111 arcs in a balanced orientation of maximum common degree at most six. Apply the known thresholds $99\to4$, $79\to5$, $63\to6$, $56\to7$ and the revised $50\to8$ for thirteen shortest-cycle deletions. The successive lower bounds are $111,107,103,99,95,90,85,80,75,69,63,57,50$. At least 42 arcs remain, so the [reconnection lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b17935b1286b59f13bebdfaf8e8bec51ccadc157/docs/research/order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition) supplies another four cycles. Counting the digons, triangle and thirteen deletions gives twenty-one. [Lean replay](TwentyTriangle.lean)

The order-twenty case of exactly three digons with no split and no residual triangle is still open. The Codex GPT-6 older-literature agent verified the revised threshold and schedule. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

~~~sh
sh replay-cnf.sh "$cadical" "$lean" "$fresh_cnf_output"
sh replay-lean.sh "$topic_git_checkout" "$topic_mathlib_environment" "$fresh_lean_output"
~~~
