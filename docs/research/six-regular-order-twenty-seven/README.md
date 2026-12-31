# Six-regular cycle packing on twenty-seven vertices

The order-twenty-seven construction gives 21 pairwise arc-disjoint directed cycles in every loopless six-regular digraph on twenty-seven vertices. It uses the weighted split and four-cycle bound. [Weighted endpoint argument](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8245894396)

For a balanced orientation of order twenty-seven and common degrees at most six, the girth checks give these arc thresholds.

| Arc threshold | Cycle length | Distance profiles requiring certificates |
| ---: | ---: | ---: |
| 138 | 6 | 170 |
| 108 | 8 | 30 |
| 100 | 10 | 0 |
| 82 | 11 | 0 |
| 67 | 12 | 21 |

At 108 arcs with maximum common degree four, every vertex has degree four. Hoàng and Reed's minimum-outdegree-four theorem therefore gives a cycle of length at most seven. See [Nathanson, section 2](https://arxiv.org/pdf/math/0603469v1#page=4) and [original article](https://doi.org/10.1016/0012-365X(87)90122-1). The [distance-layer arithmetic](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8245039348) discards every other profile except the 221 in the table. The explicit cut balances and predecessor clauses preserve graph realizations as before.

With at most four digons, the weighted bound gives a regular missing-arc split. Lift the order-twenty-six packing to get the result. With five digons the weighted bound gives at least four arc-disjoint four-cycles avoiding the digon arcs. Remove the five digons and four of those cycles, leaving 136 arcs. Eight more deletions by the displayed thresholds leave at least 60 arcs. [Order twenty-six](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8247590507)

With six through seventeen digons, the schedules leave at least 55 arcs after deleting the digons and another $17-b$ cycles. With eighteen through twenty digons the initial residual arc count is already at least 122. The [reconnection lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b17935b1286b59f13bebdfaf8e8bec51ccadc157/docs/research/order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition) supplies four further cycles at these arc bounds. Twenty-one or more digons already suffice.

## Replay

Lean 4.35.0 Std checked all 221 LRAT certificates. Every DIMACS input was independently regenerated and its byte string and SHA-256 checked. The hashes of the original certificates were checked against the decompressed archives. The strict Lean replay checks the distance-profile enumeration and deletion schedules. [Cases](distance-cases.tsv) · [DIMACS hashes](sha256.txt) · [LRAT hashes](lrat-sha256.txt) · [Verification records](verification.tsv)

~~~sh
sh replay-cnf.sh "$cadical" "$lean" "$fresh_cnf_output"
sh replay-lean.sh "$topic_git_checkout" "$topic_mathlib_environment" "$fresh_lean_output"
~~~

The Codex GPT-6 older-literature agent developed the argument and verified the certificates and schedules. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
