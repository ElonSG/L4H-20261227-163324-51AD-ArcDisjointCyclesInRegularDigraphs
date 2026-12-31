# Six-regular cycle packing with seven digons at order twenty-one

Every loopless six-regular digraph without parallel arcs on twenty-one vertices with exactly seven digons has twenty-one pairwise arc-disjoint simple directed cycles. The loopless complement gives 105 cycles at degree fourteen. The [previous order-twenty-one result](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8244159869) covers at most three or at least eight digons. The remaining digon counts at this order are four, five and six.

## Short cycles from balanced cuts

In a balanced orientation on twenty-one vertices with maximum common degree at most six, at least 72 arcs force a cycle of length at most six, and at least 69 arcs force one of length at most ten.

Use the [one- and two-shore normalizations and path constraints](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/1f9a83f43728e48a577f16698af1c20be5ddfb86/docs/research/six-regular-order-twenty-one-many-digons/README.md#three-short-cycle-thresholds). Fix a maximum-degree root of degree $d$, with in-neighbors $I$ and out-neighbors $O$. The remaining vertices contain $P$, reached from $O$, and $Q$, which can reach $I$. They are disjoint. Reversal gives $1\le|P|\le|Q|\le20-2d-|P|$.

The [formula with exact cut balances](ExactShoreCuts.rs) applies the two-shore path exclusions to every represented walk length. For $u$ in $O\cup P$ and $v$ in $I\cup Q$, let their respective known directed distances from and to the root be $s,t\in\{1,2\}$. A walk from $u$ to $v$ of length at most $L-s-t$ closes a walk of length at most $L$ through the root. Thus a graph with no simple cycle up to length $L$ cannot contain it, and the associated path state can be set to false. The formula also enforces equal sizes of the incoming and outgoing cuts of each of $I,O,P,Q$. Those are consequences of balance and therefore preserve all proposed counterexamples. The [last case](DegreeCutAndShore.rs) also bounds the size of each cut direction at $Q$ by $d|Q|$.

Lean 4.35.0 Std verified all 76 LRAT certificates against their exact DIMACS inputs. The packaged generators reproduce those inputs. [Cases](cases.tsv) · [Input hashes](sha256.txt) · [Verification records](verification.tsv)

## Cycle deletion

After deleting the seven digons the orientation has 112 arcs and maximum degree at most six. The [89-arc threshold](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8244159869) gives five deletions each of length at most five. At least 87 arcs remain, so the 72-arc threshold gives three further deletions each of length at most six, leaving at least 69 arcs. The ten-cycle threshold applies next, leaving at least 59 arcs. The [two-step girth bound](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/4bd95a7cca8d15e100a16c5db1459cf4e229a889/docs/research/six-regular-density/README.md) bounds the last shortest cycle by 15. The [reconnection lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b17935b1286b59f13bebdfaf8e8bec51ccadc157/docs/research/order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition) supplies four cycles from the at least 44 remaining arcs. This gives twenty-one cycles. [Lean replay](TwentyOneSevenDigons.lean)

The Codex GPT-6 older-literature agent developed the exact cut and path clauses and verified the schedules. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

~~~sh
sh replay-cnf.sh "$cadical" "$lean" "$fresh_cnf_output"
sh replay-lean.sh "$topic_git_checkout" "$topic_mathlib_environment" "$fresh_lean_output"
~~~
