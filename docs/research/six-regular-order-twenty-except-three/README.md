# Six-regular cycle packing on twenty vertices except exactly three digons

Every loopless six-regular digraph without parallel arcs on twenty vertices with at most two or at least four digons has twenty-one pairwise arc-disjoint simple directed cycles. The loopless complement gives ninety-one cycles at degree thirteen in those cases.

## Short cycles in balanced orientations

In a balanced orientation on twenty vertices with maximum common degree at most six, the arc counts below guarantee a cycle no longer than the stated length.

| Arcs at least | Length at most |
| ---: | ---: |
| 99 | 4 |
| 79 | 5 |
| 63 | 6 |
| 56 | 7 |
| 51 | 8 |

The [root normalization from order nineteen](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/6dd2e163df4643183f12c31e1915cab36aa66378/docs/research/six-regular-order-nineteen-except-three/README.md#five-short-cycle-thresholds) applies at each possible maximum degree $d$. Fix such a vertex, denote its incoming and outgoing shores by $I,O$, and write $Z$ for its $19-2d$ nonneighbors. For a counterexample, define $P$ to be the set of vertices in $Z$ receiving from $O$, and $Q$ those sending to $I$. By reversal we may assume $1\le |P|\le |Q|$, and they are disjoint since there is no quadrangle. Number $P$ first in $Z$ and normalize one arc from $O$ into $P$. The number of arcs from $I$ into $O$ is at most $d(|P|-1)$ by balance of the cut around $O$.

The [ordinary root formula](RootWitness.rs) covers most combinations. In two cases we also number $Q$ last in $Z$ and normalize one arc from $Q$ into $I$. The [two-shore formula](BothShoreWitnesses.rs) fixes the new anchor arc, forbids all arcs from $Z\setminus Q$ into $I$, and requires an arc from every vertex of $Q$ into $I$. The ordered blocks fix both anchor pairs and preserve the corner sizes. Enumerate $|Q|$ from $|P|$ to $19-2d-|P|$. This includes all counterexamples. For the 51-arc threshold, a certificate with 49 arcs can be used whenever it proves the same length bound in the required normal form, since the arc-count hypothesis in that formula is a lower bound.

Both formulas enforce exact balance, the degree cap and absence of cycles up to the stated length, using prefix counters and layers of directed walks. Lean 4.35.0 Std verified all 83 LRAT certificates against their corresponding DIMACS inputs. The packaged generators reproduce the inputs. [Cases](cases.tsv) · [Input hashes](sha256.txt) · [Verification records](verification.tsv)

## Applying the thresholds

The cases with zero, one or two digons use the [oriented split lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b4fec9090043480e930af03c440f118f2da7df8f/docs/research/six-regular-oriented-split/README.md), the [split bound](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8240657244) or the [two-digon split theorem](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8241099003), respectively. The [complete order-nineteen theorem](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8243253452) supplies the cycles to lift.

For $4\le b\le17$ digons, remove the digons and delete $17-b$ successive shortest cycles from the balanced orientation, initially with $120-2b$ arcs. The [Lean replay](TwentyExceptThree.lean) checks that all thresholds used in the deletion schedules apply and that at least 41 arcs remain. When $b=4$, the lower bounds before deletion are $112,108,104,100,96,91,86,81,76,70,64,58,51$ and at least 43 arcs remain. The [reconnection lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b17935b1286b59f13bebdfaf8e8bec51ccadc157/docs/research/order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition) gives four further cycles. For $18\le b\le20$, just removing the digons leaves at least 41 arcs and reconnection gives the remaining cycles. At least twenty-one digons already supply the packing.

The Codex GPT-6 older-literature agent verified the two-shore cases and the deletion schedules. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

~~~sh
sh replay-cnf.sh "$cadical" "$lean" "$fresh_cnf_output"
sh replay-lean.sh "$topic_git_checkout" "$topic_mathlib_environment" "$fresh_lean_output"
~~~
