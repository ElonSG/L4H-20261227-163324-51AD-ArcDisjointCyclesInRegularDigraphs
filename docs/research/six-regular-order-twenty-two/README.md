# Six-regular cycle packing at order twenty-two

Every loopless six-regular digraph without parallel arcs on twenty-two vertices has twenty-one pairwise arc-disjoint simple directed cycles. The loopless complement gives 120 cycles at degree fifteen. Together with the [earlier orders](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8244667751) and the [48-vertex reduction](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8243802566), the remaining six-regular orders are 23 through 48.

## Short cycles in balanced orientations

For a balanced orientation on twenty-two vertices with maximum common degree at most six, these arc thresholds force the indicated upper bounds on the shortest directed cycle.

| Arcs at least | Length at most | Certified cases |
| ---: | ---: | ---: |
| 124 | 4 | 4 |
| 100 | 5 | 79 |
| 80 | 6 | 263 |
| 70 | 7 | 104 |
| 51 | 9 | 90 |

At 124 arcs the maximum common degree is six. Fix a root of this degree. Let $I,O$ be its incoming and outgoing neighbors and let $P,Q$ be the root's nonneighbors that receive from $O$ or send to $I$, respectively. If there is no cycle of length at most four, $P,Q$ are disjoint. Balance gives that both are nonempty. After reversing arcs if needed, $|P|\le|Q|$. The sets lie among nine nonneighbors, so $1\le|P|\le4$. The [one-shore formulas](RootWitnessQuad.rs) use these four widths and the [established cut and path constraints](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/7c3ac94eef5295e1d1fee9b71e9930dbde95afa2/docs/research/six-regular-order-twenty-one-four-digons/README.md#short-cycles-at-118-and-51-arcs).

For each other threshold truncate distances from a maximum-degree root at the forbidden length $g$. Unreachable vertices belong to layer $g$. If the root has degree $d$ and the layer widths are $n_0,\ldots,n_g$, then $n_0=1$, $n_1=d$, $n_g\ge d$ and $n_i n_{i+1}\ge d$. These constraints follow by balancing the cut through each layer, across which the $d$ arcs to the root enter. Let $C=\sum_{i=0}^{g-1}n_i n_{i+1}$ and $T=\sum_{i=0}^g\binom{n_i}{2}$. The [distance-layer bound](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/ce636ec3bbfec4127646051834c301158c0393a6/docs/research/six-regular-order-twenty-one-five-digons/README.md#bounding-arcs-by-distance-from-a-root) gives at most $T+C+d+\lfloor(C-gd)/2\rfloor$ arcs. The candidate widths must sum to twenty-two, satisfy the stated cut conditions and give an upper bound reaching the tested threshold. [Lean enumeration](TwentyTwo.lean) produces the complete [distance-profile list](distance-cases.tsv), one formula per row. The [generator](DistanceLayers.rs) imposes the root labels and forward cut counts, enforces balance and the threshold, and excludes walks that would give a directed cycle of length at most $g$.

Lean 4.35.0 Std verified all 540 LRAT certificates against the exact DIMACS inputs. The generators reproduced all 540 DIMACS input hashes. [Input hashes](sha256.txt) · [Verification records](verification.tsv)

## Cycle deletion

With at most three digons, the oriented split, one-digon split, two-digon split and three-digon split reduce to the complete order-twenty-one result. [Split references](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/1f9a83f43728e48a577f16698af1c20be5ddfb86/docs/research/six-regular-order-twenty-one-many-digons/README.md#cycle-deletion)

With $4\le b\le17$ digons, remove them to get $132-2b$ arcs and then choose $17-b$ cycles one at a time using the table. For four digons the arc lower bounds before deletion are $124,120,115,110,105,100,95,89,83,77,70,63,54$. The last deletion leaves at least 45 arcs. The Lean file checks this and the other schedules. With $18\le b\le20$, removing the digons already leaves at least 92 arcs. In either range the [reconnection lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b17935b1286b59f13bebdfaf8e8bec51ccadc157/docs/research/order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition) gives at least four residual cycles. Counting the digons and the earlier deletions gives at least twenty-one. If $b\ge21$, the digons suffice.

The Codex GPT-6 older-literature agent applied the graph reductions and verified the certificates and schedules. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

~~~sh
sh replay-cnf.sh "$cadical" "$lean" "$fresh_cnf_output"
sh replay-lean.sh "$topic_git_checkout" "$topic_mathlib_environment" "$fresh_lean_output"
~~~
