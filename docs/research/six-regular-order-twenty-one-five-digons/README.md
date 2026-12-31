# Six-regular cycle packing with five digons at order twenty-one

Every loopless six-regular digraph without parallel arcs on twenty-one vertices with exactly five digons has twenty-one pairwise arc-disjoint simple directed cycles. Its loopless complement has 105 cycles at degree fourteen. The [earlier results](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8244517727) now leave only the four-digon case at order twenty-one.

## Bounding arcs by distance from a root

A balanced orientation on twenty-one vertices with maximum common degree at most six and at least 52 arcs has a simple directed cycle of length at most nine.

Assume such a cycle is absent. Fix a vertex $r$ of maximum common degree $d$, where $3\le d\le6$. Give each vertex its directed distance from $r$, truncated at nine, with unreachable vertices also placed in layer nine. Let $n_i$ be the number of vertices in layer $i$. Then $n_0=1$, $n_1=d$, and $n_9\ge d$ because every predecessor of $r$ lies in layer nine. Every arc increases the layer number by at most one. For the cut between layers $0,\ldots,i$ and the rest, where $0\le i<9$, all $d$ arcs into the root enter the cut. Balance implies at least $d$ arcs leave, each from layer $i$ to $i+1$. Hence $n_i n_{i+1}\ge d$.

Write $C=\sum_{i=0}^8 n_i n_{i+1}$ for adjacent-pair capacity and $T=\sum_{i=0}^9 \binom{n_i}{2}$ for within-layer capacity. Let $F$ count arcs to the next layer and $B$ count arcs to the preceding layer. Then $F+B\le C$ by orientation. Let $L$ count backward arcs dropping at least two layers other than the $d$ arcs into the root. Balance makes the sum of all signed layer increments over the arcs zero. The root predecessors contribute a drop of $9d$, so $9d+B+2L\le F$. Thus the total arc count satisfies
```
m ≤ T + F + B + d + L ≤ T + C + d + floor((C - 9d)/2).
```

The [Lean enumeration](TwentyOneFiveDigons.lean) checks the numerical bound and enumerates the ordered layer widths summing to twenty-one. There are no feasible profiles at $d=4,5,6$ with an upper bound reaching 52, and exactly ten at $d=3$. The replay compares that enumeration with the ordered [case list](cases.tsv).

For each remaining profile the [formula](DistanceLayers.rs) labels the layers in increasing order and fixes the root arcs. It forbids jumps of more than one layer forward, requires at least $d$ forward arcs across every cut, and imposes balance, the degree cap and the arc threshold. The existing path-layer method excludes short cycles. Lexicographic minimization within each layer, with root predecessors kept in their own block, preserves all imposed constraints. Therefore every hypothesized graph gives a satisfying assignment to one of these formulas. Lean 4.35.0 Std verified all ten LRAT certificates proving unsatisfiability against their exact DIMACS inputs. [Input hashes](sha256.txt) · [Verification records](verification.tsv)

## Cycle deletion

Delete the five digons, leaving 116 arcs in a balanced orientation. The [89-arc](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8244159869), [72-arc](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8244387671) and [66-arc](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8244517727) thresholds give six deletions of length at most five, three of length at most six and one of length at most seven. This leaves at least 61 arcs. The new threshold gives two further deletions of length at most nine, with at least 43 arcs left. The [reconnection lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b17935b1286b59f13bebdfaf8e8bec51ccadc157/docs/research/order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition) supplies four more cycles, giving twenty-one in total. Lean checks the numerical schedule.

The Codex GPT-6 older-literature agent developed the distance-layer bound and verified the certificates and schedule. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

~~~sh
sh replay-cnf.sh "$cadical" "$lean" "$fresh_cnf_output"
sh replay-lean.sh "$topic_git_checkout" "$topic_mathlib_environment" "$fresh_lean_output"
~~~
