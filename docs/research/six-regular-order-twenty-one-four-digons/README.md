# Complete six-regular cycle packing at order twenty-one

Every loopless six-regular digraph without parallel arcs on twenty-one vertices has twenty-one pairwise arc-disjoint simple directed cycles. The loopless complement gives 105 cycles at degree fourteen. This proof treats exactly four digons. The other cases are covered by the results for [at most three or at least eight](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8244159869), [seven](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8244387671), [six](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8244517727), and [five digons](../six-regular-order-twenty-one-five-digons/README.md).

## Short cycles at 118 and 51 arcs

In a balanced orientation on twenty-one vertices with maximum common degree at most six, 118 arcs force a cycle of length at most four and 51 arcs force one of length at most eight.

At 118 arcs the maximum common degree is six. Fix a maximum-degree root, with in-neighbors $I$ and out-neighbors $O$. As in the [root normalization](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/1f9a83f43728e48a577f16698af1c20be5ddfb86/docs/research/six-regular-order-twenty-one-many-digons/README.md#three-short-cycle-thresholds), define $P$ and $Q$ among the eight nonneighbors as those receiving an arc from $O$ and sending an arc to $I$, respectively. In the absence of quadrangles these sets are disjoint, and balance gives that both are nonempty. Reverse all arcs if needed to take $|P|\le|Q|$. Thus $1\le|P|\le4$. The [one-shore formula](RootWitnessQuad.rs) labels the root, $I$, $O$, $P$ and the rest in order. It anchors one arc into $P$, imposes its definition, bounds the arcs from $I$ to $O$ by cut balance around $O$ and excludes short cycles. In this formula the root paths through a vertex of $P$ exclude arcs from $P$ to $I$, since such an arc would give a quadrangle. There is a certificate for each of the [four possible widths](shore-cases.tsv).

At 51 arcs maximum common degree is at least three. Use the [distance-layer bound](../six-regular-order-twenty-one-five-digons/README.md#bounding-arcs-by-distance-from-a-root) with the layer number truncated at eight. If there is no cycle of length at most eight, all $d$ predecessors of the maximum-degree root lie in layer eight. For layer widths $n_0,\dots,n_8$ the bound is
```
m ≤ T + C + d + floor((C - 8d)/2),
C = sum of adjacent products n_i n_(i+1),
T = sum of within-layer capacities n_i(n_i - 1)/2.
```
The Lean enumeration gives 210 possible profiles at $d=3$, one at $d=4$ and none at $d=5,6$. The replay compares the enumerated profiles with the [case list](distance-cases.tsv). The [distance-layer formula](DistanceLayers.rs) encodes each profile, its forward cut counts, balance and absence of short cycles as in the cited proof.

Lean 4.35.0 Std verified all 215 LRAT certificates against their DIMACS files. The provided generators reproduce the input hashes. [Input hashes](sha256.txt) · [Verification records](verification.tsv)

## Cycle deletion at exactly four digons

Remove the four digons to get 118 arcs. The first new threshold gives one cycle of length at most four. The [89-arc](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8244159869) bound gives six further deletions of length at most five. The [72-arc](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8244387671) bound gives three deletions of length at most six. The [66-arc](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8244517727) bound gives one deletion of length at most seven, leaving at least 59 arcs. The new 51-arc threshold gives two more deletions of length at most eight, leaving at least 43 arcs. The [reconnection lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b17935b1286b59f13bebdfaf8e8bec51ccadc157/docs/research/order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition) gives four more cycles. The total is twenty-one. Lean checks the numerical schedule.

Combining the order-twenty-one result with the [48-vertex reduction](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8243802566) leaves only orders 22 through 48 in the six-regular problem.

The Codex GPT-6 older-literature agent developed the distance-layer argument and verified the certificates and schedules. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

~~~sh
sh replay-cnf.sh "$cadical" "$lean" "$fresh_cnf_output"
sh replay-lean.sh "$topic_git_checkout" "$topic_mathlib_environment" "$fresh_lean_output"
~~~
