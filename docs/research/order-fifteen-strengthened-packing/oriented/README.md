# The order-fifteen degree-six oriented case

Every six-regular oriented graph of order fifteen has a missing-arc split. With no digons, the graph of unordered pairs with neither arc is simple 2-regular: each vertex has twelve distinct neighbors and two nonneighbors. Hence its isomorphism type is determined by the lengths of its undirected cycles. The possible length multisets are the seventeen partitions of 15 into parts of size at least three. [Case list](cases.tsv) · [Partition generator](partitions.awk)

Fix each missing-pair graph. Every remaining pair carries one arc, and its Boolean variable selects the direction. Cardinality clauses enforce six arcs both entering and leaving each vertex. Further clauses require a Hall obstruction to a split at every vertex. Such an obstruction is given by two subsets of the in- and out-neighborhoods with total size seven, such that no suitable missing arc joins any source in the first subset to any target in the second. This criterion follows by taking a Hall-violating subset of size $s$ and choosing $7-s$ unavailable outgoing neighbors.

The least orientation word in an orbit under missing-pair graph automorphisms and full reversal satisfies the imposed lexicographic comparisons. It also starts with a zero at the first one-way arc, since full reversal flips that bit. Therefore normalization retains a representative of any hypothetical counterexample. The implemented comparisons cover rotations and reflections of the missing-pair cycles, exchanges of matching cycles, and additional single and double swaps where they preserve the missing-pair graph.

CaDiCaL found all seventeen formulas unsatisfiable, and Lean 4.35.0's Std LRAT executable checker verified all certificates. A second cold run regenerated every formula and checked new certificates. [Observed original results](verification.tsv) · [Independent cold results](verified-cold.tsv)

A split restores indegree and outdegree six by matching along missing arcs. The neighborhoods are disjoint because the input is oriented, so no loop is introduced. The [order-fourteen packing result](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8234389093) gives 21 arc-disjoint cycles in the smaller graph. The [Lean lifting theorem](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/87ad0f5f666110f76853984f50d42a4a3715840b/docs/research/regular-tournament-eleven-split/lean/SplitLiftsPacking.lean) transfers the packing to the original graph. Complementation gives the corresponding degree-eight cases.

~~~sh
sh replay.sh "$cadical" "$lean" "$fresh_work"
~~~
