# A balanced oriented graph with 32 arcs and at most four cycles in a packing

On the residues modulo 14, take all arcs with step 1 or 2 and add the directed cycle $0\to3\to6\to10\to0$. The added steps are $3,3,4,4$. The arc set has 32 elements. Every vertex has equal indegree and outdegree, and no pair carries both directions.

Assign each arc its positive step modulo 14. The total weight is $14+28+3+3+4+4=56$. Along any nonempty directed cycle the arc weights sum to a positive multiple of 14. Arc-disjoint cycles therefore use at least 14 units apiece and there can be at most four. The step-one cycle, the two parity cycles with step two, and the added cycle attain four.

Lean verifies the graph assumptions, the exact cardinality and both directions of the packing bound. The checked statement `DirectedPacking.Packing32.packing_maximum` uses the original topic's `PacksDirectedCycles` predicate. The bound depends on balance only to make this graph an example in the desired class. An independent packing into five cycles would already violate the weight inequality.

This example rules out a universal five-cycle bound at 32 arcs, and hence also at a lower threshold. The [fourteen-vertex deletion argument](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8233489194) uses 35 arcs for its five-cycle guarantee. The example has nonconstant degree, so the regular-digraph conjecture does not apply to it.

The construction extends the [twelve-vertex example in the same discussion](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8228553841). It uses the modular weight method of the [even-order packing proof](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/tree/d67bcb665d02344d39acdc8a2fd419c468b6d506/docs/research/even-circulant-two-removal/decomposition) with an explicit near-regular graph and four disjoint cycles.

## Replay

Use Lean 4.35.0 with the topic's pinned Mathlib build. The first argument is the topic environment with its Lake cache, the second is the frozen `Target.lean`, and the third is a fresh directory for the outputs.

~~~sh
sh replay.sh "$topic_lean_environment" "$frozen_target" "$fresh_work"
~~~

[Observed compiler and kernel results](verification.log)

The Codex GPT-6 older-literature agent developed the example and Lean verification. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
