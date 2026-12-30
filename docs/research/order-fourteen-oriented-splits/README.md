# Missing-arc splits on fourteen vertices

Every five-regular oriented graph on fourteen vertices has fifteen arc-disjoint simple directed cycles. Every six-regular digraph on fourteen vertices with at most two digons has 21. Both results use vertex splits and the [thirteen-vertex packing theorem](../order-thirteen-degree-six/README.md). The complement identity gives the matching cases at degrees eight and seven.

The degree-five result also follows from the [written proof of splittability at every order](degree-five.md). Its residual matching lemma is checked by Lean. The computation below gives an independent proof of the existence of a split at order fourteen. At degree six it covers graphs with at most two digons.

## Matching test

At each vertex match its in-neighbors to its out-neighbors along absent nonloop arcs. If a perfect matching fails, there are an incoming shore and an outgoing shore with total size $d+1$, where $d$ is the degree. Each cross pair is forbidden, since either its two vertices coincide or the arc from the incoming to the outgoing side is present. The [Lean Hall implications](../order-thirteen-degree-six/SixRegularSplit.lean) formalize the degree-six version. The degree-five model uses the same Hall calculation with total size six and disjoint neighborhoods.

Each formula assigns orientations and a Hall obstruction at every vertex. It encodes exact cardinalities by Boolean prefix counts and forces each shore member to be a neighbor of the indicated kind. A cross pair of different vertices forces the corresponding arc. Unsatisfiability implies that at least one vertex admits a split. This split preserves both degrees and creates no loop. The known thirteen-vertex packing then lifts along its replaced length-two paths.

## Degree five without digons

Fix a vertex and label its three nonneighbors, five incoming neighbors and five outgoing neighbors. Among the three nonneighbors, the undirected graph of missing pairs has zero, one, two or three edges. Any graph on three vertices with a fixed edge count is isomorphic to the corresponding canonical case $0$, $1$, $3$ or $7$, the bit mask for the three possible missing pairs.

For a fixed case, the remaining labels may be changed by permutations of each of the three groups that preserve the specified missing pairs. Select a labeling with the lexicographically least word of pair colors, with both orientations and absence recorded. This permits imposing lexicographic comparisons against each color-preserving candidate permutation. The generator uses single transpositions and products of two disjoint transpositions that preserve the fixed data. All four formulas are unsatisfiable.

## Degree six with zero, one or two digons

With no digons the missing pairs form a perfect matching, one incident at every vertex. Normalize the orientation using lexicographic comparisons against within-pair swaps and exchanges of two missing pairs, with either order within each exchanged pair.

With digons, a vertex having $b_v$ incident digons has exactly $b_v+1$ missing pairs. Let the support consist of the endpoints of digons. Enumerate the undirected digon graphs on their support, then enumerate every possible missing-pair edge set within the support, excluding digon edges and respecting the missing-degree bounds. Any remaining missing degree at a support vertex is supplied by separate outside vertices. Those outside vertices have missing degree one, and each remaining outside vertex is then paired with another one. This accounts for all assignments up to relabeling. Deduplicating by color-preserving bijection gives one case at one digon and eight at two digons.

For each such case, fix the joint digon and missing topology and normalize the one-way orientations using lexicographic comparisons against color-preserving single swaps and double disjoint swaps. Each orbit has a lexicographically least word satisfying these comparisons, so no orbit is lost. All ten degree-six formulas are unsatisfiable.

## Replay

CaDiCaL 2.1.2 generated 14 LRAT certificates, each checked with the executable sound LRAT checker from Lean 4.35.0 Std. The Rust generator and the written symmetry argument establish which graphs these formulas cover. The certificate check verifies the generated formulas. [Observed certificates](verification.tsv)

~~~sh
sh replay.sh /path/to/cadical /path/to/lean "$fresh_work"
~~~

For the separate degree-five matching lemma, compile `ColumnMatching.lean` in the topic's pinned Mathlib environment using `--trust=0 -DwarningAsError=true` and replay with `leanchecker ColumnMatching`. [Lean output](lean-final.log)

The Codex GPT-6 older-literature agent developed these arguments and generated the checks. Original additions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
