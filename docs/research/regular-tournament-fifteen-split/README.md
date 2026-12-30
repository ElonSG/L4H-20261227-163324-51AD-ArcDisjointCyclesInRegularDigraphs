# Missing-arc splitting for seven-regular tournaments

Every seven-regular tournament on fifteen vertices admits deletion of one vertex and insertion of seven arcs that were absent from the tournament. This produces a fourteen-vertex seven-regular loopless digraph. The earlier cycle lift preserves the size of any arc-disjoint packing in the smaller graph. Thus the fifteen-vertex tournament case follows from the open fourteen-vertex seven-regular premise for 28 cycles. [Lean implication](lean/SevenReduction.lean) · [Frozen packing predicate](../../../lean/targets/proposition/Target.lean) · [Prior split and lift](../regular-tournament-eleven-split/README.md)

At a vertex $v$, the admissible new arcs go from its incoming neighbors to its outgoing neighbors and must be absent from the original tournament. If there is no perfect matching, Hall's theorem gives shores $S,T$ of total size eight with every cross arc pointing from $S$ to $T$. Degree counting restricts the shore sizes to $(3,5)$, $(4,4)$ and $(5,3)$. Reversing the arcs swaps the first and last cases. [Hall obstruction](lean/SevenHall.lean) · [Degree counts](lean/SevenCounts.lean) · [Vertex selection](lean/SevenExists.lean)

For $(3,5)$ the three vertices of $S$ form a directed triangle $x\to y\to z\to x$, with all their outgoing arcs within $S$, to $v$, or to $T$. Delete $x$. Pair $z$ with $y$ and any outgoing neighbor $w$ of $v$ outside $T$ with $v$. The remaining five incoming vertices of $x$ must be matched to $T$. At most $7\cdot5-\binom{5}{2}-3\cdot5-5=5$ pairs are forbidden. A fully forbidden row would exceed outdegree seven because its vertex already sends three arcs to $S$. A fully forbidden column would exceed indegree seven because its vertex already receives four arcs from $S$ and $v$. Any other Hall obstruction needs at least eight forbidden pairs. [Unbalanced repair](lean/UnbalancedSeven.lean) · [Five-by-five matching](lean/FivePairingShores.lean)

For $(4,4)$ all vertices of $S$ have internal outdegree at most two. Lean checks a four-vertex lemma by evaluating the 64 orientations of the six unordered pairs. There are distinct $x,y,z,k\in S$ with $x\to y\to z\to x$ and $x\to k$, with $k$ having at most one internal successor. Vertex $x$ uses all seven outgoing arcs on $y,k,v$ and $T$. Vertex $k$ sends an arc to some $a$ outside $S,T,\{v\}$, so $a\to x$. Delete $x$ and add $z\to y$, $a\to k$ and $w\to v$ with $w\ne a$ among the three outgoing neighbors of $v$ outside $T$. Four sources and $T$ remain. At most $7\cdot4-\binom{4}{2}-4\cdot4-4=2$ pairs are forbidden, so the earlier four-by-four matching lemma supplies the rest. [Four-vertex lemma](lean/FourVertexPattern.lean) · [Balanced repair](lean/BalancedSeven.lean) · [Four-by-four matching](../regular-tournament-thirteen-split/lean/DegreeSixFewEdges.lean)

The Rust replay checks both obstruction shapes in actual seven-regular tournaments. Vertex 14 fails Hall in each example. At vertex 0 the residual matching has four forbidden pairs in the $(3,5)$ example and one in the $(4,4)$ example. The replay checks both surviving degrees and the fourteen distinct original arcs used to expand the seven replacements. [Examples](check_seven.rs) · [Observed output](check_seven.log)

## Verification

Use the pinned Lean 4.35.0 environment and replay the eleven-vertex bundle, then the thirteen-vertex bundle. The eleven new modules compile with trust level zero and warnings as errors and replay in the Lean kernel. [Eleven-vertex dependency](../regular-tournament-eleven-split/README.md) · [Thirteen-vertex dependency](../regular-tournament-thirteen-split/README.md) · [Verification](verification.tsv) · [Axioms](axioms.txt)

```sh
sh replay.sh "$pinned_lake_environment" "$replayed_eleven_vertex_bundle" "$replayed_thirteen_vertex_bundle" "$fresh_work"
rustc --edition=2021 -D warnings check_seven.rs -o "$fresh_work/check_seven"
"$fresh_work/check_seven"
```

The Codex GPT-6 older-literature agent developed and formalized the degree-seven repairs and constructed the examples. The formalization reuses the degree restoration and cycle lift from the eleven-vertex case and the four-by-four matching lemma from the thirteen-vertex case. Original additions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Alon–McDiarmid–Molloy, Conjecture 1](https://web.math.princeton.edu/~nalon/PDFS/cycles6.pdf#page=1)
