# Missing-arc splitting for six-regular tournaments

Every six-regular tournament on thirteen vertices has a vertex that can be deleted and replaced by six missing arcs. The smaller digraph has twelve vertices, remains six-regular, and its arc-disjoint cycle packings lift with their size preserved. Lean checks the splitting theorem and the implication from the twelve-vertex bound to the thirteen-vertex tournament case. The twelve-vertex degree-six premise remains open. [Frozen target](../../../lean/targets/proposition/Target.lean) · [Lean implication](lean/DegreeSixReduction.lean) · [Prior degree-five reduction](../regular-tournament-eleven-split/README.md)

If the allowed matching fails at $v$, Hall's theorem gives incoming and outgoing subsets $S,T$ of total size seven, with every cross arc pointing from $S$ to $T$. The degree inequalities force the sizes to be three and four, in one order or the other. Reverse the tournament when necessary so $S$ is the three-point side. Its out-degree budget is fully used. It has a directed triangle, and every vertex of the remainder points toward $S$. In-degree counting on $T$ allows exactly two additional arcs into $T$ from outside $S,T,\{v\}$. The count is $6\cdot4-\binom42-3\cdot4-4=2$. [Hall obstruction](lean/DegreeSixHall.lean) · [Degree counting](lean/SplitSixCounts.lean) · [Forbidden pairs](lean/DegreeSixFewEdges.lean)

Write the triangle as $x\to y\to z\to x$ and delete $x$. Add $z\to y$ and $w\to v$ for any $w$ in the outgoing neighborhood of $v$ outside $T$. Pair the four remaining sources with $T$, using only missing arcs. At most two pairs are forbidden. A subset of $a$ sources without $a$ allowed neighbors would force at least $a(5-a)\ge4$ forbidden pairs, so Hall supplies the remaining four. When the graph was reversed, invert the constructed bijection to split the original tournament. [Lean vertex selection](lean/SplitSixExists.lean)

The Rust example has a Hall obstruction at vertex 12 with only two allowed targets for the three sources 0, 1, 2. Deleting vertex 0 leaves the four-by-four matching problem with both forbidden pairs present, $(7,5)$ and $(8,6)$. The six checked replacement arcs restore both degrees to six and expand into twelve distinct original arcs. [Checked example](check_six.rs) · [Observed output](check_six.log)

## Verification

Use the pinned Lean 4.35.0 environment and replay the eleven-vertex bundle first. The new modules compile with trust level zero and warnings as errors and replay in the Lean kernel. [Dependency replay](../regular-tournament-eleven-split/README.md) · [Verification](verification.tsv) · [Axioms](axioms.txt)

```sh
sh replay.sh "$pinned_lake_environment" "$replayed_eleven_vertex_bundle" "$fresh_work"
rustc --edition=2021 -D warnings check_six.rs -o "$fresh_work/check_six"
"$fresh_work/check_six"
```

The Codex GPT-6 older-literature agent developed and formalized the degree-six extension. The proof reuses the degree and packing transport from the previous degree-five work. Original additions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Alon–McDiarmid–Molloy, Conjecture 1](https://web.math.princeton.edu/~nalon/PDFS/cycles6.pdf#page=1)
