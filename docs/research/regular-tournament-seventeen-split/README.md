# Missing-arc splitting for eight-regular tournaments

Every eight-regular tournament on seventeen vertices has a vertex that can be deleted and replaced by eight missing arcs. The resulting sixteen-vertex loopless digraph has both degrees eight, and its arc-disjoint cycle packings lift with size preserved. The Lean reduction takes the sixteen-vertex bound of 36 cycles as an open premise. [Lean reduction](lean/EightReduction.lean) · [Frozen packing predicate](../../../lean/targets/proposition/Target.lean) · [Earlier cycle lift](../regular-tournament-eleven-split/README.md)

At a vertex $v$ with a failed matching test, Hall's theorem gives incoming and outgoing shores $S,T$ of total size nine with every cross arc directed from $S$ to $T$. Degree counts leave the shapes $(3,6)$ and $(4,5)$ up to reversal. [Hall and degree counts](lean/EightCounts.lean) · [Vertex selection](lean/EightExists.lean)

For $(3,6)$ the three incoming vertices form a saturated directed triangle $x\to y\to z\to x$. Delete $x$, pair $z$ with $y$, and pair an outgoing neighbor $w$ of $v$ outside $T$ with $v$. The six residual sources match to $T$. There are at most $8\cdot6-\binom{6}{2}-3\cdot6-6=9$ forbidden entries. A full row would give its source six arcs to $T$ and three to $S$. A full column would give its target six arcs from outside plus four from $S$ and $v$. Each exceeds degree eight. Every other Hall obstruction needs at least ten forbidden entries. [Three-vertex shore repair](lean/UnbalancedEight.lean) · [Six-by-six matching](lean/EightHall.lean)

For $(4,5)$ the four incoming vertices each have at most two internal successors. The earlier four-vertex lemma gives a triangle $x\to y\to z\to x$ and a fourth vertex $k$ with $x\to k$ and internal outdegree at most one. The total internal outdegree is six, so besides $x$ at least one of $y,z$ also has internal outdegree two. Both vertices of internal outdegree two exhaust their outgoing arcs inside $S$ and towards $T$ and $v$. Vertex $k$ has at least one outgoing neighbor outside those sets. Delete $x$ and pair $z$ with $y$.

There are at most $8\cdot5-\binom{5}{2}-4\cdot5-5=5$ arcs from all outside vertices into $T$. Thus at most one outside vertex $b$ can point to all of $T$. If $v\to b$, use $b$ as the source paired to $v$ whenever a different outside source can be paired to $k$. If the outside source for $k$ is already $b$, use another source for $v$. If $b\to v$, then $b$ uses all eight outgoing arcs on $T$, $v$ and the two saturated vertices in $S$. Consequently $k\to b$, so use $b$ as the source paired to $k$. These choices remove any full row. A full column exceeds indegree eight because it already receives from all of $S$ and $v$. With at most five forbidden pairs and no full row or column, the earlier five-by-five matching lemma applies. [Full-row selection](lean/EightRepairChoices.lean) · [Four-vertex shore repair](lean/BalancedEight.lean) · [Earlier matching lemma](../regular-tournament-fifteen-split/lean/SevenHall.lean)

Rust independently constructs and checks three seventeen-vertex tournaments. The $(3,6)$ example leaves seven forbidden residual entries. The two $(4,5)$ examples each have a full row at vertex 9 before choosing the outside pairs. In one it is paired to $v$, in the other to $k$. Each check verifies all original tournament pairs, both restored degrees, and sixteen distinct original arcs for expanding the replacements. [Examples](check_eight.rs) · [Observed output](check_eight.log)

## Verification

Use the pinned Lean 4.35.0 environment and replay the eleven-, thirteen- and fifteen-vertex bundles in that order. The eight new modules compile with trust level zero and warnings as errors, and pass kernel replay. [Dependency replay](../regular-tournament-fifteen-split/README.md) · [Verification](verification.tsv) · [Axioms](axioms.txt)

```sh
sh replay.sh "$pinned_lake_environment" "$replayed_eleven_vertex_bundle" "$replayed_thirteen_vertex_bundle" "$replayed_fifteen_vertex_bundle" "$fresh_work"
rustc --edition=2021 -D warnings check_eight.rs -o "$fresh_work/check_eight"
"$fresh_work/check_eight"
```

The Codex GPT-6 older-literature agent developed and formalized the degree-eight repairs and constructed the examples. The proof uses the earlier split and lift, the four-vertex lemma and the five-by-five matching lemma. Original additions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Alon–McDiarmid–Molloy, Conjecture 1](https://web.math.princeton.edu/~nalon/PDFS/cycles6.pdf#page=1)
