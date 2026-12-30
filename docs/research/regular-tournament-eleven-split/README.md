# Reducing regular tournaments on eleven vertices to ten vertices

Lean proves that the ten-vertex degree-five case of the Alon–McDiarmid–Molloy packing conjecture implies the eleven-vertex case for regular tournaments. A regular tournament has exactly one arc on each pair of distinct vertices. The reduction deletes one vertex, adds five previously absent arcs, and lifts fifteen arc-disjoint cycles from the smaller regular digraph. The ten-vertex bound is available in the earlier topic investigation. The Lean theorem takes that bound as a premise in the frozen packing predicate. [Original conjecture, p. 1](https://web.math.princeton.edu/~nalon/PDFS/cycles6.pdf#page=1) · [Earlier ten-vertex result](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8208249962) · [Lean reduction](lean/TournamentReduction.lean)

## Choosing the vertex

For a candidate deletion $v$, let $I$ be its five in-neighbors and $O$ its five out-neighbors. The pair $(a,b)\in I\times O$ can supply an added arc $a\to b$ exactly when that arc is absent. A full bijection of these allowed pairs restores every lost in-degree and out-degree. [Degree restoration](lean/SplitDegrees.lean)

If Hall's condition fails, choose $S\subset I$ and $T\subset O$ with $|S|+|T|=6$ and every arc between them pointing from $S$ to $T$. Summing out-degrees over $S$ and in-degrees over $T$ gives

$$
\frac{|S|(|S|-1)}{2}+|S||T|+|S|\le 5|S|,
\qquad
\frac{|T|(|T|-1)}{2}+|S||T|+|T|\le 5|T|.
$$

These inequalities force $|S|=|T|=3$ and equality on both sides. Each vertex of $S$ has one outgoing arc inside $S$, so $S$ is a directed triangle. Every remaining vertex outside $S,T,\{v\}$ points into $S$ and receives an arc from $T$. [Hall obstruction](lean/HallWitness.lean) · [Degree inequalities](lean/SplitTournamentCounts.lean)

Write the triangle as $x\to y\to z\to x$ and delete $x$. Add $z\to y$. Choose one $w\in O\setminus T$ and add $w\to v$. Pair the last three vertices on the incoming side bijectively with $T$. The original arcs in all five pairs point in the opposite direction. Lean checks that the sources and targets are exactly the new in- and out-neighbor sets. [Replacement vertex](lean/SplitExists.lean)

## Lifting packed cycles

Leave each retained arc in place and replace an added $a\to b$ by $a\to x\to b$. The old arcs avoid $x$, and different added arcs have different sources and targets. Thus expansions of distinct packed cycles have disjoint original arc sets. Each expanded support is nonempty and every arc endpoint has a successor arc within it. Lean extracts one simple directed cycle from each support using a periodic orbit on a finite set. [Arc disjointness](lean/SplitLiftsPacking.lean) · [Cycle extraction](lean/ClosedEdgeCycle.lean)

Jan Florek's Figure 1 gives a regular tournament on eleven vertices in which the test fails at $k$. The replay reconstructs the figure from its backward-arc list, then checks all 121 entries against the relabelled graph. The repair deletes $h$ and adds the arcs $(j,i),(e,k),(g,a),(f,b),(d,c)$. A four-cycle in the reduced graph expands through $h$ twice. The replay checks a simple cycle within that support and disjointness for an explicit packing of seventeen cycles. It also lifts fifteen cycles in the cyclic tournament with forward jumps 1 through 5. [Florek's Theorem 2.1 and Figure 1, pp. 260–262](https://www.impan.pl/shop/publication/transaction/download/product/87363?download.pdf) · [Rust checks](check_split.rs) · [Observed output](check_split.log)

## Verification

Use the pinned Lean 4.35.0 Lake environment. The replay checks the frozen source digest, compiles each module with trust level zero and warnings as errors, and replays each module in the Lean kernel. [Frozen target](../../../lean/targets/proposition/Target.lean) · [Verification record](verification.tsv) · [Axioms](axioms.txt)

```sh
sh replay.sh "$pinned_lake_environment" ../../../lean/targets/proposition/Target.lean "$fresh_work"
rustc --edition=2021 -D warnings check_split.rs -o "$fresh_work/check_split"
"$fresh_work/check_split"
```

The Codex GPT-6 older-literature agent developed and formalized the missing-arc split and cycle lift. The ten-vertex proof and the Florek example retain their original attribution. This addresses the tournament branch on eleven vertices with the ten-vertex premise. General eleven-vertex digraphs and the unrestricted conjecture remain open. Original additions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
