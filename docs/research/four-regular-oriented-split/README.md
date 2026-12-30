# Splitting a 4-regular oriented graph

Every nonempty finite 4-regular oriented graph has a vertex that can be deleted and replaced by four missing arcs. The resulting digraph is loopless and 4-regular, and each of its arc-disjoint cycle packings lifts with the same size. The replacement arcs are absent in their selected direction. The resulting digraph can have digons.

By the verified [thirteen-vertex bound](../order-thirteen-degree-six/README.md), every 4-regular oriented graph on fourteen vertices has ten arc-disjoint simple directed cycles. The [complement identity](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2) gives 45 cycles for 9-regular digraphs on fourteen vertices whose complements are oriented.

## Proof

If the matching from in-neighbors to out-neighbors along missing arcs fails at a vertex $v$, Hall's theorem gives incoming and outgoing shores $S,T$ of total size five with every arc from $S$ to $T$ present. Each shore has size at most four, and neither is empty. A shore of size four would force the vertex on the opposite shore to have degree at least five when the arc to or from $v$ is counted. Hence the sizes are $(2,3)$ or $(3,2)$.

In a $(2,3)$ obstruction, the two members of $S$ have the same complete out-neighborhood $Z=T\cup\{v\}$. The vertex $v$ sends to the other three vertices in $Z$. Since a pair has at most one orientation, any fixed $Z$ can cause this type of obstruction for at most one vertex.

Suppose every vertex has an obstruction. At a vertex $v$ with an out-neighborhood twin $w$, a $(3,2)$ obstruction is impossible. Any $t\in T$ would receive four arcs from $S\cup\{v\}$ and an additional arc from $w$. The twin $w$ is distinct from $v$ and is outside $S$, since $w\to v$ would imply a loop at $v$. Thus both members of any nontrivial common out-neighborhood class have $(2,3)$ obstructions.

To make the counting contradiction explicit, let $B$ be the set of vertices with a $(2,3)$ obstruction. For every $v\in B$, choose one of the two vertices in its smaller shore and call it $a(v)$. Then $a$ maps $B$ to $B$, and it is injective since equal out-neighborhoods could cause at most one vertex's obstruction. If $B$ is nonempty, the other choice in some smaller shore belongs to $B$ but cannot be in the image of $a$. This contradicts finiteness. Apply the same argument in the reversed digraph to rule out $(3,2)$ obstructions, contradicting the assumption that every vertex is blocked.

The in- and out-neighbors of the splitting vertex are disjoint because the graph is oriented. Thus all new arcs have different endpoints. Regularity and lifting follow from the existing general split-degree and cycle-lifting proofs. [Lean statements](FourRegularSplit.lean)

## Verification

The module imports the checked `SplitLiftsPacking` from the [eleven-vertex bundle](../regular-tournament-eleven-split/README.md). After replaying that bundle in the pinned Lean 4.35.0 environment, compile this module with the replayed outputs and this module's directory on `LEAN_PATH`. Use `--trust=0 -DwarningAsError=true` and replay with `leanchecker FourRegularSplit`.

The Codex GPT-6 older-literature agent developed and formalized the argument. The coordinating agent independently checked the combinatorial count. Original additions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Strict Lean replay](verification.tsv) · [Axiom audit](lean-replay.log)
