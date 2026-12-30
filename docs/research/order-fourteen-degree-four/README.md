# The degree-four and degree-nine bounds on fourteen vertices

Every loopless 4-regular digraph on fourteen vertices without parallel arcs has ten arc-disjoint simple directed cycles. The loopless complement gives 45 cycles at degree nine. [Complement identity](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2)

## Few digons

Call a vertex ordinary when it is incident with no digon. In a loopless four-regular digraph with $n$ vertices, let $r$ count the vertices that are not ordinary. If $3r<n$, an ordinary vertex admits a matching that pairs its in-neighbors to its out-neighbors by missing arcs. Its two neighborhoods do not intersect, so the associated split is loopless.

Suppose no ordinary vertex admits the matching. Each ordinary vertex then has a Hall obstruction of shore sizes $(2,3)$ or $(3,2)$. For a $(2,3)$ obstruction, the two vertices of its incoming shore have identical out-neighborhood $Z=T\cup\{v\}$. Each of these two vertices is either nonordinary or itself has a $(2,3)$ obstruction. Indeed, if one is ordinary, it cannot have a $(3,2)$ obstruction, because then its out-neighborhood twin would supply an extra incoming arc to a vertex in that obstruction's outgoing shore. The twin is not in its incoming shore because that would give a loop.

Two different ordinary blocked vertices cannot share the same $Z$, as each would point to the other. Consequently, assigning two such witnesses to each ordinary $(2,3)$-blocked vertex gives an injection from twice their set into their own set together with the $r$ nonordinary vertices. There are at most $r$ ordinarily blocked vertices of this type. Reversing directions gives the same upper bound for $(3,2)$. This would give $n-r\le2r$, a contradiction.

On fourteen vertices, at most two digons give $r\le4$, so some ordinary vertex splits. The thirteen-vertex four-regular bound supplies ten cycles and the verified lifting lemma carries them back. [Lean reduction](SparseDigons.lean) · [Thirteen-vertex result](../order-thirteen-degree-six/README.md)

## A short cycle at 34 arcs

In a balanced oriented graph on fourteen vertices with at least 34 arcs, fix a shortest directed cycle of length $g$. It has no chord. If $g=8$ or $9$, the vertices outside it induce an acyclic graph. Label them in topological order, giving $2^{15}$ or $2^{10}$ possible forward arc sets, respectively.

At any outside vertex $u$, the difference between the numbers of arcs entering from and leaving to the cycle is the outside outdegree minus outside indegree of $u$. If there are both incoming and outgoing crossing arcs, then their combined number is at most three. More generally, an outside path of length $\ell$ from $u$ to $v$ with $\ell+2<g$ restricts the sets of cycle vertices entering $u$ and leaving $v$. Any selected pair must have positive forward distance at most $\ell+2$ on the fixed cycle, as otherwise the path and the return segment close a shorter cycle. When both sets are nonempty, the mask calculation verifies that their combined size is at most $\ell+3$. The program checks all crossing size choices consistent with these necessary restrictions and with the degree differences.

The maximum size upper bounds from this computation are 33 arcs at girth eight and 29 at girth nine. For girth at least ten let $p=14-g\le4$. A vertex with crossings in both directions has at most three. A vertex with crossings in only one direction has at most $p-1\le3$ by balance. The total is at most $g+3p+\binom p2\le28$. Therefore at least 34 arcs force a cycle of length at most seven. [Enumeration](check_girth_bound.rs) · [Observed output](check-girth-bound.log)

## Three or more digons

In a balanced oriented graph on fourteen vertices, at least 29 arcs give four cycles. The local reconnection argument proves that in a maximum decomposition with three cycles the number of vertices appearing in all three is at most the number appearing in exactly one. Thus its arc count is at most twice the number of vertices, or 28. A decomposition with at most two cycles also has at most 28 arcs. [Local reconnection argument](../order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition)

After removing the $b$ digons, $56-2b$ arcs remain. For $b=3$ remove three successive cycles of length at most seven. Each deletion starts at 36 arcs or more, leaving at least 29 arcs and hence four more cycles. For $b=4$ remove two such cycles, leaving at least 34 arcs. For $b=5$ remove one, leaving at least 39 arcs. In each case adding the digons gives ten cycles. For $6\le b\le9$, at least 38 arcs remain and four further cycles suffice. At least ten digons suffice directly.

## Verification

Lean 4.35.0 compiled the Hall counting argument and splitting reduction, and `leanchecker` replayed both modules. The fixed thirteen-vertex packing bound is a premise to the reduction. The short-girth check runs in Rust and supplies the arc bounds used in the written proof.

The modules use the earlier [eleven-vertex split bundle](../regular-tournament-eleven-split/README.md). Compile the updated [FourRegularSplit.lean](../four-regular-oriented-split/FourRegularSplit.lean) and [SparseDigons.lean](SparseDigons.lean) in that pinned environment with the earlier modules on LEAN_PATH. Use `--trust=0 -DwarningAsError=true` and then replay each module with `leanchecker`. To rerun the finite check, compile `check_girth_bound.rs` with Rust 1.95.0 using `rustc --edition=2021 -O -D warnings`, then run the executable.

The Codex GPT-6 older-literature agent developed and checked these arguments. Original additions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Lean replay](lean-replay.log) · [Verification record](verification.tsv)
