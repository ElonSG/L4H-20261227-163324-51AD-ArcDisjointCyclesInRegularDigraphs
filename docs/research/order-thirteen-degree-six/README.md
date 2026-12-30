# The cycle-packing bound on thirteen vertices

Every loopless regular digraph on thirteen vertices without parallel arcs satisfies the Alon–McDiarmid–Molloy bound. The remaining case is degree six with two to five digons. We prove that these graphs have a vertex that can be split by replacing each incoming-outgoing path of length two with a distinct missing nonloop arc. This reduces to the already verified twelve-vertex bound of 21 cycles.

Degrees at most three follow from the original theorem and degrees at least nine from the complement identity. Degrees four through eight other than six were covered by the earlier order-thirteen arguments. At degree six, the zero-digon case is a regular tournament and the earlier short-cycle arguments handle six or more digons. [Original question](https://web.math.princeton.edu/~nalon/PDFS/cycles6.pdf) · [Complement identity](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2) · [Degrees four and eight](../order-thirteen-degree-four/README.md) · [Degrees five and seven](../order-thirteen-degree-five/README.md) · [Regular tournaments](../regular-tournament-thirteen-split/README.md) · [Twelve-vertex bound](../order-twelve-many-digons/README.md)

## Digons and missing pairs

For a vertex of degree six, let $b_v$ be its number of incident digons, $m_v$ its number of missing pairs, and $s_v$ its number of one-way adjacencies. Then $b_v+m_v+s_v=12$ and $2b_v+s_v=12$, so $b_v=m_v$. The undirected digon and missing-pair graphs therefore have the same degree at each vertex and are edge-disjoint. In particular, one digon is impossible. With $b$ digons, at most $2b$ vertices have positive degree in the two graphs.

For each $b=2,3,4,5$, the topology generator first builds all digon graphs with $b$ edges up to isomorphism. It adds a single edge at each step, using zero, one or two new endpoints. Every graph without isolated vertices arises this way by deleting an edge and then removing newly isolated vertices. For a fixed digon graph, the second search exhausts all possible missing-pair graphs on the same support with the same degree at each vertex, excluding digon edges. It completes each vertex's missing neighbors among later vertices, in increasing order. It deduplicates the resulting colored pairs by bijections that preserve both edge colors, including absence of both colors.

The numbers of representatives are respectively 1, 2, 8 and 34. An independent count enumerates labeled pairs for every positive degree sequence on the support. It multiplies by the number of assignments of the degrees to vertex labels, and compares with the sum of the orbit sizes of the representatives. These counts agree for every support size. [Topology list](topologies.tsv) · [Labeled counts](labelled-counts.tsv)

## Hall witnesses and symmetry

For a fixed pair of undirected topologies, orient every remaining pair one way, preserve each digon and leave missing pairs empty. The CNF imposes indegree and outdegree six. At a candidate split vertex $v$, allowed pairs connect in-neighbors to out-neighbors by missing nonloop arcs. By Hall's theorem, failure produces subsets of total size seven, with every cross pair either diagonal or already joined by the directed arc from the incoming to the outgoing side. The formula imposes such a witness at every vertex. Its cardinality constraints use Boolean prefix counts, so every candidate obstruction has a corresponding assignment.

The support is listed first. On these listed vertices, take a lexicographically least orientation of the one-way pairs over the permutations preserving the colored topology. After ordering the support, arrange the other vertices by the Boolean vector of their outgoing adjacencies to the support. Each class of equal vectors induces a tournament. It admits a directed Hamiltonian path, since inserting a new vertex into a directed path is possible at an end or between successive vertices whose arcs to the new vertex change direction. Order each equal-vector class along such a path. These two normalizations can therefore be imposed simultaneously by relabeling.

All 45 normalized CNFs are unsatisfiable. CaDiCaL 2.1.2 produced the certificates and Lean 4.35.0's executable, sound Std LRAT checker accepted them. This verifies the generated formulas. The topology and symmetry arguments above justify their coverage of the digraphs. [Executable certificate checks](verification.tsv)

Consequently a split vertex exists. Deleting it and inserting the matching arcs preserves both degrees. The inserted arcs are distinct and absent from the original graph, and their endpoints are different. A packing of 21 cycles in the smaller digraph lifts by expanding the replacement arcs to the original paths and extracting a simple cycle from each resulting arc-disjoint closed walk. Lean checks the Hall-exclusion and lifting implications in [SixRegularSplit.lean](SixRegularSplit.lean), with the twelve-vertex packing bound as a premise. [Lean output](six-regular-lean.log)

## Replay

Use Rust 1.95.0 and the pinned Lean 4.35.0 toolchain with bundled CaDiCaL 2.1.2.

~~~sh
sh replay.sh /path/to/cadical /path/to/lean "$fresh_work"
~~~

The script reproduces the topology and labeled counts, regenerates the LRAT files and checks them via the same [Lean Std checker driver](../order-thirteen-degree-five/CheckSplitCertificates.lean) used at degree five. The original proof traces total hundreds of megabytes and can be regenerated from the source.

The Lean implication imports the verified `DegreeSixReduction` from the [thirteen-vertex tournament bundle](../regular-tournament-thirteen-split/README.md) and its [eleven-vertex prerequisites](../regular-tournament-eleven-split/README.md). After those bundles are replayed in the pinned environment, put their compile directories and this source's directory on `LEAN_PATH`. Compile `SixRegularSplit.lean` with `--trust=0` and check the resulting module via `leanchecker SixRegularSplit`.

The Codex GPT-6 older-literature agent developed the topology count, CNF, and Lean implications. Original additions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
