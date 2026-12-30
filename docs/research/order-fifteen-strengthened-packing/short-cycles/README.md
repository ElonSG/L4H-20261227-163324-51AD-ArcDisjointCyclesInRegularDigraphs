# Six-cycle length at 36 arcs and the final packing threshold

Every balanced oriented graph on fifteen vertices with at least 36 arcs has a directed cycle of length at most six. An oriented graph has no pair carrying both directions and is loopless.

The maximum common in- and outdegree is at most seven. Maximum degree at most two gives at most 30 arcs. For maximum degrees six and seven, the CNFs with the maximum-degree vertex fixed and with triangles and quadrangles absent are already unsatisfiable, without an arc-count constraint. For each remaining possible maximum degree, three, four and five, the CNF requires at least 36 arcs and forbids simple directed cycles of lengths three through six.

The generator fixes a vertex of maximum degree, its in-neighbors and its out-neighbors, then chooses a lexicographically least orientation up to permutation within the two shores and the nonneighbor set. This preserves some representative because the permutations do not change stipulated incidences or cycle lengths. Every forbidden cycle is written from its smallest vertex. Balance and the maximum degree are checked by the two threshold count sequences at each vertex. CaDiCaL reports UNSAT on five cases, and Lean 4.35.0's Std LRAT executable checker verifies all five. [Finite cases](cases.tsv) · [Certificate results](verification.tsv)

There is an independent exterior check for the possible subcase of directed girth eight. After fixing a shortest cycle, the program checks all 2,097,152 topologically ordered exterior graphs. It tries actual crossing masks for 3,720 of them and 4,142 choices of crossing sizes. All fail at 36 arcs. [Executable](check.rs) · [Observed result](check.log)

In a balanced oriented graph on fifteen vertices, 31 arcs guarantee four cycles by local reconnection. An initial graph with 36 arcs needs a little more care: if the shortest cycle has length at most five, delete it and apply the 31-arc bound. If all cycles have length at least six, the 36-arc graph is covered by the girth-six case, which requires a separate five-cycle-packing check at exactly 36 arcs. At 37 arcs the length-six result already suffices.
