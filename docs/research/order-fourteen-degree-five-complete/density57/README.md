# The sharp triangle threshold on fourteen vertices

Every balanced oriented graph on fourteen vertices with at least 57 arcs contains a directed triangle. The threshold is sharp. On the residues modulo 14, place all arcs $x\to x+s$ with $s\in\{1,2,3,4\}$. Both degrees equal four, there are 56 arcs, and no loop or opposite arc occurs. Three positive steps sum to an integer from 3 to 12 and cannot close a directed triangle modulo 14.

## Exclusion at 57 arcs

The maximum degree of a balanced oriented graph on fourteen vertices is six. If the graph contains a vertex of degree six, its six incoming and six outgoing neighbors leave one remaining vertex. In the absence of a directed triangle at the degree-six vertex, no arc goes from the outgoing shore to the incoming shore. Count indegrees on the incoming shore, outdegrees on the outgoing shore, and degrees on the two remaining vertices, which count the total number of arcs by balance. The shores each contribute at most 15 internal and six external arcs. Each of the other two vertices contributes at most six, for a total at most $2\cdot(15+6)+12=54$. This is the degree-six shore bound used in the [earlier density proof](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8233489194).

If every degree is at most four, there are at most 56 arcs. In the remaining case there is a degree-five vertex and all degrees are at most five. Label that vertex $0$, its in-neighbors $1,\ldots,5$, and its out-neighbors $6,\ldots,10$. The DIMACS generator requires an oriented graph on these labels and excludes both orientations of a directed triangle on each triple. Cardinality variables record whether at least $k$ incident arcs occur. It forbids cardinality six in both directions and equates the incoming and outgoing threshold variables for $k=1,\ldots,5$. It requires at least 57 arcs in total. All graphs in this case admit the indicated labeling, so UNSAT excludes the remaining case. [Generator](generate.rs) · [Lean certificate record](verification.tsv)

## Degree six with exactly six digons

Removing the six digons leaves 72 arcs. Delete six triangles starting with at least 72, 69, 66, 63, 60, and 57 arcs. At least 54 arcs remain. Delete a cycle of length at most four, using the earlier threshold of 53. Delete three cycles of length at most five starting with at least 50, 45 and 40 arcs, using the earlier threshold of 36. At least 35 arcs remain and yield five more cycles by the earlier packing bound. The total is $6+6+1+3+5=21$. Complementation gives the matching degree-seven case for digraphs whose complements have six digons. [Earlier thresholds and packing bound](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8233489194)

CaDiCaL returned exit 20, and the Lean 4.35.0 Std executable checker accepted the LRAT certificate. The finite result applies to the normalized DIMACS instance. The relabeling and the two exceptional degree cases are justified above. Reproduce this with the same three parameters as the enclosing folder's replay script.

~~~sh
sh replay.sh "$cadical" "$lean" "$fresh_work"
~~~

The Codex GPT-6 older-literature agent developed this finite sharpening and the degree-six schedule. The analytical 61-arc and 53-arc results used in the preceding work are credited there to the Codex GPT-6 main coordinator. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
