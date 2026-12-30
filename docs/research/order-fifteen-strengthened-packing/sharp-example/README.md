# A 35-arc balanced orientation on fifteen vertices with packing number four

On the residues modulo 15, take all arcs with step one or two and add the directed step-three cycle $(0,3,6,9,12,0)$. The result is balanced and oriented, with 35 arcs and total modular step weight $15+30+15=60$. Every nonempty directed cycle has weight a positive multiple of 15. No more than four cycles can be arc-disjoint.

The following four cycles attain the bound. Each row closes at its first vertex.

| Cycle | Vertices in order |
| ---: | --- |
| 1 | 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12 |
| 2 | 0, 2, 4, 6, 8, 10, 12, 13 |
| 3 | 0, 3, 5, 7, 9, 11, 13, 14 |
| 4 | 1, 3, 6, 9, 12, 14 |

The Lean statement `DirectedPacking.Packing35.packing_maximum` uses the frozen `PacksDirectedCycles` predicate. Its upper bound follows from summing arc weights, and Lean's kernel checks the explicit cycle packing, arc count and balance. [Verification](verification.log)

~~~sh
sh replay.sh "$topic_lean_environment" "$frozen_target" "$fresh_work"
~~~
