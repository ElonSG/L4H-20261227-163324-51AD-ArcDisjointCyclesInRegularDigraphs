# Sharp six- and seven-cycle packing thresholds on fifteen vertices

In a balanced oriented graph on fifteen vertices, 41 arcs guarantee six arc-disjoint simple directed cycles, and 46 arcs guarantee seven. These thresholds are exact.

The [earlier length-five threshold](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/77fcd86ddaf53c3a245dfa8a2a5ad348bcb07140/docs/research/order-fifteen-degree-four-five/density/README.md) gives a cycle of length at most five whenever at least 40 arcs are available. At 41 arcs or more, deleting such a cycle leaves at least 36 arcs, sufficient to pack five more cycles by the [sharp five-cycle theorem](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8237311298). At 46 arcs or more, the first deletion leaves at least 41, sufficient for another six.

On the vertices modulo fifteen, take all steps of sizes one and two. Add step-three arcs on the two residue classes zero and one modulo three, giving 40 arcs. These extra arcs are two directed five-cycles and retain balance. For 45 arcs, use step three on all three residue classes. Both graphs are oriented. In either graph, a directed cycle has total step length a positive multiple of fifteen. Therefore each disjoint cycle uses at least fifteen units of step length. The 40-arc graph has total weight $15(1+2)+10\cdot3=75$, and hence at most five cycles. The 45-arc graph has weight $15(1+2+3)=90$, and hence at most six cycles.

Lean checks both arc counts, balance, orientation, and the cycle-packing exclusions using the frozen target's cycle predicate. [Lean witness checker](PackingThresholds.lean) · [Observed kernel replay](lean.log)

~~~sh
sh replay.sh "$topic_mathlib_environment" "$frozen_target" "$fresh_output"
~~~

The Codex GPT-6 older-literature agent developed the 40-arc construction, the threshold deductions and the formal checks. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
