# Arc-disjoint directed cycles in regular digraphs

## Original statement

Let $k\ge 0$ be an integer. In a finite nonempty loopless digraph with no parallel arcs, suppose every vertex has indegree and outdegree $k$. Then there exist $\binom{k+1}{2}$ pairwise arc-disjoint directed cycles.

## Source or original work

Noga Alon, Colin McDiarmid and Michael Molloy posed the conjecture and verified it through degree three. Noga Alon gave a lower bound using only minimum outdegree. Vardges Melkonian studied two small degrees with length conditions. The cycle and arc set conventions follow @LAPRAI in Open Math Agents.

## Definitions and assumptions

Opposite arcs are allowed, so a directed cycle may have length two. Each cycle visits distinct vertices before returning to its start. Different cycles may share vertices. Connectivity is unrestricted.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Arc-disjoint directed cycles in regular directed graphs

https://www.openproblemgarden.org/op/arc_disjoint_directed_cycles_in_regular_directed_graphs

Paper 6b280ae6cd5ecce90f91e3ad / 6 / root

SHA-256: 219a8e5aa7e2064095550d0e7fe55e09ea43623469356eb7865b3b8c106405c4

Open Problem Garden 49573, sentence under Conjecture

Conjecture If $ G $ is a $ k $-regular directed graph with no parallel arcs, then $ G $ contains a collection of $ {k+1 \choose 2} $ arc-disjoint directed cycles.
