# Cycle-packing bounds on thirteen vertices

Every loopless 4-regular digraph on thirteen vertices without parallel arcs has ten arc-disjoint simple directed cycles. The loopless complement transfers the result to 36 cycles in every 8-regular digraph on thirteen vertices.

The same bounds give fifteen cycles at degree five when there are at least four digons and 21 cycles at degree six when there are at least nine digons.

## Short cycles in balanced oriented graphs

A graph is balanced if every vertex has equal incoming and outgoing degrees. At this order, at least 40 arcs force a directed cycle of length at most four, and at least 31 arcs force one of length at most five.

To verify the thresholds, fix a labeled shortest cycle $C$ of length $g$. It has no chord. An outside path of length $\ell$ from $x$ to $y$ with $\ell+2<g$ constrains every entering cycle vertex at $x$ and leaving cycle vertex at $y$ to have positive forward distance at most $\ell+2$ along $C$. Otherwise the crossing path and the return segment give a shorter cycle. A mask calculation bounds the combined sizes of the two crossing sets by $\ell+3$ when both sets are nonempty. In particular, a mixed outside vertex has at most three crossing arcs. Its incoming-minus-outgoing crossing count equals its outgoing-minus-incoming degree in the outside graph. The choices of crossing sizes therefore consist of the one-direction solution and, when the absolute difference is at most one, the pair with one added on both sides.

For $g=5$, the eight outside vertices either are acyclic or have a chordless shortest cycle of length five, six, seven or eight. The acyclic case uses all $2^{28}$ forward arc sets in a topological ordering. To list the cyclic cases, fix the shortest outside cycle and freely orient or omit each pair not internal to it. This gives respectively $3^{18}$, $3^{13}$, $3^7$ and one possibility. The replay removes outside graphs with shorter closed walks and checks the crossing sizes, the exact crossing sets, and balance at each cycle vertex. No realization at 40 or more arcs has girth five.

For $g=6$, the seven outside vertices are acyclic or have a shortest cycle of length six or seven. The replay examines all $2^{21}$ acyclic forward arc sets, $3^6$ assignments to the pairs adjoining a chordless outside six-cycle, and the bare outside seven-cycle. At girth seven and eight, the outside graph is acyclic and the replay examines all $2^{15}$ and $2^{10}$ forward arc sets respectively. In these three girths the exact crossing checks exclude 31 or more arcs. From girth nine on, the number of outside vertices is $p=13-g\le4$. A mixed outside vertex has at most three crossing arcs, and a vertex with only one crossing direction has at most $p-1$ by balance. Thus the total is at most $g+3p+\binom p2\le27$.

The 40-arc threshold is sharp. On thirteen vertices take all cyclic increments one, two and three, giving 39 arcs and balanced degree three. Any closed directed cycle has increment sum a positive multiple of thirteen. Four or fewer increments have sum at most twelve, and the increments $(3,3,3,3,1)$ give a length-five cycle.

## Packing and degree four

The local reconnection argument for a maximum cycle decomposition gives three cycles at 20 arcs and four at 27 arcs on thirteen vertices. With just two cycles, the number of degree-two vertices cannot exceed the number of degree-one vertices, giving at most $\lfloor3\cdot13/2\rfloor=19$ arcs. With just three, degree-three vertices are no more numerous than degree-one vertices, giving at most 26 arcs. Hence 32 arcs give five cycles by deleting one cycle of length at most five. [Earlier local reconnection argument](../order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition)

At least 36 arcs give six cycles. A cycle of length at most four leaves at least 32 arcs. Girth at least six allows fewer than 31 arcs, by the earlier bounds. For girth five the executable enumerates all crossing sets at 36 or more arcs and checks an arc decomposition with at least six cycles in each of 2,220 labeled realizations. The search repeatedly chooses its first remaining arc and tries the simple cycles through it. Every full decomposition uses that arc, and completing a chosen cycle leaves a balanced residual graph. Branches with fewer than five arcs available per required cycle can be discarded because girth is five.

The finite enumeration keeps every cyclic outside assignment without a short closed walk. It skips a proposed arc exactly when the current outside graph has a path of length at most three from its head to its tail. Such an arc closes a cycle of length at most four. A possible valid final graph cannot pass through a prefix with such a cycle. The acyclic outside search visits all $2^{28}$ forward arc sets by Gray code. The zero arc set has no chance of reaching 36 total arcs, as each of the eight outside vertices then has at most two crossing arcs. The two independent search orders at thresholds 35 and 36 recovered the same 2,220 actual realizations and the same six-cycle guarantee.

If there are $b$ digons, removing them leaves $52-2b$ arcs.

| $b$ | Initial residual arcs | Short cycles deleted | Remaining arcs | Further cycles required |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 52 | 4 | 36 | 6 |
| 1 | 50 | 3 | 38 | 6 |
| 2 | 48 | 3 | 36 | 5 |
| 3 | 46 | 2 | 38 | 5 |
| 4 | 44 | 1 | 40 | 5 |
| 5–9 | 42–34 | 0 | 42–34 | At most 5 |

Each short cycle in the table has length at most four. The last deletion in each row starts at 40 or more arcs. If $b\ge10$ the digons suffice. In particular the increment set $\{1,2,3,4\}$ modulo thirteen gives an oriented 4-regular graph without a triangle, and the zero-digon argument applies to it.

## Degree five with at least four digons

With $b$ digons the residual arc count is $65-2b$. For $4\le b\le9$, delete $9-b$ cycles of length at most four. When at least one deletion is needed, the last starts with at least $33+2b\ge41$ arcs. At least $29+2b\ge37$ arcs remain and give six further cycles. For $10\le b\le14$ the residual arc count is at least 37, giving six cycles and hence at least the required $15-b$. With at least fifteen digons use the digons.

## Degree six with at least nine digons

With $b$ digons the residual arc count is $78-2b$. For $9\le b\le15$, delete $15-b$ cycles of length at most four. When at least one deletion is required, the last starts with at least $22+2b\ge40$ arcs. The remainder has at least $18+2b\ge36$ arcs and gives six further cycles. For $16\le b\le20$ the residual arc count is at least 38 and gives six cycles. With at least 21 digons use the digons. The case of zero digons is the regular tournament case already proved via the degree-six split. [Thirteen-vertex tournament bound](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8229180508)

## Verification

~~~sh
sh replay.sh "$fresh_work"
~~~

The Codex GPT-6 older-literature agent developed these counts and deletion arguments. Original additions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Observed replay exits](verification.tsv) · [Complement identity](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2)
