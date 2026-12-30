# The maximum cycle packing in the even-order circulant examples

Let $d\ge6$ and use vertices modulo $2d$. Put an arc $x\to x+s$ for each $s\in J=\{1,\ldots,d-2,d,d+1\}$. The maximum number of arc-disjoint simple directed cycles is

$$
\binom{d+1}{2}+2.
$$

Assign an arc of shift $s$ the positive weight $s$. Any directed cycle has total shift a positive multiple of $2d$, since its endpoints coincide modulo $2d$. The whole digraph has weight $2d\sum_{s\in J}s$. Thus every packing has at most $\sum_{s\in J}s=\binom{d+1}{2}+2$ cycles.

A decomposition into cycles of weight $2d$ attains the upper bound.

1. Shift $d$ gives the $d$ digons $(i,i+d)$ for $0\le i<d$.
2. Shifts $1,d-2,d+1$ give the $2d$ triangles $(i,i+1,i+d-1)$ for $0\le i<2d$. For each of the three shifts the tails run through every vertex exactly once.
3. Shift $2$ gives two cycles of length $d$, indexed by the parity of the vertex.
4. The remaining shifts are $3,\ldots,d-3$. For a pair $s<d-s$, use the $d$ four-cycles $(i,i+s,i+d,i+d+s)$ for $0\le i<d$. Their two shift-$s$ tails are $i,i+d$ and their two shift-$(d-s)$ tails are $i+s,i+d+s$. Both lists, taken over $i$, cover every vertex exactly once. If $s=d-s$, use the shift-$s$ orbits, each of size four. There are $d/2$ such orbits.

All vertex arithmetic in the lists is modulo $2d$. The digons and triangles have distinct vertices by the bounds on their offsets. The parity classes and shift-$d/2$ classes consist of full simple orbits. In the paired-shift four-cycles the shifts from the first vertex are $0,s,d,d+s$, which are distinct because $0<s<d$. The lists contain every original arc exactly once, and each cycle has weight $2d$.

This family obstructs a reduction that deletes two vertices and preserves all surviving arcs while reducing the degree by one. Its packing bound is two cycles above the conjectured lower bound. The argument treats this particular family among the even orders used by the tournament reductions.

## Formal verification

`DirectedPacking.EvenOrder.even_circulant_packing_maximum` proves the exact maximum in the frozen `PacksDirectedCycles` predicate. Its upper bound uses the total arc weight. Its lower bound constructs the listed cycles in Lean. The separate `even_circulant_full_decomposition` theorem also checks that the cycles cover all original arcs. The development uses the same graph definition as the two-deletion obstruction.

~~~sh
sh replay.sh "$pinned_lake_environment" "$frozen_target" "$fresh_work"
~~~

## Executable check

~~~sh
rustc --edition=2021 -O -D warnings check_even_decomposition.rs -o check_even_decomposition
./check_even_decomposition
~~~

The executable constructs the graphs and verifies all arc and cycle weights, simplicity, disjointness, full edge coverage and the packing size at every degree from 6 through 128. The proof above covers all $d\ge6$.

The Codex GPT-6 older-literature agent derived the exact value, formalized both bounds, and constructed and checked the decomposition. Original additions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Cyclic packing example in Alon–McDiarmid–Molloy](https://web.math.princeton.edu/~nalon/PDFS/cycles6.pdf#page=2)
