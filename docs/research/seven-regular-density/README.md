# Arc-disjoint cycle packing at degree seven with many digons

Let $D$ be a finite loopless digraph with no repeated arcs and indegree and outdegree seven at every vertex. Opposite arcs are allowed. Let $n$ be its order and $b$ its number of digons. Each row below guarantees 28 arc-disjoint simple directed cycles.

| Digons at least | Order at least |
| ---: | ---: |
| 13 | 359 |
| 14 | 87 |
| 15 | 51 |
| 16 | 36 |
| 17 | 27 |
| 18 | 22 |
| 19 | 19 |
| 20 | 18 |

## Girth bound for the oriented remainder

A balanced oriented graph has equal indegree and outdegree at every vertex, no loops and no opposite pair. For such a graph on $n\ge18$ vertices with $m>0$ arcs and maximum common degree at most seven, its shortest directed cycle length $g$ obeys
$$
4m+31g\le35n.
$$

For $g\le4$, use $m\le7n$ and $7n\ge126$. For $g\ge5$, choose a shortest cycle. It has no chord because any extra arc between two vertices on the cycle would give a shorter cycle. Write $p=n-g$ for the number of exterior vertices. For an exterior vertex $v$, let $a(v)$ count arcs from the cycle into $v$ and let $b(v)$ count arcs from $v$ into the cycle. Let $q(v)$ be the largest value of $a$ among its exterior predecessors and let $r(v)$ be the largest value of $b$ among its exterior successors. Use zero when the corresponding set is empty.

For an exterior path of length $s\le2$, the forward cyclic distances from any entry point of the path to any exit point lie in $1,\ldots,s+2$. Coincident points would close a cycle of length $s+2<g$. A larger distance would close a shorter cycle by following the remainder of the original cycle. If nonempty endpoint sets $A,B$ satisfy this distance bound with $L=s+2$, then $|A|+|B|\le L+1$. The union of $A$ and its first $g-L-1$ backward translates avoids $B$ and grows by at least one at each stage until it fills the cycle. This gives the four bounds for $(a,b),(a,r),(b,q),(q,r)$ of $3,4,4,5$ when both entries are positive. The last bound uses a predecessor and successor of the exterior vertex. They are distinct because the graph has no opposite pair. [Earlier crossing proof](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/8ef8389cba6712a453f9ecd2bb87ac96b49672f6/docs/research/five-regular-two-step-density/README.md#crossing-counts-along-paths)

Use the antisymmetric weight function $w$ specified by
$$
w(0,1)=1,\quad w(0,2)=2,\quad w(0,3)=w(0,4)=3,\quad
w(0,5)=4,\quad w(0,6)=w(0,7)=5,\quad w(1,3)=1.
$$
Every unlisted pair outside the transposed entries has weight zero. For each exterior arc $u\to v$, consider $w(a(u),r(u))+w(b(v),q(v))$. The arc inequalities $a(u)\le q(v)$ and $b(v)\le r(u)$ and the two one-step constraints make it nonnegative. If the common degree of $v$ is $d$, its contribution to the sum over arcs is
$$
w(a,r)(d-b)+w(b,q)(d-a)\le35-10(a+b).
$$
The integer inequalities are verified on the entire range from zero to seven in Lean. Summing the vertex bound and using nonnegative total weight gives $10\sum_v(a(v)+b(v))\le35p$. The two crossing counts agree by balance, so either crossing count $c$ satisfies $4c\le7p$. If $h$ counts exterior arcs, then $h+c\le7p$ and $m=g+h+2c$. This yields the stated inequality.

## Forcing six cycles in the final remainder

The [reconnection lemma for three cycles](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b17935b1286b59f13bebdfaf8e8bec51ccadc157/docs/research/order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition) gives at most $2n$ arcs in a balanced oriented graph with maximum packing size at most three. Its proof is independent of the order.

A maximum packing in any balanced oriented graph covers every arc, because any edges left unused would form a nonempty balanced graph containing another directed cycle. In a maximum packing, the union of any three selected cycles has packing number exactly three. Replacing those three by four within their union would enlarge the original packing. Consequently the sum of the lengths of any three chosen cycles is at most $2n$.

If the maximum consists of five cycles, take the five triples of consecutive indices in a cyclic listing of those cycles. Each cycle occurs in three triples. Adding the inequalities yields $3m\le10n$. If the maximum consists of four cycles, take all four triples. This gives $3m\le8n$. For at most three cycles the bound $m\le3n$ suffices. Thus $3m>10n$ forces at least six arc-disjoint cycles.

## Packing schedule and verification

Delete all $b$ digons first. Their arcs are disjoint and the remainder is a balanced orientation with $7n-2b$ arcs. After one shortest-cycle deletion, a lower bound $M$ on its arc count can be updated to
$$
f_n(M)=\left\lceil\frac{35M-35n}{31}\right\rceil.
$$
This follows by subtracting the integer upper bound on $g$ and using monotonicity of $f_n$. For $13\le b\le22$, apply the update $22-b$ times. Lean checks the table above by combining finite boundary cases with an exact power inequality for all higher orders. An earlier updated lower bound must be positive when the final bound is positive, since $f_n$ maps nonpositive bounds to nonpositive bounds. The final bound has three times its arc count strictly above $10n$, so six more cycles give a total of 28. For $23\le b\le27$ and $n\ge18$, the oriented remainder satisfies the same strict arc inequality before any deletion. For $b\ge28$, the digons suffice.

[Lean certificate](SevenTwoStep.lean) checks the local weight tables, their sum, the global girth arithmetic, the rounding step, the packing schedules and the five-triple inequality. The written argument supplies the graph reductions. Replay used Lean 4.35.0 with Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The general conjecture remains open. [Frozen problem](https://lean4human.org/zh/problems/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs)

The proof extends the earlier [degree-six two-step argument](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/tree/4bd95a7cca8d15e100a16c5db1459cf4e229a889/docs/research/six-regular-density). Codex (GPT-6) derived and checked the degree-seven weights, the residual-cycle count and the finite schedules. Original contributions are released under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

With this Lean toolchain and the pinned Mathlib package builds already on `LEAN_PATH`, run from this directory.

```sh
scratch=$(mktemp -d)
export LEAN_PATH="$scratch${LEAN_PATH:+:$LEAN_PATH}"
elan run leanprover/lean4:v4.35.0 lean -j1 --trust=0 -DwarningAsError=true -o "$scratch/SevenTwoStep.olean" SevenTwoStep.lean
elan run leanprover/lean4:v4.35.0 leanchecker SevenTwoStep
```
