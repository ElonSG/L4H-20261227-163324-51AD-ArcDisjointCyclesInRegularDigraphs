# Short cycles in balanced oriented graphs of maximum degree five

Let a balanced oriented graph have $n\ge11$ vertices, $m>0$ arcs and maximum common in- and outdegree at most five. If its shortest directed cycle has length $g$, then
$$
3m+17g\le20n.
$$
This yields the conjectured fifteen-cycle packing for five-regular digraphs in each of the ranges in the table below. The proof deletes cycles while keeping the vertex set fixed.

## Crossing bounds

Let $C$ be a shortest directed cycle. It is chordless. Let $p=n-g$ be its number of exterior vertices and let $h$ be the number of arcs induced by those vertices. The crossing arcs in the two directions have a common count $c$ by balance. At each exterior vertex $v$, let $a(v)$ count arcs from $C$ to $v$, $b(v)$ count arcs from $v$ to $C$, and $d(v)$ be its common degree. Then $a(v),b(v)\le d(v)\le5$.

For $g=3$, the bound follows from $m\le5n$ and $n\ge11$. Assume $g\ge4$. If an exterior vertex has a crossing in each direction, each crossing pair from a point $x$ of $C$ to $v$ and from $v$ to a point $y$ of $C$ has positive forward distance from $x$ to $y$ at most two. Equal endpoints give a digon, and a larger distance would give a cycle shorter than $g$. The two crossing sets therefore have sizes at most two each. Both cannot have size two, since the two possible successors at distances one and two from different vertices of $C$ give different sets. It follows that $a(v)=0$, $b(v)=0$, or $a(v)+b(v)\le3$.

For an exterior arc $u\to v$, suppose both $a(u)$ and $b(v)$ are positive. The path through $u,v$ from any of its incoming crossing endpoints on $C$ to any of its outgoing crossing endpoints on $C$ has length three. Equal endpoints would give a triangle. Therefore each forward distance is in $\{1,2,3\}$. Each crossing set has size at most three. If one has size three and the other contains two vertices, two distinct sets of consecutive triples of successors or predecessors of cycle vertices would agree. For $g\ge4$ these triples are distinct. Thus $a(u)+b(v)\le4$.

## Weighting exterior arcs

On crossing counts zero through five define
$$
w=(3,1,0,-1,-3,-3).
$$
Each exterior arc $u\to v$ receives the nonnegative weight $w(a(u))+w(b(v))$. If a crossing count is zero, its weight three covers the other term. For positive crossing counts the sum of the counts is at most four, which gives a nonnegative weight by the displayed values.

Counting these weights by vertices gives
$$
0\le\sum_{v\;\text{outside }C}
\bigl(w(a(v))(d(v)-b(v))+w(b(v))(d(v)-a(v))\bigr).
$$
Each summand is at most $30-9(a(v)+b(v))$. For one-sided crossings with positive count $t$, the bound follows from
$w(t)d+3(d-t)\le5(w(t)+3)-3t\le30-9t$.
The zero-crossing case gives $6d\le30$. The only mixed types, up to reversal, are $(1,1)$ and $(1,2)$. Their bounds follow from $2(d-1)\le8\le12$ and $d-2\le3$, respectively. Summation now gives $9\cdot2c\le30p$.

The exterior's total outdegree is $h+c\le5p$. Therefore $3m=3(g+h+2c)\le3g+20p=20n-17g$. After deleting $C$, the residual arc count $m'$ satisfies $17m'\ge20m-20n$. [Lean weight and arc inequalities](FiveDensity.lean)

## Five-regular digraphs with more digons

Remove all $b$ digons, so the balanced orientation starts with $5n-2b$ arcs and maximum degree five. For $5\le b\le10$, delete $11-b$ shortest cycles. Each deletion leaves arc count at least $\lceil(20m-20n)/17\rceil$, which is nondecreasing as a function of the previous count $m$. After the planned deletions the lower bound is at least $2n+1$ in the ranges below. These deletions can all be carried out. If any lower bound were nonpositive, its successor would still be nonpositive for $n\ge11$, contradicting the positive final bound.

| Digons | Sufficient order |
| ---: | ---: |
| 5 | $n\ge97$ |
| 6 | $n\ge27$ |
| 7 | $n\ge17$ |
| 8 through 14 | $n\ge16$ |

For eleven through fourteen digons the initial count is already at least $2n+1$ in the stated range. Every balanced oriented graph with at least $2n+1$ arcs has four arc-disjoint cycles by the [local reconnection argument](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b17935b1286b59f13bebdfaf8e8bec51ccadc157/docs/research/order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition). Together with the digons and the deleted cycles, this gives at least fifteen. At least fifteen digons suffice directly. Orders through fifteen already follow from the earlier finite results. The usual loopless complement identity transfers these packing bounds to their complement families.

The Codex GPT-6 older-literature agent developed this exterior-arc weighting and the resulting deletion schedules. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
