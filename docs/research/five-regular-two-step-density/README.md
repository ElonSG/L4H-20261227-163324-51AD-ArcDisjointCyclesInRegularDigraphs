# A two-step shortest-cycle bound and a finite reduction through order 75

In a balanced oriented graph on $n\ge15$ vertices with maximum common degree at most five and $m>0$ arcs, the shortest directed cycle of length $g$ satisfies
$$
236m+1319g\le1555n.
$$
The fifteen-cycle conjecture for five-regular digraphs therefore reduces to orders at most 75. This improves the [earlier finite reduction through order 96](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8236170056).

## Crossing counts along paths

Let $C$ be a shortest cycle and write $p=n-g$ for its exterior order. The case $g\le4$ follows from $m\le5n$ and $n\ge15$. For the rest assume $g\ge5$. At an exterior vertex $v$, define $a(v)$ as its count of incoming arcs from $C$ and $b(v)$ as its count of outgoing arcs to $C$. They are bounded by its common degree $d(v)\le5$. Let $q(v)$ be the largest $a(u)$ among exterior predecessors $u\to v$, and let $r(v)$ be the largest $b(w)$ among exterior successors $v\to w$, with empty maxima equal to zero.

Any exterior path of length $\ell\in\{0,1,2\}$ from $u$ to $w$ requires that a crossing endpoint entering $u$ and one leaving $w$ have positive forward distance at most $\ell+2$ on $C$. Equal endpoints would close a cycle of length $\ell+2<g$. A larger distance would close a cycle of length less than $g$ using the remaining path on $C$. The two crossing-endpoint sets are disjoint.

In a cycle of length $g$, let $A,B$ be nonempty disjoint vertex sets such that all forward distances from $A$ to $B$ are at most $L<g$. Then $|A|+|B|\le L+1$. The union of the intervals $\{a,a-1,\ldots,a-(g-L-1)\}$ for $a\in A$ is disjoint from $B$. Its size is at least $\min(g,|A|+g-L-1)$ because each step of adjoining the backward translate by one adds a vertex until the entire cyclic set is present. Since $B$ is nonempty, summing these bounds gives the claim.

Use this observation with $L=2,3,4$. At each exterior vertex the pairs
$$
(a,b),\quad(a,r),\quad(b,q),\quad(q,r)
$$
have sum at most $3,4,4,5$ respectively whenever both entries are positive. The last pair comes from a predecessor attaining $q$ and a successor attaining $r$. These vertices are distinct, since the exterior is oriented and therefore has no digons.

## Exterior weights

Define the antisymmetric weight table $w$ on pairs of counts by the four positive entries
$$
w(0,3)=13,\quad w(0,4)=28,\quad w(0,5)=43,\quad w(1,3)=7,
$$
their negatives in the transposed positions, and zero elsewhere. An exterior arc $u\to v$ receives weight $w(a(u),r(u))+w(b(v),q(v))$. Here $a(u)\le q(v)$ and $b(v)\le r(u)$. On pairs satisfying the one-step bounds these inequalities make the sum nonnegative. For example, the largest negative summand is $-43$, from a crossing count of five and a second argument of zero. Then the opposing crossing count is zero, and its second argument must be five, giving $+43$.

Count the weights by their incident vertices. The contribution at a vertex with data $a,b,q,r,d$ is
$$
w(a,r)(d-b)+w(b,q)(d-a).
$$
For the stated count and degree constraints it is at most $375-118(a+b)$. For the potentially tight case $a=4,b=0,q=5,r=0,d=5$, the left side is $-28\cdot5+43=-97$, and the right side is also $-97$. Lean exhaustively checks the nonnegative edge weights and the vertex inequality on counts zero through five. Summing gives $118\sum_v(a(v)+b(v))\le375p$. [Lean verification](TwoStepDensity.lean)

The crossing count in each direction is the same, say $c$. The number $h$ of exterior arcs satisfies $h+c\le5p$. The cycle has no chord, so $m=g+h+2c$. These imply
$$
236m\le236g+1180p+375p=1555n-1319g.
$$

## Deletions with five digons

Remove the five digons, leaving $5n-10$ arcs. Each shortest-cycle deletion then leaves at least $\lceil(1555m-1555n)/1319\rceil$ from the previous count $m$. The lower bound remains nondecreasing in the previous count. For every $n\ge76$, six applications leave at least $2n+1$ arcs. Lean checks the interval from 76 through 83 directly and proves the inequality for all larger values by bounding the roundings below by zero. Positivity at the last stage gives positivity at each prior stage, since applying the lower-bound recurrence to a nonpositive count keeps it nonpositive.

At least $2n+1$ arcs supply four cycles by the [reconnection lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b17935b1286b59f13bebdfaf8e8bec51ccadc157/docs/research/order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition). With the six deletions and five digons this gives fifteen cycles. The previous density argument handles six or more digons at these orders. When there are at most four digons, $n\ge76>18\cdot4$ gives a split and the existing lifting theorem applies at the preceding order. Ordinary induction now reduces the full degree-five result to orders through 75.

The Codex GPT-6 older-literature agent developed the two-step crossing certificate and checked the arithmetic of the improved range. Original additions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
