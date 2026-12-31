# A two-step girth bound for balanced digraphs of maximum degree six

Let $G$ be a balanced oriented graph on $n\ge17$ vertices with $m>0$ arcs, maximum common degree at most six, and directed girth $g$. Then
$$
38m+253g\le291n.
$$
Here oriented means loopless with at most one arc on each unordered pair.

This gives the twenty-one-cycle bound for loopless six-regular digraphs with sufficiently many digons in the following ranges.

| Order at least | Digons at least |
| ---: | ---: |
| 85 | 9 |
| 39 | 10 |
| 26 | 11 |
| 20 | 12 |
| 17 | 13 |

The [frozen conjecture](https://lean4human.org/zh/problems/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs) asks for the packing at every regular degree and every admissible digon count.

## The two-step crossing count

Take a shortest cycle and let $p=n-g$ be the number of exterior vertices. If $g\le4$, the conclusion follows from $m\le6n$ and $n\ge17$. For $g\ge5$, define $a(v),b(v)$ as the numbers of arcs entering and leaving an exterior vertex $v$ from or to the cycle. Let $q(v)$ be the largest incoming crossing count $a(u)$ among exterior predecessors and $r(v)$ the largest outgoing crossing count $b(w)$ among exterior successors, with zero for an empty maximum. These four counts and the exterior vertex degree $d(v)$ are between zero and six.

The [shortest-cycle crossing argument](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/8ef8389cba6712a453f9ecd2bb87ac96b49672f6/docs/research/five-regular-two-step-density/README.md#crossing-counts-along-paths) bounds the sums of $(a,b),(a,r),(b,q),(q,r)$ by $3,4,4,5$ respectively whenever both entries are positive. Indeed, for an exterior path of length $s\le2$, all forward cyclic distances between an entry point and an exit point belong to $\{1,\ldots,s+2\}$. The two sets of endpoints have total size at most $s+3$. The two-step path for the last pair uses an exterior predecessor and successor, which are distinct because $G$ is oriented.

Define an antisymmetric weight $w$ by the following entries, their negatives at transposed positions, and zero elsewhere.
$$
w(0,2)=6,\quad w(0,3)=13,\quad
w(0,4)=20,\quad w(0,5)=w(0,6)=34,\quad w(1,3)=6.
$$
An exterior arc $u\to v$ receives weight $w(a(u),r(u))+w(b(v),q(v))$. This is nonnegative by the crossing conditions for arcs and the inequalities $a(u)\le q(v)$ and $b(v)\le r(u)$. In the sum of weights the contribution at a vertex of common degree $d$ equals
$$
w(a,r)(d-b)+w(b,q)(d-a).
$$
For the stated count constraints this is at most $252-76(a+b)$. Both finite weight inequalities are checked in Lean. Summing gives $76\sum(a+b)\le252p$. Balance gives equal crossings in the two directions and therefore $38c\le63p$, where $c$ is the crossing count in either direction.

If $h$ is the number of exterior arcs, $h+c\le6p$ by the degree cap. The shortest cycle is chordless, so $m=g+h+2c$. The two bounds give $38m\le38g+(6\cdot38+63)p=291n-253g$, as claimed.

## Packing with many digons

Remove the $b$ digons of a six-regular digraph and use the girth bound repeatedly on the balanced oriented remainder. If an arc lower bound before a deletion is $M$, the next lower bound can be taken as $f_n(M)=\lceil(291M-291n)/253\rceil$. This follows by subtracting the integer upper bound on the shortest length, and $f_n$ is nondecreasing. Starting with $6n-2b$ arcs, Lean checks that $17-b$ such deletions leave at least $2n+1$ arcs at the five boundary pairs in the table. All preceding lower bounds are positive, since applying $f_n$ to a nonpositive bound cannot give a positive one. The [reconnection lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b17935b1286b59f13bebdfaf8e8bec51ccadc157/docs/research/order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition) supplies four additional cycles. Counting the digons gives $b+(17-b)+4=21$.

For each increase from $b$ to $b+1$ up to 17, there is one fewer deletion to make. The first bound at $b$ is at most $6n-2(b+1)$, and the recurrence is nondecreasing, so the bound persists. If $18\le b\le20$, the initial remainder $6n-2b$ is already at least $2n+1$ at $n\ge17$. If $b\ge21$ the digons suffice.

[Lean replay](SixTwoStep.lean) checks the weights, summation over the exterior, arc bound, monotonicity and the five schedules. The graph argument is given above. The Codex GPT-6 older-literature agent developed the new weights and verified the degree-six schedules. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

~~~sh
sh replay.sh "$topic_git_checkout" "$topic_mathlib_environment" "$fresh_output"
~~~
