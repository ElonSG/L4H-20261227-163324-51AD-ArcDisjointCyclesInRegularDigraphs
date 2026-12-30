# A finite reduction through order 30 for five-regular cycle packing

Every loopless five-regular digraph on $n$ vertices with $b$ digons admits a missing-arc split outside the digons if $n>6b$. Thus the fifteen-cycle conjecture at degree five reduces to orders through 30, because [six or more digons already give the packing at every order](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8237056259).

Let $D$ be the digon support and $r=|D|$. Suppose no vertex outside $D$ admits a split. Call such vertices ordinary. Partition them into the unbalanced Hall-center classes $A,B$ of types $(2,4),(4,2)$ and the balanced class $C$, with priority to either unbalanced type. Each balanced center has a vertex of $D$ on both sides of its Hall obstruction, and we choose one ordered arc $a\to b$ from its incoming endpoint to its outgoing endpoint. The [previous endpoint bound](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/5fb1fb898145fd8c3b8e2a22f4563e8f2ee8a4b7/docs/research/five-regular-reduction-through-34/README.md#capacity-at-individual-endpoints) gives at most two choices with any given source in $D$.

A center in $A$ has two witnesses with the same out-neighborhood, namely the center together with its four outgoing Hall targets. Witnesses for different centers are disjoint. By the [unbalanced witness theorem](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/075d329b27b369803aa3b25ba17369a0b5da966d/docs/research/five-regular-reduction-through-56/README.md#ordinary-witnesses-of-an-unbalanced-obstruction), each ordinary witness belongs to $A$ and the ordinary witness relations have pairwise disjoint endpoints. In particular, there can be no chain of two ordinary witness relations and no center can have two ordinary witnesses.

## Groups of witnesses in the digon support

For each center in $A$ that is neither an ordinary witness nor has one, use a group of two endpoints, its two witnesses in $D$. For each ordinary witness relation $x\to y$ between centers in $A$, combine the two witnesses of $x$ (both in $D$) with the other witness of $y$ (also in $D$) into a group of three. The two types of groups use disjoint endpoints in $D$. Thus a group of two accounts for one center in $A$, and a group of three accounts for two.

In a group of two, the two members have a common out-neighborhood of size five. It contains their ordinary center and all their digon partners. If their digon partners include at least two distinct vertices, at most two ordinary out-neighbors remain for balanced centers. Thus the group can be responsible for at most two selected balanced centers in total. If they have only one digon partner between them, the allowance is at most three.

For a group of three, let $p,q$ be the two endpoint witnesses to $x$, and $z$ the endpoint witness to $y$. The ordinary witness of $y$ is $x$. Write $T_x$ for the four outgoing Hall targets at $x$. Then
$$
N^+(p)=N^+(q)=\{x\}\cup T_x,
\qquad N^+(z)=N^+(x).
$$
Every outgoing target for the group other than $x$ therefore lies in the common five-point set $N^+(x)=N^+(z)$, since $T_x\subseteq N^+(x)$. This set contains $y$ and all digon partners of $p,q$. If the two witnesses $p,q$ have at least two different partners between them, there are at most two slots for ordinary balanced centers. If they have just one partner between them, there are at most three. The designated sources of different balanced centers may share an endpoint, but each center is charged once. The bounds apply to the distinct centers charged to the full group.

Call a group exceptional if its two witnesses to the first center have only one partner between them. Two such witnesses share one partner, and the pairs of witnesses in all groups are disjoint. If a vertex has digon degree $d\ge1$, it can be the shared partner for at most $\lfloor d/2\rfloor\le d-1$ exceptional groups. Summing gives at most $2b-r$ exceptional groups.

## The order bound

A group of two reduces its separate allowance of four to two, with one extra slot if exceptional. A group of three reduces its separate allowance of six to two, again with one extra slot if exceptional. These reductions are two per center in $A$. The ungrouped endpoints still have at most two slots each. Consequently
$$
|C|+2|A|\le2r+(2b-r)=r+2b.
$$
Reversal gives $|C|+2|B|\le r+2b$. Adding the two inequalities and using $n=r+|A|+|B|+|C|$ gives
$$
n\le2r+2b\le6b.
$$
Lean checks the grouping arithmetic and the order bound. [Lean lemmas](GroupBound.lean) · [Kernel replay](lean.log)

For $n\ge31$ and $b\le5$, take the ordinary split and use the full result one order smaller, lifting its cycle packing by the [Lean split theorem](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/87ad0f5f666110f76853984f50d42a4a3715840b/docs/research/regular-tournament-eleven-split/lean/SplitLiftsPacking.lean). This proves the claimed finite reduction. The same split result reduces the three-digon case to the preceding order whenever $n\ge19$ and the four-digon case whenever $n\ge25$. The loopless complement identity transfers the degree-five statements to complementary degree $n-6$.

The Codex GPT-6 older-literature agent developed the grouping of ordinary witness relations and the digon-degree budget. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

~~~sh
sh replay.sh "$topic_mathlib_environment" "$fresh_output"
~~~
