# A finite reduction through order 34 for five-regular cycle packing

The fifteen-cycle packing conjecture for loopless five-regular digraphs reduces to orders through 34. The proof strengthens the analysis of balanced Hall obstructions that share a pair of digon endpoints. It uses the [all-order theorem for at least six digons](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8237056259) and the previous [unbalanced witness count](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8237781842).

Suppose a five-regular graph on $n$ vertices has no missing-arc split outside its digon support $D$, and put $r=|D|$. Call vertices outside $D$ ordinary. Use the earlier Hall types $(2,4),(4,2),(3,3)$ to partition ordinary centers into classes $A,B,C$, respectively, giving priority to the unbalanced types. Let $e$ count the arcs within $D$. Each balanced center has a vertex of $D$ on each of its two shores. Choose a witnessing arc $a\to b$ between two such vertices, with $a$ on the incoming shore and $b$ on the outgoing shore.

## Arcs selected by two centers

At most two ordinary centers can use the same arc $a\to b$. To see the additional restriction when two centers use it, set
$$
U=N^+(a)\setminus\{b\},\qquad W=N^-(b)\setminus\{a\},\qquad X=U\cap W.
$$
Both $U,W$ are of size four, and both centers are in $X$. Size four is impossible, since the center and the four other vertices of its two shores would all have to be in $X$. If $X$ has size three, each of the two centers has an incoming and an outgoing shore vertex in $X$. These are the other two points of $X$. So the two centers are joined by an arc, and their remaining incident arcs in $X$ form a directed triangle. The incoming and outgoing shore vertices of either center would also have to have the arc opposite the third triangle arc. The other center is ordinary, so this is impossible.

It follows that $X$ consists of the two ordinary centers. The [matching analysis for two balanced centers](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/803395ad4cb2fa0a9c9c4b18e5ab649f5aa6ca2c/docs/research/five-regular-splitting-two-digons/README.md#if-there-is-no-arc-between-the-centers) shows that every one of the four vertices of $(U\setminus X)\cup(W\setminus X)$ must lie on a digon. That analysis examines the slot counts in the two Hall matchings. If any of the four vertices is ordinary, a valid split results. The repair uses the four vertices, their incident Hall arcs and degree five, and applies for arbitrary digon counts.

Therefore if two balanced centers use one selected arc, its tail $a$ has exactly two ordinary out-neighbors, and both are the selected balanced centers. Its head $b$ has exactly two ordinary in-neighbors, again those centers. Let $t$ count the arcs selected twice. These $t$ tails are distinct, because any two arcs with the same tail would require four distinct selected centers, while the tail has exactly two ordinary out-neighbors. The $t$ heads are distinct by reversal.

## Using the saturated ordinary neighborhoods

A digon endpoint that is a witness for an unbalanced center of type $(2,4)$ sends an arc to that ordinary center. Thus none of the $t$ special tails above can be among the digon-endpoint witnesses for $A$. The earlier proof counts at most $|A|/2$ ordinary witnesses, so the $2|A|$ witnesses include at least $3|A|/2$ digon endpoints. They must fit among the other $r-t$ endpoints. Hence
$$
3|A|+2t\le2r.
$$
Similarly, using the heads and reversing directions, $3|B|+2t\le2r$.

At most $e+t$ balanced centers can choose arcs in $D$. Also $|C|+e\le5r$, because each balanced center uses an arc out of $D$ and the internal arcs already consume $e$ of the outgoing degree budget. Thus $2|C|\le5r+t$. Inserting into $n=r+|A|+|B|+|C|$ yields
$$
6n+5t\le29r.
$$

For at most five digons we have $r\le10$. If $t>0$, the inequality gives $6n\le285$, hence $n\le47$. If $t=0$, we have $|A|,|B|\le6$ and $|C|\le25$, which gives $n\le47$ directly. Lean verifies both integer implications. [Lean count](RepeatedPairReduction.lean)

## Capacity at individual endpoints

Each vertex of $D$ is the tail of at most two selected balanced centers. If no arc out of it is selected twice, the number is at most both its internal outdegree $d$ and its external outdegree $5-d$, giving at most two. If an arc is selected twice, the two ordinary out-neighbors are already exactly those two centers. Reversing directions gives the same upper bound for heads.

Suppose the graph has at most five digons. For $r\le8$, the individual capacity and the earlier unbalanced bounds give $n\le r+2\lfloor2r/3\rfloor+2r\le34$. For $r\in\{9,10\}$, fix the first unbalanced class $A$. Each center admits at most one ordinary witness, and the ordinary witness relations have disjoint endpoints. Hence at least half of the centers in $A$ have two witnesses in $D$. These witness pairs are disjoint. For a pair whose members have no common digon partner, their shared out-neighborhood contains at least two different digon partners in $D$ and their common center in $A$. Therefore their common ordinary out-neighbors other than the center number at most two. Any selected balanced center counted at either witness must be one of those other out-neighbors, and counts only once. The pair thus has at most two total selections compared with the separate allowance of four.

If $r=10$, the five digons are disjoint, so every witness pair has different partners. If $r=9$, the five digons include one two-edge path and three isolated edges. Only the two leaves of the path can form a witness pair with a common partner and only one such pair can occur. For that exceptional pair the two capacities together are at most three because the shared out-neighborhood contains the common partner and one center from $A$. Its loss relative to four is still at least one. Combining the individual capacities and these pair discounts gives
$$
|C|+|A|\le 2r+(10-r).
$$
The same inequality with $|B|$ follows upon reversing arcs. Therefore
$$
n=r+|A|+|B|+|C|\le 3r+\min(|A|,|B|)+(10-r)\le36.
$$
The last inequality uses $|A|,|B|\le\lfloor2r/3\rfloor\le6$. [Lean counting implications](RepeatedPairReduction.lean)

## The ten-endpoint case

To improve the bound to 34, only the case $r=10$ requires more work. The five digons are disjoint. Write $a_1=|A|$, $a_2=|B|$ and $c=|C|$. For each center in $A$, group its digon-endpoint witnesses. Let $q_1$ count the groups with two endpoints. There are $a_1-q_1$ groups with one endpoint, and all groups are disjoint. We have $a_1\le2q_1$ by the bound on ordinary witnesses. The two vertices in any double group have a common out-neighborhood. Write $d$ for the number of its vertices in $D$, and $\delta_1$ for the sum of these values over all double groups. A double group includes both digon partners among its common targets, so $\delta_1\ge2q_1$. Finally write $k_1$ for the arcs from $A$ to $D$.

The two endpoints in a double group can serve as the chosen source of at most $4-d$ balanced centers altogether. Their common out-neighborhood has size five, and includes their own unbalanced center and those $d$ internal targets. Every other endpoint can serve at most two. Summing gives $c+\delta_1\le20$.

A double group has $2d$ internal outgoing arcs. Any endpoint outside double groups supports at most as many selected balanced centers as it sends arcs inside $D$. In the absence of a repeated chosen arc this follows by counting distinct arcs. When an arc is chosen twice, the endpoint has three internal outgoing arcs and only two ordinary out-neighbors. Summing the bounds across the groups gives
$$
c\le \sum_{\text{double groups}}(4-d)+(e-2\delta_1)=e+4q_1-3\delta_1.
$$

For a singleton group, let $d_s$ be its endpoint's internal outdegree. It can serve at most $4-d_s$ selected balanced centers by excluding its ordinary unbalanced center and its internal neighbors. Each double group can serve at most $4-d$. Summing with the allowance of two at any endpoint outside the chosen witness groups gives
$$
c\le20-2\delta_1-2a_1+2q_1+\left(\delta_1+\sum_{\text{single groups}}d_s\right).
$$
Each unbalanced center corresponding to a group sends to every internal target of that group. These arcs have distinct tails for different groups. Therefore the final term in parentheses is at most $k_1$.

Define $q_2,\delta_2,k_2$ by reversal for class $B$, so $k_2$ counts arcs from $D$ to $B$. The number of arcs into $D$ from class $B$ is at least $a_2+q_2$, one for each endpoint witness in that class. Class $C$ contributes at least $c$ more arcs into $D$. The total indegree of $D$ is 50, giving
$$
k_1+e+c+a_2+q_2\le50.
$$
The reversed inequality is $k_2+e+c+a_1+q_1\le50$. Together with the preceding bounds and $a_1,a_2\le6$, Lean verifies $n\le34$. When $r=9$ the preceding section's bound already gives $n\le3\cdot9+6+1=34$. The cases $r\le8$ also fit. [Lean ten-endpoint count](RepeatedPairReduction.lean)

Thus at every order above 34, either the earlier theorem with six or more digons gives fifteen cycles, or a split exists at an ordinary vertex. Such a split preserves looplessness and regularity, and the [Lean lifting theorem](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/87ad0f5f666110f76853984f50d42a4a3715840b/docs/research/regular-tournament-eleven-split/lean/SplitLiftsPacking.lean) transfers the smaller graph's packing. The induction assumes the full smaller-order claim, including every digon count, because a split may create digons.

The Codex GPT-6 older-literature agent developed the endpoint saturation count and improved the finite reduction. Original additions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

~~~sh
sh replay.sh "$topic_mathlib_environment" "$fresh_output"
~~~
