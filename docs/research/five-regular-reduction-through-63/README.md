# A finite reduction through order 63 for five-regular cycle packing

Every loopless five-regular digraph with $n$ vertices and $b$ digons admits a split outside the digons if $3n>38b$. Together with the [five-regular packing theorem with at least six digons](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8237056259), this reduces the fifteen-cycle conjecture at degree five to orders through 63. It improves the [earlier reduction through 75](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8236310058).

Use $D$ for the set of digon endpoints, $r=|D|$, and $e$ for the number of arcs between vertices of $D$. Then $r\le2b\le e$. Call other vertices ordinary. Suppose no ordinary vertex admits a split.

For each ordinary vertex, the Hall obstruction has an incoming shore $S$ and outgoing shore $T$ of total size six, with every arc from $S$ to $T$. The shores are disjoint. By degree five the sizes are $(2,4),(4,2),(3,3)$. Partition ordinary vertices by giving priority to a $(2,4)$ obstruction, then to a $(4,2)$ obstruction, and last to a balanced obstruction. Let $a_1,a_2,c$ count these three classes.

## Witnesses for the unbalanced obstructions

For a center $w$ of type $(2,4)$, the two sources have identical out-neighborhood $Z=T_w\cup\{w\}$, and $w$ points to every other vertex of $Z$. Such a source, if ordinary, cannot be a $(4,2)$ center. Its out-neighborhood twin would be an extra predecessor of both targets, each of which already has five predecessors from the four sources and the center. The twin is distinct from the center and cannot itself be a source of that center, because it could not point to it.

An ordinary balanced center cannot be one of these twin sources either. Suppose a balanced center $v$ is a source for an ordinary $(2,4)$ center $w$, and let $q$ be the other source. The balanced outgoing shore $T_v$ lies in $Z=N^+(v)=N^+(q)$. Each of its three targets has five predecessors, namely the three vertices of the balanced incoming shore $S_v$ and $v,q$. Here $q\notin S_v$ because $q$ cannot point to $v$, and $q\ne v$. The center $w$ lies in $Z$, so it cannot be in $S_v$ because $v$ is ordinary. Also $w\ne v,q$, and $w$ points to every vertex of $T_v\setminus\{w\}$. This adds a sixth predecessor to at least two targets, a contradiction.

Two different ordinary $(2,4)$ centers cannot share a source. They would both lie in the same $Z$ and each would send to the other, making a digon. Consequently there are $2a_1$ distinct sources and each lies in $D$ or is itself of type $(2,4)$. This proves $a_1\le r$. Reversal proves $a_2\le r$, since its source argument excludes any ordinary center admitting the opposite unbalanced type.

## Counting balanced obstructions

Each shore of a balanced obstruction contains a vertex of $D$, by the [previous balanced-shore repair](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/95169167bbf80eda11484b9b8e3231af9fb64fd9/docs/research/five-regular-one-digon/README.md#both-balanced-shores-meet-the-digon), which uses only that every vertex of one shore is ordinary. There are only $5r-e$ arcs from $D$ to ordinary vertices, and each balanced center uses one. Thus $c+e\le5r$.

For the second count, some balanced shores have more than one digon endpoint. Choose an ordered pair $a\in S\cap D,b\in T\cap D$ from each center. Then $a\to b$ is an arc within $D$. For any such ordered pair, define
$$
A=N^+(a)\setminus\{b\},\qquad B=N^-(b)\setminus\{a\},\qquad X=A\cap B .
$$
Each center lies in $X$, and its other two incoming shore vertices lie in $B$ while its other two outgoing shore vertices lie in $A$. For $|X|=4$, the center and the other four shore vertices would be five distinct vertices in a size-four set. For $|X|=3$, each center has an incoming and an outgoing shore vertex inside $X$. Suppose all three points of $X$ were centers. They would be ordinary, and so these arcs would make a directed triangle. Its predecessor and successor at any center would also need the opposite arc from the Hall obstruction, which is impossible. When $|X|\le2$, there are immediately at most two centers. Thus at most two centers are assigned to any ordered pair. [Lean counting lemma](BalancedCenters.lean)

It follows that $c\le2e$, so $3c\le10r$. Therefore $3n=3(r+a_1+a_2+c)\le19r\le38b$. Also $n\le8r-e\le14b$. [Lean final inequalities](TightReduction.lean)

## Induction on order

For $n\ge64$ and $b\le5$, we have $3n\ge192>190\ge38b$. Split an ordinary vertex by pairing its disjoint in- and out-neighborhoods along missing arcs. This produces a loopless five-regular graph on one fewer vertex, and the [Lean lifting lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/87ad0f5f666110f76853984f50d42a4a3715840b/docs/research/regular-tournament-eleven-split/lean/SplitLiftsPacking.lean) transfers the smaller-order packing. The full induction hypothesis applies even when the split creates digons. When $b\ge6$ the previous packing theorem already applies. This gives the stated finite reduction.

The Codex GPT-6 older-literature agent strengthened the witness exclusions for unbalanced centers and combined them with the balanced-center count. Original additions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

~~~sh
sh replay.sh "$topic_mathlib_environment" "$fresh_work"
~~~
