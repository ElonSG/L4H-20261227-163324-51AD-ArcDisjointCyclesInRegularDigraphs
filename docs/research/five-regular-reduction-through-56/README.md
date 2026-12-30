# A finite reduction through order 56 for five-regular cycle packing

A loopless five-regular digraph on $n$ vertices with $b$ digons admits a split outside those digons if $3n>34b$. The fifteen-cycle conjecture for five-regular digraphs therefore reduces to orders at most 56. With exactly two digons, a split exists outside the digons at every order at least 16.

## Ordinary witnesses of an unbalanced obstruction

Write $D$ for the vertices incident with a digon and $r=|D|$. Call other vertices ordinary. Suppose no ordinary vertex can split, and use the partition from the [previous reduction](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8237554222) into classes $A,B,C$ of Hall-center types $(2,4),(4,2),(3,3)$. Fix one obstruction at each vertex. For $v\in A$, the two vertices of its incoming shore are its witnesses. Their out-neighborhoods coincide and equal $T_v\cup\{v\}$, where $T_v$ is its outgoing shore. The earlier witness exclusions show that any ordinary witness also belongs to $A$, and different centers have disjoint witness pairs.

If one ordinary center $x$ is a witness of an ordinary center $y$ in this class, then
$$
T_y=N^+(x)\setminus\{y\},\qquad T_x\subseteq N^+(x).
$$
Consequently $|T_x\cap T_y|\ge3$. There cannot be three distinct centers $x,y,z$ with $x$ a witness of $y$ and $y$ a witness of $z$. The three outgoing shores would have intersection of size at least two. Each of their three disjoint pairs of witnesses sends an arc to any vertex in the intersection, requiring six incoming arcs. The first and last centers cannot coincide in such a sequence, since they would be ordinary and have a digon.

An ordinary center $z$ also cannot have two ordinary witnesses $x,y$. Their common out-neighborhood is a set of five vertices containing the three four-element sets $T_z,T_x,T_y$. Their intersection has at least two points. Again all six distinct witnesses to these three centers would point to an intersection point. Thus each center can have at most one ordinary witness.

Let $k$ count the ordinary witnesses of centers in $A$. Every center has at most one ordinary witness and can be a witness for at most one other center. The preceding exclusion of a chain of three centers shows that the $k$ ordinary witness relations have pairwise disjoint endpoints. Hence $2k\le|A|$. The other $2|A|-k$ witnesses all belong to $D$ and are distinct. Therefore
$$
3|A|\le2r.
$$
Reversing every arc gives $3|B|\le2r$.

## Consequences for packing

Let $e$ count arcs inside $D$. The [balanced-center count](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/80b19e71ab33aada8d71ca2aecd3ae4598aeaf7d/docs/research/five-regular-reduction-through-63/README.md#counting-balanced-obstructions) gives $|C|\le2e$ and $|C|+e\le5r$, hence $3|C|\le10r$. The partition of the vertex set gives $3n\le17r\le34b$. [Lean counting inequalities](WitnessForest.lean)

For $n\ge57$ and $b\le5$, this is impossible, so there is a split preserving regularity. The full smaller-order packing lifts to the original graph even if a split introduces new digons. For $b\ge6$ the [all-order result with six or more digons](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8237056259) already gives the packing. Induction thus reduces the five-regular conjecture to orders at most 56.

## Two digons

For exactly two digons, the [one-center bound for each chosen endpoint arc](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/803395ad4cb2fa0a9c9c4b18e5ab649f5aa6ca2c/docs/research/five-regular-splitting-two-digons/README.md#a-chosen-arc-has-at-most-one-balanced-center) gives $|C|\le e$. If the digons meet then $r=3,e\le5$, and with the above unbalanced bounds we have $n\le3+2+2+5=12$. Otherwise $r=4$ and $e\le8$. The degree and partition bounds give $n\le4+2+2+8=16$. Equality forces $|A|=|B|=2$ and $|C|=e=8$.

For these two centers in $A$, there are four distinct witnesses, at most one ordinary. Thus at least three vertices of $D$ are witnesses to $A$. They send at least $e-3=5$ arcs inside $D$, because the one possible omitted endpoint can send at most three. A witness in $D$ has exactly the same targets inside $D$ as its center in $A$, since the center is itself ordinary. With at most two witnesses per center, the two centers together send at least three arcs to $D$.

On the other hand, at most $5r-e=12$ arcs enter $D$ from ordinary vertices. Of these at least $|C|=8$ come from balanced centers, and at least $|B|=2$ from the second unbalanced class by reversing its witness count. This leaves at most two arcs from $A$, a contradiction. Thus all orders at least 16 admit the split when the digon count is exactly two.

The Codex GPT-6 older-literature agent developed the restrictions on witness chains and the resulting bounds. Original additions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

~~~sh
sh replay.sh "$topic_mathlib_environment" "$fresh_output"
~~~
