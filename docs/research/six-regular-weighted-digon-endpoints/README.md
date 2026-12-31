# A four-cycle bound using weighted digon endpoints

Let a loopless six-regular digraph without parallel arcs have order $n$, $b$ digons and $r$ digon endpoints. Suppose it admits no regular missing-arc split. Then there are $k$ pairwise arc-disjoint four-cycles avoiding the digon arcs with
```
2n ≤ 6b + 2r + k ≤ 10b + k,    k ≤ 2b.
```
In particular a graph with $n>6b$ admits a regular split. If it has a nonisolated digon component and no four-cycle avoiding the digon arcs, then $n+3\le5b$.

## Endpoint weights

Use the [weighted-endpoint argument](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/12fca580f376467bf82052f06cdab30a6d770d58/docs/research/six-regular-reduction-through-44/README.md#nine-digons-and-the-uses-of-covered-endpoints) in each Hall direction. A digon endpoint receives one unit for each use as a witness or selected endpoint, and one additional unit if its only use is as a witness. With $s_i$ such singly used witnesses and $P_i$ total uses, the total weight is $P_i+s_i$. The [witness pairing](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/12fca580f376467bf82052f06cdab30a6d770d58/docs/research/six-regular-reduction-through-44/README.md#nine-digons-and-the-uses-of-covered-endpoints) gives $2a_i\le w_i+s_i$. Every endpoint of weight two has a path through an ordinary center to each digon partner, directed from the endpoint for the outgoing class and toward the endpoint for the incoming class. Opposite paths for adjacent weight-two endpoints give a simple four-cycle.

Extend the [component construction](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/ac9f99b611b6c4d6f46c36a6495f9acbf250c8de/docs/research/six-regular-reduction-through-50/README.md#a-component-bound-for-four-cycles) to these weights. In a component with $h$ edges let $j$ count selected four-cycles in the direction under consideration.

- For an isolated edge take one cycle if both endpoints have weight two. Its weight is at most $3+j$.
- For a star with $h\ge2$ take one cycle if available from the paths through the ordinary centers in this direction. If a cycle is taken the weight is at most $2h+2\le3h$. Otherwise a center of weight zero leaves weight at most $2h$. A center of weight two reaches every leaf, which therefore has weight at most one. A center of weight one has a single selection and reaches all but at most one leaf, so its weight with the leaves is at most $1+(h-1)+2=h+2$. Both positive-center bounds are at most $2h$.
- For any other component with $v$ vertices, choose a maximum matching of size $d$. Take a cycle per matching edge with both endpoints of weight two. A matched pair has weight at most three unless it gives a cycle. Thus the total weight is at most $2v-d+j\le2h+j$, since either the component contains a cycle and $v\le h$, or it is a nonstar tree with $v=h+1$ and $d\ge2$.

The cycles in any one direction have disjoint endpoint sets. The two directions have disjoint classes of ordinary middles, so their cycles cannot share an arc. The number $k_i$ constructed in each direction is at most $b$. Summing the component bounds gives $P_i+s_i\le3b+k_i$. Combining this with $2a_i\le w_i+s_i$, $P_i+E_i=w_i+2c_i+u_i$ and $E_i\le u_i$ gives $2(a_i+c_i)\le3b+k_i$. Sum over the two directions and use $n=r+a_1+c_1+a_2+c_2$ and $r\le2b$. This proves the claimed inequalities.

If there is a nonisolated component and no four-cycle avoiding the digon arcs, that component gives weight at most $2h\le3h-2$ in each direction. Also $r\le2b-1$. Then $2(a_i+c_i)+2\le3b$ in each direction and $n+3\le5b$. For $b=9$, an intersecting pair of digons thus forces a split or a four-cycle whenever $n\ge43$.

[Lean replay](SixWeightedFourCycles.lean) checks the directional and joint arithmetic. The component and matching arguments are given above. Original contributions by the Codex GPT-6 older-literature agent are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

~~~sh
sh replay.sh "$topic_git_checkout" "$topic_mathlib_environment" "$fresh_output"
~~~
