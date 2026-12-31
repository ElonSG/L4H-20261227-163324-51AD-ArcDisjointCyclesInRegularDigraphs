# Six-regular cycle packing on twenty vertices

Every loopless six-regular digraph without parallel arcs on twenty vertices has twenty-one pairwise arc-disjoint simple directed cycles. The loopless complement gives ninety-one cycles at degree thirteen. The [earlier order-twenty proof](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8243411084) covers all digon counts except three. Every such graph on at least twenty-one vertices with exactly three digons admits a regular missing-arc split.

## Endpoint counts when no vertex splits

Suppose there are exactly three digons and no regular missing-arc split. Use the [endpoint counts and local repairs](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/ac9f99b611b6c4d6f46c36a6495f9acbf250c8de/docs/research/six-regular-reduction-through-50/README.md). Let $r$ be the number of digon endpoints. In each direction $i$, the ordinary unbalanced and balanced Hall classes have sizes $a_i,c_i$. The endpoint witnesses and twin centers are counted by $w_i,u_i$ respectively, with $3a_i\le2(w_i+u_i)$. Each balanced center selects two endpoints in its smaller shore, or three when it has a twin and its smaller shore consists entirely of endpoints. Write $E_i$ for the number of twin exceptions that select just two, and $P_i=w_i+2c_i+u_i-E_i$ for the total uses of endpoints, counting selections and witnessing together. Each endpoint has at most two uses per direction. Each exception has at least one marked selection, where the marked vertices are all endpoints in nonstar components and the leaves of stars with at least two edges.

In both directions together, $W+2C\le4r$, where $W=w_1+w_2$ and $C=c_1+c_2$. The witness bound gives $3(a_1+a_2+C)\le2W+5C\le10r$. Therefore $3n\le13r$. With $n\ge20$ and $r\le6$, we have $r=5$ or $r=6$.

## Five endpoints give a split

The three digons form a two-edge path and one isolated digon. The only marked vertices are the two leaves of the path. Thus $E_i\le4$ and $P_i\le10$. In each direction, the witness bound gives
$$
3(a_i+c_i)+c_i\le2P_i+2E_i.
$$
As $c_i\ge E_i$, this gives $a_i+c_i\le8$. There are at least fifteen ordinary vertices, so one direction contributes at least eight. In that direction equality gives $c_i=E_i=u_i=4$, $P_i=10$ and $w_i=2$. In particular every balanced center is an exception and every endpoint uses both available slots.

Each exceptional center selects exactly one marked leaf. Indeed there are four exceptions, at least one leaf must be selected by each, and the total capacity of the leaves is four. Fix such a center in its oriented direction, with smaller shore $\{e,f,x\}$ where $e,f$ are the selected endpoints and $x$ is ordinary. As in the [twin repairs](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/ac9f99b611b6c4d6f46c36a6495f9acbf250c8de/docs/research/six-regular-reduction-through-50/README.md#marked-endpoints-account-for-the-twin-exceptions), $x$ must have internal indegree two or there is a split. Both selected endpoints therefore use their only arc outside the larger shore and its ordinary center to point to $x$. All digon partners of the selected endpoints lie in the larger shore, since neither ordinary vertex can be a digon partner. The central endpoint of the two-edge path is a partner of the selected leaf, so it cannot be one of the two selected endpoints. This holds for every exceptional center. The central endpoint consequently has no selection, so has at most one use as a witness. This contradicts the saturation $P_i=10$.

## Six endpoints supply six four-cycles

The three digons are pairwise disjoint, so no twin exception occurs. Thus $P_i=w_i+2c_i+u_i\le12$, $u_i\le c_i$ and $w_i\le6$. The witness inequality implies $3(a_i+c_i)+c_i\le2P_i$. If $a_i+c_i\ge7$, these bounds give $a_i+c_i=7$ and $P_i=12$. In particular each direction contains at most seven ordinary vertices, so $n=20$ and equality holds in both directions.

Every endpoint is now covered in both directions. For each digon pair, in each direction join the two opposite paths through ordinary centers to form a four-cycle, as in the [covered-endpoint construction](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/2a75c4c0edc80fce94bc3d989005f9b53e998eae/docs/research/six-regular-reduction-through-72/README.md#four-cycles-through-the-digon-endpoints). Paths for different pairs use disjoint endpoint sets, and those in the two directions use ordinary middles from disjoint classes. This gives six arc-disjoint four-cycles avoiding all digon arcs.

## Packing at order twenty

A regular split lifts the [complete order-nineteen packing](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8243253452). In the case without a split, delete the three digons and the six four-cycles. The balanced orientation has 90 arcs. The [known thresholds](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8243411084) $99\to4$, $79\to5$, $63\to6$, $56\to7$ and [the improved threshold](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8243456380) $50\to8$ permit eight further deletions, from successive lower bounds $90,85,80,75,69,63,57,50$. At least 42 arcs remain. The [reconnection lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b17935b1286b59f13bebdfaf8e8bec51ccadc157/docs/research/order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition) gives four further cycles, for twenty-one in total.

The [Lean replay](TwentyDigonStructure.lean) checks all endpoint count implications and the deletion schedule. The graph and matching arguments are given above. The Codex GPT-6 older-literature agent developed the exactly-three-digon argument. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

~~~sh
sh replay.sh "$topic_git_checkout" "$topic_mathlib_environment" "$fresh_output"
~~~
