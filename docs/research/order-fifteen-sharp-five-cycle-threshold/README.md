# A sharp five-cycle packing threshold on fifteen vertices

Every balanced oriented graph on fifteen vertices with at least 36 arcs contains five arc-disjoint simple directed cycles. The [verified 35-arc example](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/cfe7d6005772f1275a584178f643b41eac8b1d73/docs/research/order-fifteen-strengthened-packing/sharp-example/README.md) has a maximum packing of four. Thus the exact threshold is 36.

## The degree sequence at the four-cycle bound

Let a balanced oriented graph on $n$ vertices have exactly $2n$ arcs. Suppose its maximum packing has at most three cycles. Every maximum packing covers every arc, since any nonempty balanced remainder has a cycle. Consequently all common degrees are at most three. We show they are all two.

For any linear order, let $B$ count backward arcs. Moving the first vertex to the end replaces its incoming backward arcs by its outgoing arcs, so balance keeps $B$ fixed. On the cyclic order of the vertices, an arc whose head is at forward distance $s$ from its tail is backward in exactly $s$ of the $n$ rotations. Counting backward arcs in all rotations gives
$$
nB=\sum_{a\to b}\operatorname{dist}(a,b)\ge\sum_v \frac{d(v)(d(v)+1)}2 .
$$
For the inequality, the $d(v)$ positive forward distances from one tail are distinct. If the degrees do not all equal two, the right side is strictly greater than $3n$: the sum of $d(v)$ is $2n$, and
$$
\sum_v d(v)(d(v)+1)=6n+\sum_v(d(v)-2)^2.
$$
Huang, Ma, Shapira, Sudakov and Yuster prove a related feedback-arc bound in Theorem 1.1 of their paper. The rotation count here also gives the strictness needed at this degree sum. [arXiv:1202.2602v1, Theorem 1.1](https://arxiv.org/pdf/1202.2602v1#page=3) · [Lean arithmetic](FeedbackDegree.lean)

If some vertex $v$ has degree three, there are three arc-disjoint cycles through it, obtained from any cycle decomposition. In fact the graph with $v$ removed must be acyclic. If it had a cycle, remove that cycle first and decompose the balanced remainder. Since three arcs still enter $v$, this would produce three more cycles through it and contradict the packing bound. Thus deleting the three arcs entering $v$ makes the whole graph acyclic. Put that acyclic graph in topological order. The original graph has at most three backward arcs in that order, which violates the rotation inequality when a vertex has degree three. Therefore degree three cannot occur and all degrees are two by the sum.

## The only possible obstruction at 36 arcs

At 37 or more arcs, delete a shortest cycle of length at most six as in the [earlier density proof](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8234937274). At least 31 arcs remain, enough for four more cycles by the [reconnection lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b17935b1286b59f13bebdfaf8e8bec51ccadc157/docs/research/order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition). Now consider exactly 36 arcs. There is still a cycle of length at most six. If one has length at most five, the same deletion argument works.

Suppose the directed girth is six and the packing number is at most four. Deleting any six-cycle leaves 30 arcs and a packing number at most three. By the degree argument, that residual graph is two-regular. Hence exactly the six vertices on the deleted cycle had degree three originally. This holds for every six-cycle. Thus every six-cycle uses the same six vertices, and they induce precisely the arcs of one six-cycle since any additional arc would be a chord giving a shorter cycle. So a counterexample has one six-cycle, degree three on this cycle, and degree two everywhere else.

## Excluding the obstruction

Fix the six-cycle on labels 0 through 5. Forbid all other arcs among those six vertices and impose the specified degrees. Every other pair can carry either directed arc or none. By relabeling the nine exterior vertices, sort their words of incidence with the fixed cycle. The formula forbids cycles of length at most five using opposing path clauses. It also forbids any six-cycle which meets an exterior vertex by explicit clauses for each possible order of six distinct vertices, starting at the least label. The additional path clauses for the graph after deleting the fixed cycle only require the already stipulated absence of a second short cycle. Path variables can be assigned from directed walks, because a closed walk of these lengths contains a simple cycle of at most that length. Thus every counterexample after normalization would supply a satisfying assignment.

CaDiCaL returned UNSAT for the DIMACS with 2,563 variables and 322,667 clauses. Lean 4.35.0's Std LRAT executable checker verified all 8,479 actions. The generator, digest and local Lean lemmas are available with the two replays.

~~~sh
sh replay-cnf.sh "$cadical" "$lean" "$fresh_work"
sh replay-lean.sh "$topic_mathlib_environment" "$fresh_lean_work"
~~~

The Codex GPT-6 older-literature agent developed the rotation argument, the equality reduction and the finite exclusion. Original additions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
