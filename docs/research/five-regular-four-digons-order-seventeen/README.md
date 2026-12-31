# Five-regular cycle packing with four digons on seventeen vertices

Every loopless five-regular digraph with exactly four digons on seventeen vertices either admits a regular missing-arc split at an ordinary vertex or contains fifteen pairwise arc-disjoint simple directed cycles. The split transfers the full order-sixteen packing claim to this case.

## A 43-arc threshold for seventeen vertices

Let a balanced oriented graph on seventeen vertices have maximum common degree at most five and at least 43 arcs. Its shortest directed cycle has length at most eight. Indeed, if the length is at least eleven, the exterior of a shortest cycle has at most six vertices. For exterior orders six and five the [exterior bounds](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/f0c9bf8b47185662bd842fbe01d12d7f2cc1d713/docs/research/five-regular-six-digons/README.md#a-short-cycle-when-the-exterior-has-at-most-eight-vertices) give at most $11+26=37$ and $12+20=32$ arcs, respectively. For at most four exterior vertices there are at most $17+14=31$ arcs.

To exclude lengths nine and ten, fix a shortest cycle on the first nine or ten labels. Its induced graph is precisely the cycle because an extra arc would create a shorter cycle. For each other unordered pair add the two possible arcs as variables and forbid their simultaneous presence. Sort the exterior labels by their incidence words against the fixed cycle, which is possible by relabeling. The count clauses enforce balance, the degree cap and at least 43 arcs.

For a prohibited shorter cycle of length $k$, split it into two opposite paths with lengths $\lfloor k/2\rfloor$ and $\lceil k/2\rceil$. The clauses propagate each such path by appending an arc to the previous length and forbid the two opposite paths together. A counterexample satisfies all the clauses by assigning the path bits according to the existence of directed walks of the appropriate lengths. A closed walk shorter than the prescribed girth would contain a shorter simple cycle. This uses the same [fixed-cycle construction](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/0d874717f86b1176b4b5add4a512afb21fd542c7/docs/research/five-regular-six-digons-all-orders/FixedCycle.rs) as the six-digon cases at orders 21 and 22.

CaDiCaL returned UNSAT on both inputs. Lean 4.35.0 checked both LRAT certificates with the Std checker. [Generator](FixedCycle.rs) · [Inputs](cnf-cases.tsv) · [Digests](cnf-sha256.tsv) · [Verification](verification.tsv)

## Applying the mixed path argument

Assume there is no ordinary split. The [order bound](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/31475eff1d500ea63e55b54643fe8358ad90c63d/docs/research/five-regular-reduction-through-22/README.md#no-balanced-center-uses-a-triple-group) gives $34\le5r$ for the number $r$ of digon endpoints. Thus $r=7$ or $r=8$. For seven endpoints, two of the four digons meet at a single vertex, while the other two are disjoint from them and from each other. Fix one of the intersecting digons and the two others, giving $d=3$. For eight endpoints use all four, giving $d=4$.

Apply the [mixed path construction](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/9b8ed37a8dd8464177441bf70510f4607e31bd3d/docs/research/five-regular-reduction-through-20/README.md#mixed-cycles) with the same Hall classes and counts. With $17=r+a_1+a_2+c$, Lean checks that at least one of the three candidate collections has at least two arc-disjoint four-cycles in either support case.

Remove two such four-cycles and all four original digons. There are $85-8-8=69$ arcs left in a balanced oriented graph of maximum degree at most five. At 69 and then at least 64 arcs, the [60-arc threshold](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/97276ca02b8156c816bb11880c98efd287780bc5/docs/research/five-regular-five-digons-low-orders/README.md) gives two successive deletions of length at most five. The remaining counts of at least 59 and 51 arcs exceed the $17+33$ exterior threshold, so two further deletions have length at most eight. At least 43 arcs remain, so the new result gives another deletion of length at most eight. There are now at least $69-5-5-8-8-8=35$ arcs. Since $35>2\cdot17$, the [reconnection lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b17935b1286b59f13bebdfaf8e8bec51ccadc157/docs/research/order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition) supplies four additional cycles. In total there are $4+2+5+4=15$ arc-disjoint cycles.

The [Lean arithmetic](FourDigonsSeventeen.lean) checks the count and the deletion schedule. The graph argument is given above. The Codex GPT-6 older-literature agent developed the new threshold and its application. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

~~~sh
sh replay-cnf.sh "$cadical" "$lean" "$fresh_cnf_output"
sh replay.sh "$topic_git_checkout" "$topic_mathlib_environment" "$fresh_lean_output"
~~~
