# Five-regular cycle packing with four digons on sixteen vertices

Every loopless five-regular digraph on sixteen vertices with exactly four digons has fifteen pairwise arc-disjoint simple directed cycles. An ordinary split transfers the full order-fifteen result. Without a split the Hall argument below supplies two further four-cycles, and two new short-cycle thresholds complete the packing.

Use the Hall classes and notation of the [previous mixed-path argument](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/9b8ed37a8dd8464177441bf70510f4607e31bd3d/docs/research/five-regular-reduction-through-20/README.md#mixed-cycles). By $2n\le5r$ in the absence of an ordinary split, the support $D$ has seven or eight vertices. Fix three disjoint digons if $r=7$, and all four if $r=8$.

## Mixed paths and the exceptional counts

For one of the two orientations, every endpoint grouped for $A$ gives a path through $A$ to its designated partner. An ungrouped endpoint gives a path through $C$ whenever it uses two balanced incidence slots. There are at most $2e_1$ other ungrouped endpoints. Use either kind of path at each endpoint. If both directions of a fixed digon have a path, form a four-cycle from them. This includes two balanced paths when both endpoints are ungrouped. Their middle vertices must differ, since equality would make that ordinary vertex a digon endpoint. At most $2e_1$ fixed digons can fail to supply a cycle. The cycles are arc-disjoint from each other and from the pure $B$ collection. Reversal gives at most $2e_2$ failures and allows the pure $A$ collection. The pure-class bound also applies. Lean verifies that these alternatives supply two four-cycles unless all four digons are disjoint and
$$
a_1=a_2=2,\qquad c=4,\qquad t_1=t_2=0,
\qquad e_1=e_2=2.
$$

Assume these counts and that no two suitable four-cycles exist. Let $U$ be the four endpoints grouped for $A$ and let $V$ be the four endpoints grouped for $B$. On the $A$ side, at least three fixed digons must fail to supply a cycle in the mixed construction, or that construction alone would suffice. Hence at least three ungrouped endpoints use fewer than two balanced incidence slots. This consumes at least three of the four unused slots. An untouched two-endpoint group would use up two more slots, which is impossible. Both two-endpoint groups for $A$ therefore serve a balanced center, and every endpoint in $U$ has paths through both $A$ and $C$ to its partner. Reversal gives paths through both $B$ and $C$ from the partner to every endpoint in $V$.

A digon with both endpoints in $U$ would give two cycles using $A$ and $C$, separately. A digon with both endpoints in $V$ would similarly give two using $B$ and $C$. So $U$ and $V$ each contain one endpoint per digon. If the same endpoint belonged to both sets, it would give $A,C$ paths in one direction and $B,C$ paths in the opposite direction. Combining $A$ with $B$ and $C$ with $C$ would give two arc-disjoint four-cycles. Thus $U,V$ are complementary and consist of opposite endpoints. If two different digons acquire a balanced path from the $V$ endpoint to the $U$ endpoint, the resulting two four-cycles are arc-disjoint.

## The two paired blocks

Fix a twin pair $P=\{u_1,u_2\}\subseteq U$ for an $A$ center $a$. Let $s$ be the balanced center served by $P$, and let $v_1,v_2\in V$ be the respective partners of $u_1,u_2$. Both $v_1,v_2$ lie on the outgoing shore of $s$. The common out-neighborhood of $P$ consists of $a$, $s$, and the three vertices of that shore. Each $u_i$ points to $v_1$ and to $v_2$. For each $v_j$, the common in-neighborhood of its $B$ twin pair consists of its ordinary $B$ center and four Hall witnesses. The endpoint $u_i$ must be one of those witnesses, so $u_i$ points to the $B$ center for $v_j$. Both $B$ centers must lie in the one free slot of the common out-neighborhood of $P$. Thus $v_1,v_2$ form one $B$ pair with a common $B$ center, and that common center occupies the free slot.

If the $B$ pair serves a balanced center $t$, the common in-neighborhood of the $B$ pair consists of its $B$ center, $t$ and the three vertices of the incoming shore at $t$. Each $u_i$ belongs to this neighborhood and is nonordinary, so it belongs to that shore and points to $t$. The only balanced center in the common out-neighborhood of $P$ is $s$, so $t=s$.

The two $A$ pairs serve distinct $C$ centers. If they served the same center, its outgoing shore would contain the four distinct partners of the two pairs, even though it has just three vertices. These two blocks account for all $U,V$ vertices. In each block, all four arcs from its $U$ pair to its $V$ pair exist. In particular the two off-partner arcs exist. The remaining two balanced centers cannot select incoming endpoints from $U$ or outgoing endpoints from $V$, as the ordinary neighborhoods at those endpoints are already determined. For each of these two centers choose its selected incoming pair $S$ in $V$. Write $J\subseteq V$ for the partners of its selected outgoing pair in $U$.

For every $v\in S$, the Hall arcs from $v$ to the selected $U$ pair cannot include an arc back to the partner of its twin $v'$ in its own block: that off-partner arc already exists in the opposite direction. This would make an extra digon, contrary to the four disjoint digons. Hence $J$ avoids the twin mates of $S$. In the labeling $V=\{0,1,2,3\}$ with twin pairs $\{0,1\},\{2,3\}$, if $S$ meets both pairs then $J=S$. For each of these two endpoints the selected center then gives a directed path from $v$ to its partner in $U$. The already supplied paths in the opposite direction yield disjoint four-cycles at these two digons. Under our assumption, therefore, each $S$ is one full twin pair and $J$ is the other.

The two remaining balanced centers cannot choose the same full pair $S$. If they did, both vertices of that pair would be selected at two balanced centers and would each supply a path to its partner by the [two-center lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/a919e792a786a8fcea6955a712c7adaa3d3975d3/docs/research/five-regular-reduction-through-21/README.md#obtaining-two-arc-paths). Again this gives two four-cycles. Thus both sets of Hall arcs from the $V$ pair of one block to the $U$ pair of the other exist. Combine these arcs with the off-partner arcs inside the two blocks to obtain two vertex-disjoint four-cycles avoiding all digons. For example, with $u_i,v_i$ paired and indices $0,1$ in the first block and $2,3$ in the second, use
$$
u_0\to v_1\to u_2\to v_3\to u_0,
\qquad
u_1\to v_0\to u_3\to v_2\to u_1.
$$
This handles the exceptional counts.

## Short-cycle bounds and schedule

The residual balanced oriented graph has maximum degree at most five. On sixteen vertices, 54 arcs force girth at most six. Girth at least eight is ruled out by the [exterior bound at $n+33$ arcs](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/f0c9bf8b47185662bd842fbe01d12d7f2cc1d713/docs/research/five-regular-six-digons/README.md#a-short-cycle-when-the-exterior-has-at-most-eight-vertices), and girth seven is ruled out by a fixed-cycle CNF and Lean-checked LRAT certificate. Likewise 48 arcs force girth at most seven. Girth eight is excluded by the second CNF. If the girth is at least nine, the exterior has at most seven vertices. The bounds at exterior orders seven, six and five are $33,26,20$ on the exterior arcs plus crossings, so these cases have at most $42,36,31$ arcs, respectively. Smaller exteriors give at most $n+14$ arcs. Finally, at 41 arcs the third CNF rules out girth nine, and those exterior bounds already exclude girth at least ten. Thus 41 arcs force girth at most eight.

[The fixed-cycle CNF](FixedCycle.rs) requires a labeled shortest cycle, enforces balance and the degree cap, and forbids two opposing paths whose total length is smaller than that fixed cycle. Each candidate graph of the prescribed girth and density has a labeling with sorted exterior incidence words and satisfies the formula by assigning the auxiliary bits to walks of the given lengths. This is the same construction as the [seventeen-vertex threshold](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/c47e74b692ecfdcf96b4afc95efb7382be26e93b/docs/research/five-regular-four-digons-order-seventeen/README.md#a-43-arc-threshold-for-seventeen-vertices). CaDiCaL returned UNSAT for all three formulas and the Lean Std checker verified the LRAT certificates. [Inputs](cnf-cases.tsv) · [Hashes](cnf-sha256.tsv) · [Verification](verification.tsv)

After deleting all four digons and the two constructed four-cycles, there are exactly 64 arcs. The [55-arc threshold](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/97276ca02b8156c816bb11880c98efd287780bc5/docs/research/five-regular-five-digons-low-orders/README.md) gives two shortest-cycle deletions of length at most five. The new thresholds then give deletions of length at most six, seven, and eight. After those deletions at least 33 arcs remain. The [reconnection bound](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b17935b1286b59f13bebdfaf8e8bec51ccadc157/docs/research/order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition) supplies the final four cycles, for fifteen in all.

Lean checks the count reduction, the four-point shore selection, two explicit boundary cycles, and the deletion schedule. [Lean lemmas](FourDigonsSixteen.lean)

The Codex GPT-6 older-literature agent developed the exceptional-block argument and the short-cycle checks. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

~~~sh
sh replay-cnf.sh "$cadical" "$lean" "$fresh_cnf_output"
sh replay.sh "$topic_git_checkout" "$topic_mathlib_environment" "$fresh_lean_output"
~~~
