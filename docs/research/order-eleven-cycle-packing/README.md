# Cycle-packing bounds on eleven vertices

Every loopless regular digraph on eleven vertices without parallel arcs satisfies the conjectured arc-disjoint cycle bound. The proof below gives ten cycles at degree four and fifteen at degree five. The complement identity then gives 21 cycles at degree six. The original result through degree three and its complementary cases cover the other degrees.

## Short cycles

In a balanced oriented graph on eleven vertices, 25 arcs force
a directed cycle of length at most four. The shortest-cycle
normalization and crossing masks are as in the twelve-vertex
case, with one fewer outside vertex.

For a shortest cycle of length five, the six outside vertices
form a DAG, contain a shortest chordless five-cycle, or form
a bare six-cycle. The replay examines all 32,768 subsets of
forward arcs in a topological order, all 243 orientation choices
of pairs adjoining a fixed outside five-cycle, and the bare
six-cycle. At the prescribed threshold no balanced crossing
sets satisfy the short-cycle constraints.

For a shortest cycle of length six, the five outside vertices
form a DAG. The degree-size bounds and exact crossing masks rule
out 23 or more arcs. For length seven the
four-vertex outside DAGs give at most 22 arcs even with just
crossing sizes. If the shortest cycle has length eight or more,
there are at most three outside vertices, and the chord and
degree bound is $g+3(11-g)+\binom{11-g}{2}\le20$.

These bounds give a directed cycle of length at most five at
23 arcs. When the shortest cycle has length eight, the eight
topologically ordered outside DAGs on three vertices give at
most 18 arcs. At length nine or more the chord and degree
count above gives at most 16 arcs. Therefore 19 arcs force
a cycle of length at most seven.

## Four, five and six cycles in a balanced remainder

The earlier local reconnection argument applies with eleven
vertices. If a maximum cycle packing has just two cycles, then
$n_2\le n_1$, so the graph has at most $\lfloor3\cdot11/2\rfloor=16$
arcs. For three cycles, $n_3\le n_1$ gives at most $2\cdot11=22$
arcs. Thus at least 17 arcs give three cycles and at least 23
give four.

If a graph has at least 26 arcs, find a cycle of length at most four.
If the remainder has at least 23 arcs it gives four further
cycles. Otherwise the chosen cycle is a four-cycle and the
remainder has 22 arcs. If that remainder has a cycle of length
at most five, deleting it leaves at least 17 arcs and three
further cycles, again giving five total. In the remaining case
the residual graph has 22 arcs and girth at least six.
The corresponding finite replay exhausts the balanced residuals.
For girth six, it enumerates the $2^{10}$ possible outside DAGs
and their crossing sets, verifies that the six actual realizations
have exactly 22 arcs, and checks all 1,320 four-cycles that can
be added on missing pairs. The girth-seven search has zero
realizations at 22 or more arcs, and girth at least eight has
at most 18 arcs. No added four-cycle gives a triangle-free
extension, while any triangle in
the 26-arc graph would leave at least 23 arcs and four further
cycles. Hence 26 arcs force five cycles. At 30 arcs a cycle
of length at most four leaves at least 26 arcs, giving six.

## Degree four

Deleting $b$ digons leaves a balanced oriented graph of
maximum degree at most four with $44-2b$ arcs. If $b=0$,
then at either 44 or 41 arcs some vertex $v$ has degree four.
If there is no triangle, there is no arc from the four
out-neighbors to the four in-neighbors of $v$. The two other
vertices can each send at most four arcs into the in-shore.
Its total indegree is at most $\binom42+8=14$. Reversing
gives the same bound for the sum of outdegrees on the out-shore.
Balance and the degree limit at the other three vertices give
at most $14+14+12=40$ arcs, a contradiction. Two triangle
deletions therefore leave 38 arcs. Delete three cycles of length
at most four to leave at least 26 arcs and five further cycles.

For $b=1,2,3,4$, delete $5-b$ successive cycles of length at
most four. At least $44-2b-4(5-b)=24+2b\ge26$ arcs remain,
giving another five cycles. For $b=5,6,7,8,9$, the remainder
has respectively 34, 32, 30, 28 or 26 arcs and supplies the
required $10-b$ cycles. With $b\ge10$ take the digons.

## Degree five

In a balanced oriented graph on eleven vertices, a vertex
of degree five is adjacent to every other vertex. Its in-
and out-shores partition the other ten. The number $e$ of
arcs from the out-shore to the in-shore equals the number
of triangles at this vertex. Internal arcs of each shore
contribute at most ten. Balance gives the bound
$m\le25+2e$ on the total arc count $m$. In particular any
degree-five vertex lies on a triangle once $m\ge26$.

Let $Q$ be the set of degree-five vertices, with $q=|Q|$.
A fixed vertex of $Q$ lies on at most $\lfloor(q-1)^2/4\rfloor$
triangles entirely in $Q$. The other $q-1$ vertices in $Q$
are divided between its in- and out-shores, and each such
triangle uses one vertex from each. If $q=2$, at most five
triangles through either degree-five vertex use the other
one, since each such triangle uses their common arc and the
out-neighborhood of its head has size five.

There are two further ways to find a triangle using at most
one vertex of $Q$. For $x\notin Q$, let $I(x)$ be the set of
vertices in $Q$ that send an arc into $x$. The vertices of $Q$
are adjacent to every other vertex. If there is no triangle
using exactly one vertex of $Q$, every arc $x\to y$ outside
$Q$ has $I(x)\subseteq I(y)$. Balance gives the outside
outdegree minus indegree at $x$ as $2|I(x)|-q$.
Summing $|I(y)|-|I(x)|$ over the outside arcs gives the
nonnegative quantity

$$
-\sum_{x\notin Q}|I(x)|(2|I(x)|-q)
=-\frac12\sum_{x\notin Q}(2|I(x)|-q)^2,
$$

since $\sum_{x\notin Q}(2|I(x)|-q)=0$. Thus all $I(x)$
have size $q/2$. If $q$ is odd and there is a vertex outside
$Q$, this gives a contradiction. If $q$ is even, each outside
arc has equal $I$ at its endpoints, so the outside graph is a
disjoint union of balanced induced subgraphs on the classes
with the same $I$.

We use the even case for $q=4$ at 42 or more arcs, and for
$q=6$ at 48 arcs. If $q=4$, each of the classes has at most
five vertices because any fixed member of its nonempty $I$
sends an arc to the whole class and has outdegree five.
If there is also no triangle entirely outside $Q$, a nonempty
class of size at most five either has no arcs or has a shortest
cycle of length four or five. Such a cycle has no chord. In
the four-cycle case there can be only one outside vertex in
the class, and it has no crossing arcs because each vertex
on the cycle is already balanced on the cycle and opposite
arcs are absent. Thus any class with arcs has at most five
arcs and has at least four vertices. With seven vertices
outside $Q$, there can be at most one such class. But at
42 or more arcs there are at least $42-4\cdot7-\binom42=8$
outside arcs, a contradiction. If $q=6$ and $m=48$, there
are exactly $48-6\cdot5-\binom62=3$ outside arcs. A balanced,
nonempty graph with three arcs must contain a triangle,
providing a triangle entirely outside $Q$.

### Smaller nonzero digon counts

After deleting $b$ digons, at least $11-2b$ vertices still
have degree five. Removing a triangle reduces the number
of degree-five vertices by the number of such vertices
on the triangle.

For $b=2$, start at 51 arcs with at least seven degree-five
vertices. With exactly seven, parity chooses a triangle meeting
just one degree-five vertex. With exactly eight, a degree-five
vertex lies on at least 13 triangles, of which at most 12
are entirely in $Q$. With at least nine, any triangle
preserves at least six degree-five vertices. The 48-arc
remainder thus has $q\ge6$. If $q=6$, the outside class count
above gives a triangle using at most one degree-five vertex.
If $q=7$, use parity, and if $q\ge8$, any triangle suffices.
At 45 arcs the remainder therefore has $q\ge5$. If $q=5$,
use parity. If $q=6$, a degree-five vertex lies on at least
ten triangles, of which at most six are entirely in $Q$.
If $q\ge7$, any triangle suffices. At 42 arcs the remainder
therefore has $q\ge4$. If $q=4$, use the outside class count.
If $q=5$, use parity, and if $q\ge6$, any triangle suffices.
At 39 arcs there remain at least three degree-five vertices.
If $q=3$, use parity. If $q=4$, a degree-five vertex lies on at
least seven triangles and at most two are entirely in $Q$.
If $q\ge5$, any triangle suffices. At 36 arcs there remain
at least two degree-five vertices. In the $q=2$ case,
at least six triangles through a specified degree-five vertex
allow a choice omitting the other. For $q=3$, use parity,
and for $q\ge4$ any triangle suffices. At 33 arcs at least
one degree-five vertex remains, supplying a seventh triangle.
The last 30 arcs give six more cycles.

For $b=3$, the 49-arc residual graph has $q\ge5$. If $q=5$,
use parity. If $q=6$, a degree-five vertex lies on at least
twelve triangles, of which at most six are entirely in $Q$.
If $q\ge7$, any triangle suffices. At 46 arcs there are
at least four degree-five vertices. If $q=4$ use the outside
class count; if $q=5$, use parity; and if $q\ge6$ any triangle
suffices. At 43 arcs there remain at least three degree-five
vertices. If $q=3$ use parity. If $q=4$, at least nine
triangles through a given degree-five vertex allow a choice
with at most two degree-five vertices because at most two
of those triangles lie entirely in $Q$. If $q\ge5$, any
triangle suffices. At 40 arcs there remain at least two
degree-five vertices. If $q=2$, the at least eight triangles
through one such vertex allow a choice omitting the other.
If $q=3$, use parity, and if $q\ge4$, any triangle suffices.
The remaining degree-five vertex at 37 arcs supplies the
fifth triangle. At 34 arcs, delete two cycles of length at
most four and then use five cycles in the final 26 or more arcs.

For $b=4$, the 47-arc residual graph has $q\ge3$. If $q=3$,
use parity. If $q=4$, at least eleven triangles through a
degree-five vertex allow a choice with at most two degree-five
vertices because at most two lie entirely in $Q$. If $q\ge5$,
any triangle suffices. At 44 arcs there remain at least two
degree-five vertices. If $q=2$, at least ten triangles through
one allow a choice omitting the other. If $q=3$, use parity,
and if $q\ge4$, any triangle suffices. There is now a
degree-five vertex at 41 arcs, supplying a third triangle.
At 38 arcs, delete three cycles of length at most four and
use five cycles in the final 26 or more arcs.

### Other digon counts

For five digons, the 45-arc remainder has a degree-five
vertex because $45>4\cdot11$. Delete one triangle.
From 42 arcs remove four cycles of length at most four.
The four deletions start at at least 42, 38, 34 and
30 arcs and leave at least 26 arcs. These give five
further cycles, for ten cycles after the digons are removed.

For six or seven digons start with 43 or 41 arcs, respectively.
Delete four short cycles at six digons and three at seven
digons, using the 25-arc threshold. At six digons the remainder
has at least 27 arcs, giving five more cycles. At seven digons
it has at least 29 arcs, so four more cycles would suffice.
In fact those 29 arcs give at least five cycles.

| Digons | Initial residual arcs | Cycles deleted first | Remaining arcs | Further cycles needed |
| ---: | ---: | :--- | ---: | ---: |
| 8 | 39 | three of length at most four | at least 27 | 4 |
| 9 | 37 | one of length at most four | at least 33 | 5 |
| 10 | 35 | none | 35 | 5 |
| 11 | 33 | none | 33 | 4 |
| 12 | 31 | none | 31 | 3 |
| 13 | 29 | none | 29 | 2 |
| 14 | 27 | none | 27 | 1 |

With at least fifteen digons, use the digons themselves.
With zero digons, the graph is a regular tournament and the
earlier degree-five split and ten-vertex result apply.
Exactly one digon is impossible. For each vertex the original
number of incident missing pairs equals the number of incident
digons because the degree sum is ten on eleven vertices.
If there were only one digon, the two endpoints would be
the only vertices with missing pairs. Their common pair is
occupied by the digon, contradicting the missing degree.
[Degree-five tournament reduction](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8223864629) · [Ten-vertex result by auricautolive-cell](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8208249962)

## Degree six

The loopless complement of a 6-regular digraph on eleven vertices
is 4-regular. Their one-way parts reverse one another, and the
6-regular digraph has eleven more digons since the total arc
counts differ by 22. The complement identity transfers the
ten-cycle guarantee to a 21-cycle guarantee. [Complement identity](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2)

At order eleven, degrees at least seven correspond under the same
identity to complement degrees at most three. The original theorem
of Alon, McDiarmid and Molloy gives the conjectured bound through
degree three. [Alon–McDiarmid–Molloy, Theorem 1](https://web.math.princeton.edu/~nalon/PDFS/cycles6.pdf#page=1)

## Replaying the finite checks

~~~sh
sh replay.sh "$fresh_work"
~~~

The proof of the short-cycle bounds uses the labeled shortest
cycle and crossing sets from the previous twelve-vertex analysis.
The 26-arc argument applies the earlier local reconnection
lemma and uses a finite search for balanced 22-arc remainders and
their extensions. The example replay constructs four 5-regular
digraphs with two, three, four and five digons. It checks the
triangle selection, both degrees and a complete arc partition
for each one. [Twelve-vertex analysis](../order-twelve-many-digons/README.md) · [Replay outputs](verification.tsv) · [Example partitions](check_examples.log)

The Codex GPT-6 older-literature agent developed the eleven-vertex
counts and the deletion arguments. Original additions are available
under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
