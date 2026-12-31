# Six-regular cycle packing on nineteen vertices

Every loopless six-regular digraph without parallel arcs on nineteen vertices has twenty-one pairwise arc-disjoint simple directed cycles. Its loopless complement gives seventy-eight cycles at degree twelve. The [previous order-nineteen result](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8242883225) covers all digon counts except three, and the [residual triangle argument](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8243089543) covers graphs with exactly three digons and a triangle avoiding their arcs. The proof below covers every graph with exactly three digons.

## Equality in the three-cycle reconnection bound

Let $H$ be a balanced orientation on an odd number $n\ge5$ of vertices with $2n$ arcs. If a maximum packing has at most three cycles, $H$ is 2-regular.

The [reconnection lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b17935b1286b59f13bebdfaf8e8bec51ccadc157/docs/research/order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition) gives at least three cycles and says each vertex of degree three has an outgoing arc to a vertex of degree one. Applying it in the reversed graph gives an incoming arc from a vertex of degree one as well. A maximum packing covers all arcs, so no vertex has degree exceeding three. The chosen degree-one successors are distinct, and so are the chosen predecessors. If $n_j$ is the number of vertices of degree $j$, we have $n_3\le n_1$ and $2n=n_1+2n_2+3n_3$. Thus $n_0=0$ and $n_1=n_3$. In particular each degree-one vertex $z$ is on a path $p\to z\to q$ with $p,q$ of degree three, and this pairs their outgoing and incoming arcs to the degree-one vertices bijectively.

If $q\to p$ exists, delete the directed triangle $p,z,q$. At least $2n-3$ arcs remain on at most $n-1$ vertices, exceeding $3(n-1)/2$. The reconnection bound for two cycles supplies at least three more cycles, a contradiction. If neither arc between $p,q$ exists, replace the path $p\to z\to q$ by $p\to q$ and omit $z$. The resulting balanced orientation has $2n-1>2(n-1)$ arcs, hence packs at least four cycles. Replacing the new arc by the former two-arc path lifts the packing. The endpoints are distinct because the original orientation has no digon, and the omitted vertex is used only by the replacement path.

We may assume that every path $p\to z\to q$ of this form has an arc $p\to q$. If any degree-three vertices exist, these shortcut arcs form a directed permutation on the degree-three vertices. Each cycle of that permutation gives two arc-disjoint cycles, one using the shortcut arcs and the other using the paths through the distinct degree-one vertices. Two permutation cycles already give four cycles. If there is just one, delete the two resulting cycles. A vertex of degree two exists because $n$ is odd and $n_1=n_3$. It is untouched by these two deletions, so a cycle decomposition of the balanced remainder supplies at least two more cycles through it. This also contradicts maximality. Hence $n_1=n_3=0$ and $H$ is 2-regular.

Consequently a balanced orientation with exactly 38 arcs on nineteen vertices packs four cycles unless it is 2-regular and has no cycle of length at most nine. Indeed, deleting a cycle of length at most nine would leave at least 29 arcs, more than $3\cdot19/2$, giving three more cycles by reconnection.

## Five cycles from 45 arcs

A balanced orientation on nineteen vertices with maximum common degree at most six and at least 45 arcs packs five arc-disjoint simple directed cycles. For at least 46 arcs, use the [seven-cycle threshold](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8243089543), then use the reconnection lemma on the at least 39 remaining arcs.

At exactly 45 arcs the same normalized formulas with threshold 45 give a cycle of length at most seven. The maximum common degree is at least three. All choices for its value and the normalized root width are verified in the [finite case list](cases.tsv). If the shortest cycle has length at most six, deleting it leaves at least 39 arcs and gives the result.

Let $C$ be a shortest cycle of length seven. Suppose the orientation has no packing of five cycles. Its 38-arc remainder after deleting $C$ must be 2-regular with no cycle of length at most nine, by the odd-order equality argument. The original orientation therefore has degree three exactly on $C$, and degree two elsewhere. Any other seven-cycle using a vertex outside $C$ omits at least one vertex of $C$. Deleting that other cycle leaves 38 arcs and an untouched degree-three vertex, which gives four more cycles by the equality argument. Thus every seven-cycle must stay inside the original seven vertices.

The [formula for this final configuration](ResidualEquality.rs) labels $C$ first in cyclic order. It fixes its arcs in the full orientation, excludes their unordered pairs from the remainder, and sets each incoming and outgoing degree of the remainder to two. It forbids cycles through length nine in the remainder, cycles through length six in the full orientation, and seven-cycles through any of the other twelve vertices. For the last constraint it forbids pairs of opposite walks with the indicated total length, starting at any vertex outside $C$. This preserves every proposed example because the full orientation has no shorter cycle. A shortest closed walk of length at most seven through a specified vertex must be a simple cycle if the whole graph has no shorter cycle. Lexicographic minimization on the twelve remaining labels preserves all these constraints. The formula is unsatisfiable.

Lean 4.35.0 Std verified all nineteen LRAT certificates against their exact DIMACS inputs. The packaged generators reproduce the inputs. [Cases](cases.tsv) · [Input hashes](sha256.txt) · [Verification records](verification.tsv)

## Three digons

Remove the three digons to obtain a balanced orientation with 108 arcs and maximum common degree at most six. Use the [known thresholds](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8242883225) $86\to4$, $69\to5$, $58\to6$ and $51\to7$ for thirteen successive shortest-cycle deletions. The lower bounds before deletion are $108,104,100,96,92,88,84,79,74,69,64,58,52$. At least 45 arcs remain. The preceding argument supplies five more cycles, giving twenty-one with the three digons and thirteen deletions. The [Lean replay](NineteenComplete.lean) checks the equality counts, the thresholds used in this schedule and the final arc count. The graph arguments and the reductions to formulas are given above.

The Codex GPT-6 older-literature agent developed the odd-order equality argument and verified the final case. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

~~~sh
sh replay-cnf.sh "$cadical" "$lean" "$fresh_cnf_output"
sh replay-lean.sh "$topic_git_checkout" "$topic_mathlib_environment" "$fresh_lean_output"
~~~
