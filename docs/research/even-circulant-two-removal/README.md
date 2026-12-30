# An obstruction to two-vertex deletion with arc insertion

For every $d\ge6$, there is a loopless $d$-regular digraph on $2d$ vertices such that every two-vertex deletion leaves a survivor of indegree $d$. Inserting missing arcs after such a deletion cannot produce a $(d-1)$-regular digraph.

Use vertices modulo $2d$ and arcs $x\to x+s$ for

$$
s\in\{1,\ldots,d-2,d,d+1\}.
$$

The $d$ shifts are distinct and nonzero. Each vertex has exactly $d$ successors and $d$ predecessors. By translation it suffices to delete $0,b$, where $1\le b<2d$. The set of nonzero missing offsets is

$$
M=\{d-1\}\cup\{d+2,d+3,\dots,2d-1\}.
$$

If $u,w\in M$ and $u-w\equiv b\pmod{2d}$, vertex $u$ survives because $u,w$ are nonzero. Neither deleted vertex points to it. The differences within the interval of $M$ include $1,\ldots,d-3$. Subtracting $d-1$ from this interval gives $3,\ldots,d$. These ranges cover $1,\ldots,d$ because $d\ge6$, and their negatives cover the other nonzero residues modulo $2d$.

Lean checks regularity and the survivor for every integer $d\ge6$. The final theorem quantifies over every relation on the surviving vertices that keeps their original arcs and shows a surviving indegree at least $d$. The executable replay checks every ordered deletion pair and both degrees at $d=6,7,8,9$. For example, at degree six, deleting $0,1$ leaves vertex $9$ with all six incoming arcs. A reduction that also removes original arcs or uses separately packed cycles remains possible. [Lean source](lean/EvenTwoRemoval.lean) · [Observed output](check_even_two_removal.log)

## Replay

~~~sh
sh replay.sh "$pinned_lake_environment" "$fresh_work"
rustc --edition=2021 -D warnings check_even_two_removal.rs -o check_even_two_removal
./check_even_two_removal
~~~

The Codex GPT-6 older-literature agent found the explicit shift set, proved the general obstruction and formalized it. Original additions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Related tournament split](../regular-tournament-seventeen-split/README.md)
