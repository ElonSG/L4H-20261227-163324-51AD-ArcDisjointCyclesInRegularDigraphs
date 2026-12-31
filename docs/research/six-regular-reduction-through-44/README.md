# Six-regular cycle packing reduces to orders through 44

This improves the [reduction through 48](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8243802566) by treating orders forty-five through forty-eight. Assume there is no regular missing-arc split. Use the [Hall classes and notation](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/ac9f99b611b6c4d6f46c36a6495f9acbf250c8de/docs/research/six-regular-reduction-through-50/README.md#endpoint-selections-and-paths) $A_i,C_i$ with sizes $a_i,c_i$, digon count $b$, endpoint count $r$, endpoint witnesses $w_i$, twin centers $u_i$, exceptions $E_i$ and endpoint uses $P_i$.
## The unbalanced witness count

Work in the outgoing direction, where $A_1$ has Hall shore sizes $(2,5)$ and $C_1$ has $(3,4)$. An $A_1$ center $v$ has two witnesses with common out-neighborhood $\{v\}\cup T_v$, where $T_v$ is its five-point outgoing Hall shore. The center points to all of $T_v$. Different $A_1$ centers have disjoint witness sets. Each witness is either an endpoint, an $A_1$ vertex or a $C_1$ vertex with an out-twin. The [internal witness arcs between $A_1$ vertices](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/3977ce3181c8840a72726a2bd2ab510afe4c39a1/docs/research/six-regular-two-digons/README.md#counting-the-two-hall-directions) form a matching.

Suppose $x$ is a $C_1$ witness of an $A_1$ center $v$ and $y$ its other witness. Then $N^+(x)=N^+(y)=\{v\}\cup T_v$. If $y$ is in $A_1$, the four outgoing targets $T_x$ of $x$ and the five outgoing targets $T_y$ of $y$ have a common point in $T_v$. That point receives from $v,x,y$ and all of the smaller-shore vertices of $x$ and $y$. Both smaller shores omit $v,x,y$ by ordinariness and the twin neighborhoods. The shores are disjoint: each vertex in the smaller shore of $y$ has out-neighborhood $\{y\}\cup T_y$, which omits $x$, whereas the smaller shore of $x$ points to $x$. This gives eight predecessors.

If $y$ is in $C_1$, there is again a common point of $T_x,T_y,T_v$. Its incoming arcs from $v,x,y$ and the two three-point smaller shores force the smaller shores to be the same set $S$. The vertices in $S$ point to $x,y$ and all of $T_x\cup T_y$, and $x,y$ lie outside both target sets because they are twins. Degree six forces $T_x=T_y=T$ and $N^+(s)=\{x,y\}\cup T$ for every $s\in S$. At a vertex $t\in T\cap T_v$, the six incoming vertices are precisely $v,x,y$ and $S$. Each point of $T\cap T_v$ has the same six predecessors, so $N^+(t)$ avoids $T\cap T_v$. It also avoids the ordinary vertices $v,x,y$, each of which points to $t$. Since $T\subseteq\{v\}\cup T_v$, it avoids all of $T$. In the missing-arc matching at $t$, each of the rows $v,x,y$ thus has at most three forbidden columns: its successors include at least the three points in $T\cap T_v$ and its diagonal is absent. Match those rows greedily. The rows $S$ forbid only diagonals among the three remaining columns, so they can be matched as well. This is a split.

Finally, an $A_1$ center $y$ with a $C_1$ witness $x$ cannot be an internal witness of another $A_1$ center $v$. Write $x'$ for the other witness of $y$ and $y'$ for the other witness of $v$. The inclusions $T_y\subseteq\{v\}\cup T_v$ and $T_x\subseteq\{y\}\cup T_y$ put at least two vertices of $T_x$ in $T_y\cap T_v$. Such a point receives from $v,y,y',x,x'$ and the three smaller-shore vertices of $x$. The five named predecessors are distinct by the disjoint witness sets and ordinariness. Of these, only $v$ may be in the smaller shore of $x$. The vertex $y$ cannot point back to its ordinary predecessor $x$. The twin $x'$ of $x$ cannot point to $x$. The vertex $y'$ omits $x$ because $N^+(y')=N^+(y)$ and $y$ omits $x$. The row $x$ is excluded by looplessness. Even if $v$ belongs to that smaller shore, there are seven predecessors.

Consequently the targets of the $C_1$ witnesses are distinct $A_1$ vertices outside the internal matching. With $t$ internal witness arcs and $z$ witnesses in $C_1$, we have $2t+z\le a_1$, $2a_1=w_1+t+z$ and $z\le u_1$. Thus $3a_1\le2w_1+u_1$. Reversing the graph gives the same inequality for direction two.

## The four-cycle count

Let $k_i$ count the four-cycles in the [directional component construction](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/ac9f99b611b6c4d6f46c36a6495f9acbf250c8de/docs/research/six-regular-reduction-through-50/README.md#a-component-bound-for-four-cycles). Write $N_i=a_i+c_i$. Our bound and $E_i\le u_i\le c_i$ imply
```
6N_i ≤ 3P_i + w_i + 2E_i
12N_i ≤ 20b + 14k_i + E_i.
```
The second inequality uses $2P_i+E_i\le6b+4k_i$ and $w_i\le b+k_i$. Summing and using $E_i\le4(2b-r)$ gives
```
12n ≤ 56b + 4r + 14(k_1+k_2) ≤ 64b + 14(k_1+k_2).
```

The two directional collections are mutually arc-disjoint. At orders forty-five through forty-eight there are at least four four-cycles for seven digons and at least three for eight digons. For seven digons this follows from $12n\le64b+14(k_1+k_2)$, and the same bound gives three for eight digons at orders forty-six through forty-eight. At $n=45,b=8$, suppose $k_1+k_2\le2$. The sharper inequality $12n\le56b+4r+14(k_1+k_2)$ forces $r=16$, so all eight digons are isolated and $E_1=E_2=0$. Then $P_i\le3b+k_i$ and $w_i\le b+k_i$, so $6N_i\le 10b+4k_i$. Summing gives $6n\le32b+4(k_1+k_2)\le264$, contradicting $6n=270$.

## Nine digons and the uses of covered endpoints

Assume there is no four-cycle avoiding the digon arcs. In either direction, let $s$ count endpoint witnesses used only once. An unbalanced center has at most one ordinary witness, as proved above and by the fact that the internal unbalanced witness arcs form a matching. Each center with an ordinary witness $y$ has an endpoint witness $e$ alongside it. Write $v$ for the center and $T_v$ for its five-point outgoing shore. The endpoint $e$ cannot be selected at a balanced center $x$. Indeed $e\to x$ would give $x\in T_v$. The four outgoing targets of $x$ would be exactly $T_v\setminus\{x\}$, since they lie in $N^+(e)=\{v\}\cup T_v$, exclude $x$ by looplessness and exclude $v$ by ordinariness. The three vertices $v,y,e$ would all point to $x$ and those four targets. This would give a smaller Hall shore at $x$ containing just one endpoint, contrary to the [earlier balanced-shore bound](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/ac9f99b611b6c4d6f46c36a6495f9acbf250c8de/docs/research/six-regular-reduction-through-50/README.md#the-smaller-balanced-shore-has-at-least-two-endpoints). Hence the endpoint witness $e$ is used once. Distinct centers have distinct witnesses, so there are at most $s$ ordinary witnesses and $2a_i\le w_i+s$.

Count endpoint uses with one extra unit for each of the $s$ witnesses. Each endpoint has weight zero, one or two. An endpoint of weight two is covered, since it is either a witness or has two selections. Two adjacent covered endpoints would give a four-cycle by joining their paths in opposite directions through ordinary middles. Thus the weight-two endpoints form an independent set in the undirected graph of digons.

In a digon component with $h$ edges, the total weight is at most $3h$.

- For an isolated edge, the two endpoints cannot both have weight two, giving weight at most three.
- For a star with $h\ge2$ leaves, a center of weight zero allows at most $2h$ total weight. A center of weight two is covered, so each leaf has weight at most one and the total is at most $h+2$. If the center has weight one it has one selection, giving paths to all but at most one leaf. All leaves reached this way have weight at most one, or they would supply a four-cycle. Thus the total is at most $1+(h-1)+2=h+2$. In both positive-center cases $h+2\le2h$.
- In every other component let $v$ be the number of vertices and $d$ a maximum matching size. At most $v-d$ vertices are independent, so the weight is at most $2v-d$. If the component has a cycle then $v\le h$ and the bound is at most $2h$. Otherwise it is a tree that is not a star, so $v=h+1$ and $d\ge2$, again giving at most $2h$.

Summing yields $P_i+s\le3b$. Substitute $P_i+E_i=w_i+2c_i+u_i$ and $E_i\le u_i$ to obtain $2(a_i+c_i)\le3b$. For $b=9$, each direction contributes at most thirteen ordinary vertices. Therefore $n\le18+13+13=44$. In particular all orders forty-five through forty-eight with nine digons and no split have a four-cycle disjoint from the digon arcs.

## Cycle deletion at orders forty-five through forty-eight

The [prior order bound](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/ac9f99b611b6c4d6f46c36a6495f9acbf250c8de/docs/research/six-regular-reduction-through-50/README.md#endpoint-selections-and-paths) forces a split when $b\le6$. For seven, eight or nine digons, delete the digons and respectively four, three or one of the four-cycles proved above. Then apply the [two-step density bound](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/4bd95a7cca8d15e100a16c5db1459cf4e229a889/docs/research/six-regular-density/README.md) six, six or seven times, respectively, to leave at least $2n+1$ arcs. The [reconnection lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b17935b1286b59f13bebdfaf8e8bec51ccadc157/docs/research/order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition) gives four residual cycles. With ten or more digons the density bound already gives the packing at these orders. In a split case a packing from the previous order lifts. Induction now gives the reduction through forty-four.

[Lean replay](SixThroughFortyFour.lean) checks the witness arithmetic, the directional and joint bounds, and all deletion schedules. The graph arguments are given above. The Codex GPT-6 older-literature agent developed the witness refinement and the covered-endpoint counting argument. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

~~~sh
sh replay.sh "$topic_git_checkout" "$topic_mathlib_environment" "$fresh_output"
~~~
