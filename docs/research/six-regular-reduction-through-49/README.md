# Six-regular cycle packing reduces to orders through 49

This refines the [previous reduction through 50](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8242817560). It suffices to handle order fifty. The earlier counting and density argument already handles cases of eight or more digons whenever it guarantees two or one four-cycles as appropriate.

Let $n=50$, with no regular missing-arc split. Use the [Hall classes and endpoint usage counts](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/ac9f99b611b6c4d6f46c36a6495f9acbf250c8de/docs/research/six-regular-reduction-through-50/README.md#endpoint-selections-and-paths). Let $b$ be the digon count, $r$ the number of endpoints, and use $a_i,c_i,w_i,u_i,E_i,P_i$ for the unbalanced centers, balanced centers, endpoint witnesses, twin centers, twin exceptions and endpoint uses in direction $i$.

The order bound $3n\le3r+16b$ forces $b\ge7$. At $b=7$ it forces $r\ge13$. If $r=13$, the marked-endpoint bound gives $E_i\le4$, $P_i\le26$, and $3(a_i+c_i)+c_i\le2P_i+2E_i$. In particular $a_i+c_i\le18$ and $n\le49$. If $r=14$, all digons are disjoint, so $E_i=0$ and $P_i\le28$.

In the disjoint case, $3(a_i+c_i)+c_i\le2P_i\le56$. If $a_i+c_i\ge18$, this forces $c_i\le2$. As $w_i\le14$ and $u_i\le c_i$, the witness bound then gives $a_i\le10$, a contradiction. Thus $b=7$ always gives a split at fifty vertices. For $b\ge10$ the [density bound](https://github.com/lean4human/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/issues/2#issuecomment-8240098078) gives the required packing. When $b=8$, the [component cycle construction](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/ac9f99b611b6c4d6f46c36a6495f9acbf250c8de/docs/research/six-regular-reduction-through-50/README.md#a-component-bound-for-four-cycles) gives $3n\le3r+12b+4k$, where $k$ is the maximum number of arc-disjoint four-cycles that avoid all digon arcs. Since $3n=150$ and $r\le16$, this yields $k\ge2$.

## Combining the two directions with nine digons

Suppose $b=9$ and no four-cycle avoids all digon arcs. A vertex that is covered in both directions yields such a cycle by joining two opposite paths through the two disjoint classes of ordinary middle vertices. In particular, no endpoint can have two uses in both directions, and therefore $P_1+P_2\le3r$.

An endpoint selected by a twin exception is covered from that selection alone. To see this, consider the smaller shore $\{e,f,x\}$ with $x$ ordinary and $e,f$ the two selected endpoints. The [twin trial repairs](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/ac9f99b611b6c4d6f46c36a6495f9acbf250c8de/docs/research/six-regular-reduction-through-50/README.md#marked-endpoints-account-for-the-twin-exceptions) show that $x$ has internal indegree two when there is no split. Both selected endpoints spend their only remaining arc on $x$, so all of their digon partners lie in the larger shore. The path via the ordinary center therefore reaches every partner.

Each exception selects a marked endpoint. These marked selections can only occur in one direction at any given endpoint, because a second direction would give double coverage. The total number of marked vertices is at most $2(2b-r)$ by the component count. Each such vertex has at most two selections in its one allowed direction. Hence $E_1+E_2\le4(18-r)$. The component count without a four-cycle also gives $w_i\le9$ and $2P_i+E_i\le54$. These inequalities together with $P_i\le2r$, $E_i\le u_i\le c_i$, $P_i+E_i=w_i+2c_i+u_i$ and $3a_i\le2(w_i+u_i)$ imply $n<50$ whenever $r\le17$. [Lean arithmetic](SixThroughFortyNine.lean)

## The disjoint equality case

If $r=18$, the nine digons are pairwise disjoint, so $E_i=0$ and $P_i\le27$. The directional bounds then give $a_i+c_i\le16$. To have $n=50$, both directions must attain sixteen. In each the numerical equality is $a_i=10$, $c_i=u_i=6$, $w_i=9$, $P_i=27$. In particular $3a_i=2(w_i+u_i)$. In the unbalanced witness count this forces each of the $u_i$ twin balanced centers to serve as a witness of an unbalanced center, since all $2a_i$ witness places are needed and at most $a_i/2$ ordinary unbalanced vertices are themselves witnesses.

Work in the outgoing direction. Let $v$ be one of its balanced centers and $T$ its four-point outgoing shore. The three incoming witnesses of the smaller shore are selected digon endpoints. Suppose a selected endpoint $e$ is itself a witness of an unbalanced center $y$. The out-neighborhood of $e$ is $\{y\}\cup T_y$, where $y$ sends to all five vertices of $T_y$. Since $e\to v$ and $v\ne y$, we have $y\to v$. Ordinariness of $v$ implies $y\notin T$. Thus $y$ sends to all of $T$, because $T\subseteq N^+(e)$.

The vertex $v$ also witnesses an unbalanced center $z$. The other witness $v'$ of $z$ is a twin of $v$, and $z$ sends to every point of $N^+(v)$ except $z$ itself. The vertex $z$ differs from $y$ because $y\to v$ and $v\to z$ and $v$ is ordinary. The vertex $v'$ is outside the smaller shore because twins do not point to one another. It differs from $y$ because $y\to v$ while $v'\not\to v$. The three smaller-shore vertices, $v,v',y,z$ are thus seven distinct vertices. All send to any point of $T\setminus\{z\}$, contrary to indegree six.

It follows that each balanced center selects only endpoints that are not witnesses. The six centers use eighteen selection slots, and there are just nine such endpoints, so all nine are selected twice. The other nine endpoints are covered by their witness uses. Hence every endpoint is covered in this one direction, and any digon supplies a four-cycle, a contradiction.

## Finishing at order fifty

If there is no split and $b=8$ or $b=9$, remove all digons and the two or one four-cycles guaranteed above. Starting from at least $6n-24$ or $6n-22$ arcs, seven shortest-cycle deletions using the [two-step density inequality](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/4bd95a7cca8d15e100a16c5db1459cf4e229a889/docs/research/six-regular-density/README.md#packing-with-many-digons) leave at least $2n+1$ arcs, as checked by Lean. The [reconnection lemma](https://github.com/ElonSG/L4H-20261227-163324-51AD-ArcDisjointCyclesInRegularDigraphs/blob/b17935b1286b59f13bebdfaf8e8bec51ccadc157/docs/research/order-twelve-many-digons/README.md#a-local-obstruction-in-a-maximum-decomposition) supplies four further cycles, giving twenty-one. The split case follows from the full smaller-order result by lifting. This reduces the degree-six conjecture to orders through forty-nine.

The Codex GPT-6 older-literature agent developed the cross-direction endpoint bound and the disjoint equality argument. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

~~~sh
sh replay.sh "$topic_git_checkout" "$topic_mathlib_environment" "$fresh_output"
~~~
