# No causal choice of a changing child, even at arbitrary falls

Let $b\ge3$, $D=b-1$, $m$ its odd part, $s=s_b$, $e\ge0$ fixed, $L(x)=s(x)+e$ and $T_e(x)=x+L(x)$. Use nonnegative $x$ with $x+e>0$. A phase modulo $D$ is stable if $2^{\nu_2(D)}\mid x+e$. A label is the doubling cycle of $x+e\bmod m$.

Let $c$ be any binary coloring invariant under $T_e$, for example one meeting class against its complement. Call the edge from $x$ to $x+D$ active if the two colors differ. Put
$$
 k=k(x)=\text{number of carries in adding }D,\qquad
 T_e(x+D)-T_e(x)=(2-k)D .
$$
Write $w=\min(T_e(x),T_e(x+D))$. The children are the edges with left endpoints $w+jD$, $0\le j<|2-k|$. Let $J(x)$ be the indices of the active children. An active edge has $J(x)\ne\varnothing$. At $k=0$ exactly one of its two children is active. At $k=1,3$ there is only one child. At $k=2$ activity is impossible.

[ActiveEdges](ActiveEdges.md) allows bounded look ahead but restricts the number of available indices at falls. Here we remove the latter restriction. The observation includes all step lengths up to the right endpoint on a long interval, including **both current step lengths**. There is no bound on how many different indices the rule may use at one carry height.

## 1. The obstruction

Suppose two starts of one label have different colors. For a sufficiently large integer $M$ put
$$
 \begin{aligned}
 H&=2+e+D\lceil\log_b(M+2)\rceil,\qquad h=\log_b H,\\
 a&=\lfloor H b^{-20 h^{3/4}}\rfloor,\qquad
 K=\lfloor H b^{-h^{1/2000}}\rfloor,\\
 O(x)&=\left(x\bmod b^a,\ (L(x+u))_{-b^a\le u\le D}\right).
 \end{aligned}
$$

**Theorem.** Among the stable active parents of this label in
$$
 M<x<M+b^{2K} \tag{1}
$$
some fixed observation $o$ has a nonempty set of such parents and
$$
 \bigcap_{\substack{x\text{ such a parent}\\ O(x)=o}} J(x)=\varnothing. \tag{2}
$$
In particular at least two distinct active parents with the same observation, separated by at least $b^a$, have different sets of changing indices. Either the ambiguity occurs at a carry-free input, where the two halves are opposite, or it occurs at a fall with $k\ge4$. In the latter case (2) does not in general say that some **two** sets are disjoint.

The observation determines $k$ and the shifted residue modulo $D$. It includes every earlier one-step displacement within the displayed range. The rule may depend arbitrarily on $M$ and on the coloring. The size $b^{2K}$ of (1) is $M^{o(1)}$, larger than the polynomial in $H$ used for the bounded menus of ActiveEdges.

The proof will also rule out following active edges across a certain segment with up to $S=\lfloor H^{1/50}\rfloor$ internal states. A controller chooses one index and one next state from the current observation and state, stopping when $k=2$. **Only paths that stay active need to be stopped.** When the two endpoints of a parent provably meet, we may delete a path there even if a formal choice of children could continue.

## 2. A drift reserved for the last junction

Let $A=U b^K$ be the first multiple of $b^K$ above $M+H^2$ and $E=e+s(U)$. We have $E\le H+O_b(1)$. Put
$$
 P=E+\lceil H b^{-\sqrt h}\rceil,\qquad p=\lfloor\log_b P\rfloor .
$$
In particular $P=H^{1-o(1)}$. Use [SingleDrift](SingleDrift.md) with $J=P$, $\beta=3/4$, $\delta=1/1000$ and any fixed class modulo $D$. It gives
$$
 P\le d_*<P+4P b^{-\lceil p^{1/1000}\rceil},\qquad
 X=b^{p-14\lfloor p^{3/4}\rfloor}
$$
and a common time at most $P$ identifying exactly equal phases in the interval $[d_*-X,d_*+X]$ at drift $d_*$. We will need only this one row. In particular
$$
 P^{0.99}=o(a),\quad a=o(X),\quad X=o(K),\quad d_*-E=o(K).
$$
Here $a=H^{1-o(1)}$. These follow from $h-\sqrt h-O(1)\le p\le h+O(1)$.

Start a list of blocks with exponent and drift
$$
 k_0=a+2,\qquad J_0=d_*+\lfloor X/2\rfloor,\qquad d_0=J_0-Dk_0 .
$$
Here $J_i$ denotes a bound on steps, distinct from the set $J(x)$. The options for a new block satisfy
$$
 k_{i+1}=k_i+\tau,\qquad d_{i+1}=d_i+1-D\tau,\qquad
 J_i=d_i+Dk_i=J_0+i,\quad \tau\ge1. \tag{3}
$$
Before using the reserved drift we will spend $o(a)$ in the sum of increments. Consequently $k_i=a+o(a)$, $d_i=d_*+X/2+o(X)$, $J_i<2P$. All proposed regular choices obey these estimates. A quantitative budget is given in Section 4.

Write $Y$ for the upcoming junction at the right end of the current block. If every remaining path is at a parent $Y-u$ with $1\le u\le D$, and $J_i+1\equiv d_*\bmod D$, use $d_{i+1}=d_*$ at once. This is possible by (3), with $k_{i+1}=(J_i+1-d_*)/D$ and a positive increment. The two images of every such parent have offsets from $Y$ equal to
$$
 J_i+1-2u,\qquad d_*+2D-2u. \tag{4}
$$
Both are in $[d_*-X,d_*+X]$ and congruent modulo $D$. Thus both endpoints meet by SingleDrift. The block contains all these iterates since $b^{k_{i+1}}\gg P^2$. Formula (4) uses the exact height $k_{i+1}$ of $Y$, which is checked at placement.

If all remaining paths straddle but the congruence fails, use the regular increment 1. There can be at most $D-1$ consecutive such choices without a different case or the final stop. The next list need not consist of straddles.

## 3. The information available before the next choice

Start the computation with all offsets in $[0,2H]$ from the beginning of the first block, in all $S$ states. Inside a block advance each controller until it stops or reaches a parent with left endpoint at least $Y-D$. Before that point the right endpoint is below $Y$, the preceding block covers any required earlier positions, and the last $a$ digits of the block origin are zero. Thus the observations are already fixed. For the first block the preceding block of the same length has drift $d_0-1$, independently of the later choices. These local facts are verified in Section 5.

Every selected child advances strictly, since each endpoint has positive displacement. A step before stopping at the junction uses the two image endpoints in the old block coordinates. The first parent reached at the junction therefore lies in the following list.
$$
 Y-u\quad(1\le u\le D),\qquad
 Y+v\quad(0\le v<2P).
$$
Indeed the two step lengths are at most $J_i$, and starting offsets are far below the right boundary. Call the second kind ordinary. Merge duplicate position and state pairs. A straddle has yet to be processed. After choosing the new drift all observations there are known, including the right endpoint. It yields at most one successor in the next block since both images lie there. A first encounter with $k=2$ stops the path.

For an ordinary parent we know the entire offset $v$ **before** choosing $d_{i+1}$. Its two endpoints in the new block are $v,v+D$. The carry height $k(v)$ is known even though their next displacements are not. We can discard this parent if some choice makes the two endpoints meet within the new block. No assumption on the index selected at the parent is needed for this deletion.

## 4. The cost of eliminating the ordinary parents

Suppose the reduced list at a junction contains $n>0$ position and state pairs, with at least one ordinary parent. There are at most $DS$ straddles. If $n>2DS$ at least half the list is ordinary.

**Low heights.** Put $L_0=\lceil P^{0.49}\rceil$. For every ordinary $v$ with $k(v)<12p/25$, some $1\le\tau\le L_0$ makes its endpoints meet within two steps. The first gap is $g=|2-k(v)|D$. At zero gap we are done. Otherwise impose on the lower image the residue $b^R-1\bmod b^{R+1}$, where
$$
 R=(g+1+s(g-1))/D .
$$
This is an integer, and the next gap is zero by [DigitSteering, (7)](DigitSteering.md). The step $-D$ in the choices of drift is invertible modulo $b^{R+1}$, and $R\le0.48p+O_b(\log p)$, as required. If such parents occupy at least $n/4$ entries, average over the $L_0$ choices to delete at least $n/(4L_0)$ entries at cost at most $L_0$. This uses only the fact that each is deleted at least once.

**High heights.** If $n>2DS$ and the preceding case does not apply, at least $n/4$ entries have $k(v)\ge12p/25$. Take the smallest such height $k$. There are at most $SD\lfloor(2P+D)/b^k\rfloor$ possible entries of height at least $k$, since $(v,v+D]$ must contain a multiple of $b^k$. Hence
$$
 b^k\ll_b SP/n.
$$
The [four-step lemma](DoubleFold.md) eliminates one of these parents at cost $O_b(b^{0.95 k})$. Indeed the first $\lceil b^{0.95 k}\rceil+1$ options contain every drift in the required class from an interval of $b^{\lfloor0.95 k\rfloor}$ consecutive integers. Both the boundary and the drifts are $O_b(b^p)$, and all four steps fit. The cost is $O_b((SP/n)^{0.95})$. For $n\le2DS$ with some ordinary parent, simply delete one such parent by the appropriate one of these two methods, at cost $O_b(P^{0.95})$.

**Total.** Between successive lists every retained path has at most one continuation and coincident pairs can only reduce the count. Every ordinary trial decreases it by at least one. The averaging trials occur $O_b(L_0\log H)$ times by multiplicative decrease. A high trial with $n>2DS$ requires $n\ll_b SP^{0.52}$ by the height threshold. Charge each of these distinct values of $n$ only once. The full cost before the reserved last increment is at most
$$
 O_b\left(
 P^{0.98}\log H+
 (SP)^{0.95}\sum_{1\le n\ll_b SP^{0.52}} n^{-0.95}
 +SP^{0.95}\right)=o(a).
$$
In fact $0.95+0.52(1-0.95)=0.976$, so the second term is $O_b(SP^{0.976})=O_b(H^{0.996})=o(a)$. There are at most $2DS$ small-list deletions. The cost of the unit choices between trials is covered since there are at most $D-1$ consecutively. These estimates apply to every partial computation, so a first exhaustion of a provisional budget $a/2$ is impossible. We end either with an empty list or with the use of (4).

## 5. Physical realization and contradiction

At the last block, of exponent $k_f$, choose a positive prefix $V_f$ with $s(V_f)=d_f-E$ and nonzero last digit, for example a repunit of that length. This is possible since every drift used exceeds $E$. Work backwards by $V_i=V_{i+1} b^{k_{i+1}-k_i}-1$ and take the block origins $Y_i=A+V_i b^{k_i}$. Each prefix ends in a nonzero digit, consecutive origins differ by $b^{k_i}$, and $s(V_i)+E=d_i$ by (3). The last prefix and block fit strictly inside $[A,A+b^K)$ since $d_f-E+k_f=o(K)$. Each origin has exact height $k_i$, and the preceding prefix at $Y_0$ has weight one less. This proves (4) and the observation claims. We used only the original map $T_e$ at the resulting physical positions.

All movement needed for an active path up to the final block is inside (1) once it crosses $M+H$. In fact all permitted steps there are below $2H-D$ eventually by digit length. Follow the two differently colored orbits past $M+H$ until their residues modulo $D$ are the same and stable. This needs only a bounded number of further steps since the label is fixed. There is an active edge between them on that progression of spacing $D$. It is below $M+H^2$ and hence before the first block. Any controller that selects an active child at every such active parent would now advance forever through the test, still on that stable label. Its first entrance to the initial block is in our starting list, since the overshoot is at most $2H$. But the computation proves that it must stop or encounter an inactive parent. This is impossible.

If (2) failed, a one-state controller could select a common active index at every observation having an active parent, extended arbitrarily elsewhere. This proves the theorem. $\square$

### Orientation and scope

One may also require a controller to keep the orientation $c(x+D)-c(x)$ as a two-valued state. At each active parent there is a child whose orientation equals the incoming one times $\operatorname{sgn}(2-k)$, by telescoping. If for each observation and incoming orientation such a child could be selected uniformly on the active parents, the update of that state would be deterministic. The same proof with two states excludes this possibility as well.

These conclusions do not rule out different colors on a label. They force a conflict among active parents with the **same** extensive local data. In particular the earlier possibility of explaining every fall by a unique choice using the current displacement, but using unboundedly many choices as that displacement varies, no longer escapes this test. The proof uses no observations of the orbit strictly beyond the right endpoint. A genuine dependence on further data is still possible.

The [finite checks](verify_double_fold.py) verify the two images in (4), the local observations on both sides of a block entrance, the small folds and the count by carry height. The asymptotic budget and the meeting interval for the reserved drift use the proofs above.
