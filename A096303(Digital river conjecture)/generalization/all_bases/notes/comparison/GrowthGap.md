# A gap between linear and exponential comparison growth

Work in the notation of [FiniteBounds](../common/FiniteBounds.md). Let $b\ge3$, $D=b-1$, $q\mid b$, $L_n=b^n/q$, and $m$ the odd part of $D$. Write $s_b$ for digit sum, $F(x)=x+s_b(x)$ and fix a nonempty phase set $\mathcal P$ stable under multiplication by $2^{L_s}$ modulo $m$. Fix an integer $a$. For each $H\ge1$ let $K_a(H)$ be the supremum of all nonnegative states reached in the comparison
$$
 x'\le F(x)+a-s_b(qi),\qquad x-qi+a-q\equiv2^i p\pmod m,
 \qquad p\in\mathcal P, \tag{1}
$$
starting at any clock $i\ge0$ with $0\le x\le H$. Include $H$ in the supremum and allow $+\infty$. Restarts would give the same peak. We study the upper comparison, so a lower trajectory witnessing a large peak need not be an orbit of the exact digital river.

**Theorem.** Exactly one of the following alternatives holds.

1. The bounded test of FiniteBounds succeeds for $c=a+1$ at some depth. Then
   $$
   K_a(H)\le bH+O((1+\log H)^{5/2}).
   $$
   For starts only at clock values $qi\ge C H^{3/2}$ the same peak estimate holds with coefficient $a+1$, for some fixed $C$.
2. For every sufficiently large integer $H$,
   $$
   \log_b K_a(H)\ \ge\ \frac{2H}{3D}-O(\log H). \tag{2}
   $$
   In particular this is forced if the peak is infinite at even one floor. The witnesses to (2) can be taken at finite clocks of size at most $b^{H/D+O(1)}$.

The constants can depend on $b,q,a,\mathcal P$. Thus a strict inequality $\liminf_{H\to\infty}H^{-1}\log_b K_a(H)<2/(3D)$ already forces a linear bound at **every** floor. The exit and lag tests are separate questions.

## 1. Coefficients, costs and returns

Every trajectory in the comparison at $a'\le a$ can be realized, with its states unchanged, in the upper comparison at $a$. Choose $J$ with $s_b(J)=a-a'$ and translate the clock value by $Jb^s$. Subadditivity gives
$$
 s_b(qi+Jb^s)\le s_b(qi)+a-a'.
$$
The new phase is $2^{-JL_s}p$, still in $\mathcal P$ since its stabilizing rotation is invertible. This proves monotonicity of $K_a(H)$ in $a$, including the restriction to phases. In a finite calculation of length $b^n$ the same argument uses $Jb^n$ for $n\ge s$.

Here is a return estimate for a path already known to stay at most at $b^\ell$. Suppose $b^n/q\ge b^\ell$ and
$$
 Dn\ge 3D\ell/2+a+q. \tag{3}
$$
Then before any positive multiple of $b^n$ in clock values, a run with coefficient at most $a$ returns to the floor $H$ or ends, in the sense that a present endpoint is at most $H$. In fact, for the last $u\le b^\ell$ **steps** the sum of possible increments is at most
$$
 (D\ell+a+q-1-Dn)u+\sum_{j<u}s_b(qj)\le-u .
$$
This uses complementation and the prefix mean proved in [FiniteExit](../common/FiniteExit.md). The estimate applies to any suffix of the interval, so it covers a fresh start in the last $b^\ell$ steps as well. An uninterrupted run through all those steps would end at most at zero. This argument uses only the ceiling on the given path.

Once the bounded test has succeeded, FiniteBounds gives $K_a(H)=O(H)$. Thus $\ell\le\log_b H+O(1)$ suffices for the return. Choose the block length $b^n$ with $n=3\ell/2+O(1)$ as in (3), also taking $n\ge s$. Removing the nonzero prefix on subsequent blocks covers late entries at coefficient $a+1$. This gives the threshold $O(H^{3/2})$.

For the sharper peak estimate, let $P=b^j$ be the least power above $H+A(1+\log H)^{5/2}$ for a sufficiently large fixed $A$. An entry into the excess over $P$ has size at most $B=Dj+|a|+2$ by $F(P-1)$. During the first $O(B^{3/2})$ clock units the gain before crossing is at most $O(B^{5/2})$. The constant in the return estimate is fixed independently of $A$, and $j\le\log_b H+2$ for large $H$ at fixed $A$. Choose $A$ large enough to prevent a crossing in this initial stretch. The excess has upper coefficient $a+1$ with unchanged phase, so the late estimate bounds it by $O(B)$. This gives the stated peak since $P\le b(H+A(1+\log H)^{5/2})$. Applying the return estimate again gives this improved peak also in the late case.

## 2. A short test at an arbitrary floor

For large $H$ put
$$
 r=\left\lfloor\frac{H-|a|-3}{2D}\right\rfloor,\qquad
 n=2r-\lceil\log_b(8H)\rceil,\qquad
 \ell=\left\lfloor\frac{2}{3}\left(n-\frac{|a|+q+1}{D}\right)\right\rfloor .
$$
Then $n\ge s$, $n\ge\ell+1$, (3) holds and $b^\ell>H$. Consider just the first $b^n$ clock units with floor $H$ for all coefficients $-D\lceil\log_b H\rceil<a'\le a$. Still smaller coefficients cannot escape this floor by the digit bound.

Suppose every such finite comparison has peak at most $b^\ell$. It returns to $H$ at the end by (3). On every further block of this length the prefix reduces the coefficient and rotates the phase within $\mathcal P$, so the same peak and return hold for the entire clock.

Now start from the much larger floor $b^r$ with any coefficient at most $a$, and use pivot $P=b^{2r}$. Before crossing, each gain is at most $2Dr+|a|\le H$. In particular the first $b^n$ clock units cannot reach the pivot since
$$
 b^r+H b^n\le b^r+P/8<P.
$$
On a later block remove its nonzero clock prefix. The excess over $P$ has coefficient at most $a$ and phase in $\mathcal P$. Its entries are at most $H$ by the size of $2Dr$. Consequently the preceding finite comparisons apply to every block of the excess. The overall peak is at most $P+b^\ell\le2b^{2r}$. At depth $4r+2$, (3) with input exponent $2r+1$ proves return to $b^r$ for large $r$. This is precisely a successful bounded test at $r$.

If no such test succeeds, some trajectory in the short test at every sufficiently large $H$ must exceed $b^\ell$. Its coefficient $a'$ can be brought up to $a$ by translating the clock by $Jb^n$. Take $J$ minimal with digit sum $a-a'$. It has at most $\lceil(a-a')/D\rceil$ digits, using $J=0$ for weight zero. Hence $J=O(H)$, and the entire shifted witness uses clock values at most $(J+1)b^n\le b^{H/D+O(1)}$. Since $\ell=2H/(3D)-O(\log H)$, this proves (2). The two alternatives are incompatible. $\square$

## 3. Compactness at a fixed floor

For any fixed $H$, the condition $K_a(H)<\infty$ is equivalent to absence of an infinite trajectory of (1) beginning at **any** index with value at most $H$. One does not need a uniform bound on its starting index.

Indeed a bounded trajectory cannot run forever since the costs $s_b(qi)$ become arbitrarily large along every tail. Conversely, arbitrarily high peaks imply arbitrarily long runs, since $F(x)\le2x$ bounds the height at each fixed number of steps. Choose increasingly long runs starting at clock values $t_j$ with initial values at most $H$. For a bounded subsequence of starting clocks, the finite branching of (1) yields an infinite run by diagonal extraction.

Otherwise take $t_j\to\infty$. The first update gives $s_b(t_j)\le2H+a$. After passage to a subsequence, the digit sums are constant, and each $t_j$ can be written as a sum of this fixed number of powers of $b$ in nondecreasing order, using the actual digits. Each exponent may be assumed constant or tending to infinity. The constant terms sum to $t_0$, divisible by $q$, and the other terms have fixed total weight $w\ge1$. For every fixed $i$ and all sufficiently large $j$ we have
$$
 s_b(t_j+qi)=w+s_b(t_0+qi).
$$
There is no carry between the two pieces. Also $(t_j-t_0)/q$ is divisible by $L_s$ eventually. After choosing a further subsequence the rotated phases $2^{(t_j-t_0)/q}p_j$ agree and belong to $\mathcal P$. Since $t_j-t_0\equiv w\bmod m$, these give exactly the phase condition at coefficient $a-w$ and clock $t_0+qi$. Diagonal extraction of the states gives an infinite comparison from $t_0$ at this smaller coefficient. The translation in Section 1 embeds it into the original comparison at $a$, with the same initial value.

There is a finite certificate for $K_a(H)<\infty$ whenever this inequality is true. If the peak is finite, take $\ell$ with $K_a(H)\le b^\ell$ and then $n$ as in (3). Every path in the finite word returns to $H$ at its end, including at all smaller coefficients by the coefficient translation. Conversely a successful finite test for such a return and a finite peak concatenates to arbitrary times. This provides a search which terminates in the bounded case. It supplies no general stopping rule for an unsuccessful search.

## 4. Thresholds for phase sets

Let $a_{\rm g}$ be the least coefficient in the exponential alternative, and let $a_\infty$ be the least coefficient allowing an infinite trajectory of (1) from some finite floor. These integers exist and
$$
 a_{\rm g}\le a_\infty\le q+2(m-1).
$$
For the last inequality, choose any $p\in\mathcal P$ and use $x_i=qi-d_i$ at large clock values, with $0\le d_i<m$ chosen for the phase in (1). Since $s_b(qi-d_i)\ge s_b(qi)-d_i$, the upper right side in (1) is at least $qi+a-2d_i\ge qi+q$. The proposed nonnegative continuation is allowed. This argument makes no assertion of an infinite **exact** trajectory at this particular coefficient.

At the other extreme take $r_*=\max(20,s)$ and $a\le-Dr_*$. The floor $b^{r_*}$ is invariant. The proof of Section 1 of FiniteBounds now gives a linear peak at every floor. To check the dependence on $a$, in (2) of that note use $6Dr+2$ for $6Dr+|c|+2$ and define $r'$ with the same replacement. Every upper increment, entry and terminal estimate is valid since $a\le0$. The raised comparison after removing both prefixes has coefficient at most $a$. Thus the proof works from this invariant floor even with arbitrarily negative $a$. Both thresholds are therefore finite by monotonicity.

There is a rotation constraint on both thresholds. For $d\ge0$ the clock shift $t\mapsto t+qd$ gives
$$
 K_{a+s_b(qd)}(H\,;\,2^{-d}\mathcal P)\ \ge\
 K_a(H\,;\,\mathcal P).
$$
Here the two phase sets are shown as arguments to avoid ambiguity. The same states work by subadditivity and $qd\equiv s_b(qd)\bmod m$. In particular, for either threshold $A$,
$$
 A(2^{-d}\mathcal P)\le A(\mathcal P)+s_b(qd).
$$
For the ordinary clock, the threshold on a preceding phase set can be at most one higher. This is one reason adjacent coefficients appear in [FiniteAlternation](../common/FiniteAlternation.md).

[GrowthEquivalence](GrowthEquivalence.md) proves that the thresholds coincide and gives a terminating test for the upper comparison. The exact exit, lag and synchronization questions remain separate.
