# Grid ranks on every fixed open harmonic interval

Fix $k\ge1$ and a compact interval $I\subset(H_k,H_{k+1})$, where $H_k=\sum_{i=1}^k1/i$. Use a nonzero negative stable cycle $\mathcal P$ modulo $D=b-1$, with $\sigma$ doubling. On a single minimal rotation orbit $\mathcal P_r$ of size $u$, use $C,K=\beta b/\log b$, $\beta=\Xi+\Lambda$ of the full cycle as in [UniformGrid](UniformGrid.md). All bounds are for sufficiently large bases and then all sufficiently large orders at each such base. Constants can depend on $k,I$ and the fixed margins.

Write $B=b^n$, $V=B/b$, $W=V/b$, $s=s_b$ and $S_n(y)=s(y\bmod B)+\lfloor y/B\rfloor$. Use
$$
 y(0)=z,\quad y'=y+S_n(y)+C+L-s(t),\qquad
                 M^{(k)}_{n,L}(z)=y(B)-(k+1)B .
$$
The input phase $z+C+L-1\bmod D$ belongs to $\mathcal P_r$. Define
$$
       X=L/K,\qquad \lambda(X)=(k+1)(X-H_k),\qquad
                    d(X)=X-\lambda(X).
$$
In particular $0<\lambda(X)<1$, $d(X)>0$ on $I$.

**Theorem.** Take the domain of all negative cells $[-mV,-(m-1)V]$ with
$$
                    |m/K-d(X)|\le\delta,\qquad X\in I,
$$
for any sufficiently small fixed $\delta>0$. At each coefficient use the specified phases. Then
$$
 \boxed{\quad
         |\operatorname{im} M^{(k)}_{n,L}|\ll u/\beta^2,\qquad
        -M^{(k)}_{n,L}(z)/(KV)=d(X)+o_b(1).
       \quad}                                                       \tag{1}
$$
The first bound applies to the **number** of different outputs. On any small fixed subinterval of $I$ one may keep a common slightly larger domain. On such a domain the eventual ranks are nondecreasing from $L$ to $L+k$. In particular the stride is $k$.

## 1. Finite orders and the last passage

Enlarge $I$ slightly within the open interval. Cover it by finitely many short closed intervals, allowing a fixed positive distance from every point of the original $I$ to the right end of at least one covering interval containing it. On each interval $I'$ take a common fixed range $d_-\le m/K\le d_+$, with positive lower endpoint. It contains the above domains with a fixed positive margin and satisfies
$$
                    2\eta\le X-m/K\le1-2\eta
$$
for a fixed small $0<\eta<1/100$. This is possible by continuity and the strict bounds on $d,\lambda$. Denote the common-domain images by $\mathcal V_{n,L}$, still restricted to $\mathcal P_r$.

The following arguments apply starting at a bound of fixed tower height in $b$ as in [FiniteGrid](FiniteGrid.md). In particular they apply at a finite choice of order before any assumption of stabilization. Section 1 of that note gives
$$
           V/2\le y(V)< V,\qquad
              y(V)=V-mW+w_{b-m},\quad
             w_{i+1}=G_{L-m}(w_i)\quad(1\le i<b-m),                \tag{2}
$$
with $G$ at order $n-2$ in [FiniteRepeated](FiniteRepeated.md). To check its margins, the fast release uses $C+L+D-m$ and its neighbor. Their differences from $b+a_0$ in absolute value are below $2K$ since $C-a_0=o(K)$. The slow estimate after rounding the release uses $C+L-m$ and its neighbor. Replace $0.98$ there by $1-\eta$ and use [FiniteHarmonic, (2)](../comparison/FiniteHarmonic.md) with the resulting fixed slack. The exclusion of any hit of $B$ from release up to $2V$ uses $\inf_{I'}\Phi(X)>0$. Here $\Phi$ is the harmonic passage function. All required bounds hold for $m,L=O_k(K)=o(b)$. The upper and lower linear errors of (2) at an endpoint have multipliers of fixed tower height as in FiniteGrid.

From $V$ on count successive first attainments of $iB$ in the position, with $t_i$ the clock after the update giving the $i$th attainment. At a crossing subtract $B$ from the local position and increase its coefficient by one. This identity holds for negative positions too. Put $t_0=V$. Then, for $0\le i\le k$,
$$
          X-t_i/(KV)=H_{k-i}+\lambda(X)/(k-i+1)+o_b(1),
                       \qquad H_0=0 .                              \tag{3}
$$
For $i<k$ the parameter on the right is separated above one. For $i=0$ the initial height is between $V/2$ and $V$, contributing $O(1/K)$ in the normalized parameter. For $i>0$ the new height at the hit is $O_k(b(n+1))$. On a fresh fall its deficit is at most $1.2Dn$ by the reversed estimate (6) of FiniteHarmonic. Indeed in the coordinate $z'=y-iB$ a negative excursion has complementary state $-1-z'$ and decreasing clock $B-1-t$ with coefficient $1-C-L-i$.

Round $t_i$ down to a multiple of $V$ for the time lower bound to the next level. The last nonnegative portion has the above entry allowance, and removing the clock prefix gives normalized coefficient $X-t_i/(KV)+o(1)$. Thus FiniteHarmonic, (2), applies. For the upper bound round the clock up instead. At this cut a negative input recovers by two further steps from the linear allowance. If the next target has not been reached, use the schedule from zero in [HarmonicPassage, Section 2](../comparison/HarmonicPassage.md) with its uniform finite parameters in FiniteHarmonic, Section 4. It applies from any nonnegative input at those starting clocks, including a larger inherited height, with the signed convention below zero. All these schedules end at $O_k(KV)=o(B)$ so the removed time prefix adds exactly. The new duration divided by $KV$ is therefore $\Phi(X-t_i/(KV))+o_b(1)$. The identity
$$
       H_j+\lambda/(j+1)-\Phi(H_j+\lambda/(j+1))
                      = H_{j-1}+\lambda/j\qquad(j\ge1)
$$
proves (3).

After the last hit use $q=\lfloor t_k/V\rfloor$. The coefficients on removing $qV$ or $(q+1)V$ in time and $kB$ in position have normalized excess $\lambda(X)+o(1)$, strictly between zero and one. The last-cell argument in FiniteGrid, Section 2, gives
$$
         (b-q-1)V-O_b(n)\le y(B)-kB\le(b-q)V+O_b(n).
$$
It excludes an earlier hit of $(k+1)B$, since $q/K=d(X)+o(1)$ is bounded below. This gives the second assertion of (1) and keeps all inputs in $[-B,(k+2)B)$. Also
$$
         M^{(k)}_{n,L}(z)+C+L+k-1\equiv
                           2^B(z+C+L-1)\pmod D .                    \tag{4}
$$
Thus $\mathcal V_{n,L}$ lies in the common domain at $L+k$ when both indices are in $KI'$.

## 2. Projections with stride $k$

Subtract $V$ from clock and position at $V$. As in FiniteGrid, (7), (2) gives
$$
             y(2V)=(k+2)V+v,\qquad v\in\mathcal V_{n-1,L}.
$$
An input just outside an extreme endpoint by $O_b(n)$ can be replaced inside in the same phase by [FiniteFastAgreement](../comparison/FiniteFastAgreement.md), since the relevant fast coefficient uses $L-m$. The smaller trajectory stays between the required pivots by Section 1. Phase shifts by $V,W$ preserve $\mathcal P_r$. This proves the ranks are nonincreasing in $n$, with some eventual value $R_L$.

In the parent of order $n+1$, the same formula at $2B$ gives $(k+2)B+v$ with $v\in\mathcal V_{n,L}$. On the next cell the clock digit is two and the position pivot has digit $k+2$. Section 1 keeps the translated trajectory between $-B$ and $(k+2)B$, so both digit translations are exact for large $b$. At $3B$ the position is
$$
                  (2k+3)B+ M^{(k)}_{n,L+k}(v).
$$
The rest is deterministic, giving
$$
           R_L\le|\mathcal V_{n+1,L}|
                   \le |M^{(k)}_{n,L+k}(\mathcal V_{n,L})|.         \tag{5}
$$
Hence $R_L\le R_{L+k}$, with injectivity on the earlier image at all sufficiently large orders.

For any subcollection of inputs with diameter $h_p$ at phase $p$, the total number of outputs is at most
$$
                3u+\sum_{p\in\mathcal P_r}h_p/V
                           +|\mathcal E_{n-2}(r)| .                 \tag{6}
$$
Here $\mathcal E$ is (2) of FiniteRepeated for the margin $\eta$ restricted to this orbit. Indeed the first cut (2) either gives an endpoint image at $2V$, including the small positive displacement $O(KW/b)$ of FiniteGrid, or determines one of those exceptional pairs. The pair determines $m$ and $w_{b-m}$, hence the entire future. The endpoint count on a phase is at most $3+h_p/V$ as in FiniteGrid. The counts for different input phases apply separately by (4).

## 3. Summing widths on one progression

Repeat [CoefficientSweep, Sections 1–3](CoefficientSweep.md) on this orbit. The finite mean of FiniteRepeated, (3), is $O_\eta(u/\beta^2)$ plus the fixed tower term after summation, with at most $u$ excluded orders: its proof first charges each loss on its own orbit, and no hold intervenes. For a fixed sufficiently large integer $r'$ use $W_{r'}$ there to choose an order $n$ with
$$
                 Dn<W_{r'}<V,\qquad
                 |\mathcal E_{n-2}(r)|\ll u/\beta^2 .
$$
Choose $r'$ so that $a=r'+1$ is divisible by $k$. Section 1 provides the starting inequality at clock $V$ for comparison between two coefficients $L,L+a$ on the same phase. Subadditivity of $S_n$ and the gap bound at $W_{r'}$ give
$$
 \max\mathcal V_{n,L}(p)\le\min\mathcal V_{n,L+a}(p)+2V
$$
where $p$ denotes initial phase. The subtracted $(k+1)B$ cancels.

For an index $L_0$ in the original compact interval choose a covering interval extending a fixed distance to its right in normalized units. Use a segment of $\gg K$ indices $L>L_0$ congruent to $L_0$ modulo $k$, wholly inside this interval with room for $L+a,L+k$. Summing the last display after subtracting the minima at $L$ telescopes on $a/k$ progressions. Each endpoint term is $O(KV)$ by (1)'s location estimate. Thus for one such $L$ the sum of the diameters of $\mathcal V_{n,L}(p)$ over $p$ is $O(u V)$. The phases become $\sigma^B p$ at the next coefficient. Applying (5) and (6) gives
$$
                         R_{L_0}\le R_L\ll u/\beta^2 .
$$
The argument holds with the same constants on finitely many covering intervals. Eventual attainment of these ranks at the fixed base proves (1). $\square$

For large orders the images can also be realized on the extreme inputs of each cell by [ExactGrid](ExactGrid.md). That conclusion does not supply the finite order used in Section 3.

The [checks](verify_harmonic_ranks.py) include the harmonic locations, the signed translations on successive cells, the phase law and the width sum on residue progressions.
