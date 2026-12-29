# Orbit-dependent weights and a one-cell estimate for delayed entries

**Status.** Conditional hand proof with [rational checks](verify_orbit_weights.py). The aim is a less restrictive sufficient bound on the difference between a common exit coefficient and the first coefficient permitting growth. The estimates are uniform in the length of the doubling cycle.

Keep the hypotheses and notation preceding Section 1 of [HarmonicEntrance](HarmonicEntrance.md). In particular $c_i,g_i$ are the finite-peak and first speed-$b$ coefficients on orbit $i$, $c=\min c_i$, $g_*=\min g_i$, $C$ is a common early exit coefficient and $U=C-c+N+3$, where $N$ is the run length of [CircularReturns](CircularReturns.md). Write $L_r=\sum_{i=0}^{b-1}r^i$.

**Theorem.** Suppose $2^{23}\le b\le2^{24}$. In place of (2) of HarmonicEntrance it suffices to have
$$
 \boxed{\quad 20\le b\lambda_0,\quad 0<\lambda_0\le1/300000,\quad
   \log(1+1/\lambda_0)\le\lambda_0(g_*-C),\qquad
                          \lambda_0 U\le .973 .\quad}               \tag{1}
$$
Then every two starts on the prescribed label meet for every fixed nonnegative drift, with separate iteration counts allowed.

There are three improvements. A preliminary delayed estimate on the next smaller power lets each further step of induction cost only one spatial cell. Retaining the terminal term in the first crossing inequality gives a second lower bound for the harmonic sum. Finally, the first unit coefficient may lie below $C$. This allows an adjustment of the weight on its own orbit.

## 1. Choosing a weight after finding the unit lines

As in HarmonicEntrance, Section 2, the weight $\exp(-2\lambda_0)$ puts all the nonunit terms strictly below one at $C$. Indeed for $r_0=\exp(-\lambda_0)$,
$$
             U<p_{r_0^2},\qquad 2p_{r_0^2}<p_{r_0}\le g_*-C,
                    \qquad p_y=\log L_y/(-\log y).
$$
Use $L_{r_0^2}>(1-e^{-40})/(2\lambda_0)>e^2$. Thus on each orbit there is a first unit coefficient $a_i\in[c_i,C]$ with strict support on an open interval, including all the record conclusions of [UnitWeights, Section 2](../comparison/UnitWeights.md). Put
$$
 m=a_i-c_i,\quad z_0=\lambda_0(C-a_i),\quad
       \lambda=\frac{\lambda_0}{1+z_0/15},\quad r=e^{-\lambda},\quad
                   \mu=\lambda m .
$$
Then $0\le z_0\le.973$, $b\lambda\ge18.75$, $\mu\le.973$ and $p_r\le g_i-a_i$. For the last bound put $A=\log(1+1/\lambda_0)<13.65$ by the radix range. We have
$$
        \log L_r\le A+z_0/15
                 \le\frac{A+z_0}{1+z_0/15}\le\lambda(g_i-a_i)
$$
using $A+1+z_0/15<15$. On this orbit use the increment estimate of HarmonicEntrance, (3), for each record limit $f$ at coefficient $a$,
$$
             \Delta V_y(f)\le y^{a_i-a}\Delta V_y(t)
                     \qquad(m\le p_y\le g_i-a_i),                   \tag{2}
$$
where $V_y$ is the cumulative mass of [BernoulliLines](../comparison/BernoulliLines.md). It applies at $y=r$.

Set
$$
 q=300000,\qquad j=2048,\quad H=\sum_{i=1}^j1/i,\quad
        t=\frac{m+2j}{1+H},\quad y=e^{-1/t},\quad
                   k=\lceil .70t\rceil,\qquad W=2k+4 .
$$
As in HarmonicEntrance, $\log t-1-H+2j/t\ge\log(2j)-H>.01$. Since $t>440$ and $\lambda t<.108$, this gives $m<p_y\le p_r$. We will use
$$
   \lambda W<.16,\quad W<b,\quad
       1/L_y+2y^k<1,\qquad r^W+r^{m+2}>1+r^b.                      \tag{3}
$$
For example $1/L_y\le1/(440(1-e^{-18}))$ and $y^k\le e^{-.70}$.

## 2. A preliminary estimate at the preceding power

Let $S=b^n$, with $n$ large after fixing the base and the orbit. Use nonnegative portions of the exact comparison
$$
             x(t+1)=x(t)+s_b(x(t))+a-s_b(t)
$$
on this orbit, with arbitrary entry and stopping clocks. We use $t$ for the clock locally. All removals of time prefixes that are multiples of $S/b$ and position prefixes that are multiples of $S$ keep the orbit when the coefficient is adjusted by the digit sums of the prefixes. This is the stable rotation property used in [DelayedWidth](DelayedWidth.md).

**First cell.** At any $a\le a_i$, from height at most $WS/b$ through clock $S$, the peak is at most $S+O_b(n)$. For a first hit of $S$ by $(m+2)S/b$ the limit bound at $r$ in (2) requires
$$
                  1\le V_r(W/b)+V_r((m+2)/b),
$$
contrary to (3). On any later excess over $S$ remove that spatial unit and split at the multiples of $S/b$ in time. On each such cell the coefficient is at most $a_i+1-(m+2)=c_i-1$. A fresh crossing has size $O_b(n)$, and [ExactFloor](../comparison/ExactFloor.md) gives the same order of magnitude on all remaining cells, using the inherited height on each. Work up to a proposed first excess reaching $S$ to keep the spatial prefix exact. This proves the assertion.

For $l=k,k-1,\ldots,1$ put $d_l=2k-l$. We prove two bounds at coefficient $a_i-l$, for the peak through clock $bS$:
$$
 \begin{array}{ll}
   \text{entry of height }o(S) &\Longrightarrow\quad d_l S+o(S),\\
   \text{entry of height at most }WS/b
                                      &\Longrightarrow\quad (d_l+1)S+o(S).
 \end{array}                                                       \tag{4}
$$
The little-oh assertions for the first row are sequential, for every such sequence of entries, and the ones for the second are uniform. Thus a violation on any of the finitely or variably many portions in use can be tested by selecting one violating portion per order. The desired caps are strictly below $bS$, so we may stop at the first proposed hit of $bS$ in all prefix calculations.

At $l=k$, (2) at $y$ in units $bS$ gives an initial mass at most $1/L_y$ and gain at most $y^k$, strictly below $V_y(k/b)$ in sum by (3). This proves both bounds by compactness.

At $l<k$ first prove the **preliminary** upper bound $(d_l+2)S+o(S)$ for the second kind of entry. Use the first-cell bound. On $[S,2S]$ remove $S$ in both coordinates on each excess above $S$. Its entry height is $O_b(n)$, and the coefficient remains $a_i-l$. The factor $y^l<1$ in (2) leaves a fixed fractional gap below $2S$ through that cell. Thus a later crossing of $2S$ has a delay of at least a constant times $S/(n+1)$ after clock $2S$, by the bound on individual steps. A later original entry, of height below $S$, has the same delay before a crossing.

Remove $2S$ in both coordinates on such an excess. At its entry the height is $O_b(n)$. Choose a power $T$ at or below the new entry clock, which lies in $[T,bT)$. Then $T\to\infty$, $T\le S$, and the entry fits $WT/b$. On $[T,bT)$ remove $T$ in time alone, giving coefficient $a_i-l-1$. Use the second bound of (4) for $l+1$ at scale $T$, and repeat at successive powers up to $S$. The output allowance $d_{l+1}+1=d_l<W$ fits the next input with slack. This gives the preliminary bound, including the two removed units. This is the two-cell argument in DelayedWidth using only (4) at $l+1$.

**Improving the bound for small entries.** For the first kind of entry at $l$, (2) at $y$ forces a strict fractional gap below $S$ through the first cell. Apply the just-proved preliminary estimate at scale $S/b$. Its input allowance $WS/b^2$ contains any $o(S)$ input for large $n$ at fixed $b$. Thus at $S$ we have
$$
                  x(S)\le(d_l+2)S/b+o(S)<WS/b .
$$
Remove $S$ in time alone on the second cell. Its coefficient is $a_i-l-1$, and the first-cell bound now gives $x\le S+O_b(n)$ through $2S$. This works equally for a later original entry. Hence every excess above $S$ from time $2S$ on starts at height $O_b(n)$, including any inherited excess at $2S$. Remove only $S$ in position and $2S$ in time. The coefficient is $a_i-l-1$ throughout the translated interval of length at most $(b-2)S$. The first bound of (4) at $l+1$ applies directly. Adding the one spatial unit back proves the first bound at $l$.

**Larger entries.** Use the first-cell bound at $l$, then remove $S$ in both coordinates on any excess above $S$ from time $S$ onwards. Every such excess starts at $O_b(n)$, so the first bound just proved at $l$ applies. This gives the second bound of (4) and completes the induction.

At $a_i$ itself, on $[S,bS]$ from $WS/b$ or less, remove $S$ in time and use (4) at $l=1$. The bound is $2kS+o(S)<(W-2)S$. This is the delayed estimate of DelayedWidth, (3), with the smaller $W$. As there it applies to sufficiently delayed small entries by iteration on powers.

## 3. Retaining the last term in a crossing

Put $U_i=C-c_i+N+3$. We exclude any hit of $S$ by $US/b+o(S)$ from $WS/b+o(S)$ at any fixed coefficient $a\le c_i+U_i-1$ on the orbit. Suppose such hits exist at unbounded orders. Use [CrossingPotential](../comparison/CrossingPotential.md) with lower threshold $c_i$, unit coefficient $a_i$ and weight $r$. Its hypotheses on $b,\lambda,q,j$ hold since $b\lambda\ge18.75>\log q+4$ and $\lambda\le1/q$. Also $\lambda U<1$. We record the two changes to the lower bound for a hit.

First, use $U_i-1$ in place of the coefficient offset in the arguments of the potential in Section 3 there. The first is at most $\lambda(U_i+W)$ and the last at least $\lambda(b-2-(U-U_i))>\log q+1$. There are still at most $U+1$ groups. Thus for $z=\Phi(0)/2-\lambda$ the estimate (5) there gives
$$
              z\le\lambda(U+U_i)/2+\lambda(W-1)/2 .                 \tag{5}
$$
The remainder of the proof through (7) there is unchanged, as the upper bound on $\Phi(0)$ has only decreased.

Second, keep the terminal value $e^{\lambda d_{i+1}}\ge1$ in the **first** step of (4) there. For the first threshold this gives
$$
  T_1\ge\log\big((1-r^b)e^\mu+e^{-2\lambda}\big)
       \ge\log(1+e^\mu)-2.02/q\ge L(\mu)=.6615+5\mu/8-2.02/q .
$$
The cap $\log q+1$ also satisfies this bound. The second inequality uses $r^b<.02/q$ with $1-r^b\ge e^{-2.02/q}$, and the last uses the tangent at $\mu=\log(5/3)$.

In the notation there, $Z_1=2z-T_1\le z$ and $iZ_i\le Z_1$ for $i\ge1$. Consequently
$$
    T_j+jZ_j=2z+\sum_{i=2}^j Z_i
               \le\min\{(1+H)z,\ 2Hz-(H-1)L(\mu)\}.
$$
The lower estimate at the end of CrossingPotential, Section 4, still holds. With
$$
            A_j=1+\log j+.98/q-(j/q)(4+\log(q/j))
$$
it gives
$$
 z\ge\max\left\{\frac{A_j+\mu}{1+H},
                  \frac{A_j+\mu+(H-1)L(\mu)}{2H}\right\}.           \tag{6}
$$

## 4. Comparing the affine bounds

Put $X=\lambda_0 U$, $d=\lambda(c_i-c)$. The definition of $\lambda$ implies
$$
  \lambda U=X\left(1-\frac{\lambda(C-a_i)}{15}\right),\qquad
           \lambda(C-a_i)=\lambda U-\mu-d-\lambda(N+3).
$$
Thus $\lambda(U+U_i)/2=\lambda U-d/2\le X(15+\mu+1400/q)/(15+X)$, since $N+3\le1400$ and $X/(15+X)<1/2$. Using (5), $X\le.973$ and $W\le1.40t+6$,
$$
 z\le \frac{.973(15+\mu+1400/q)}{15+.973}
          +\frac{.70(\mu+2j/q)}{1+H}+\frac{2.5}q .
$$
The first affine lower bound in (6) exceeds this on $[0,.521]$ and the second exceeds it on $[.521,1]$. The four endpoint checks give a difference above $.0007$. This rules out the hit.

The remaining application is [HarmonicEntrance, Section 4](HarmonicEntrance.md). The exclusion holds through $C+N+2$ on every orbit, with the common time bound $U$ and the individual right entrance $W$. The delayed conclusion from Section 2 supplies its low alternative and the first-cell bound its cap. Also $U+W+2<b$, $U<.139b$ and $g_*-C>2U$ by (1) and $L_{r_0^2}>e^2$. Thus the same physical entrance argument gives the required run of failed tests, which CircularReturns excludes. $\square$
