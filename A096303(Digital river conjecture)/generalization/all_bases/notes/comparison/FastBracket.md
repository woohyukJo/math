# A finite bracket for the transition to speed $b$

Put $D=b-1$, $s=s_b$, $F(x)=x+s(x)$. On a nonzero stable doubling cycle modulo $D$ write $\sigma$ for doubling and $\mathcal P_r$ for one minimal orbit under $\sigma^{b^j}$ for all sufficiently large $j$. The orbits are indexed so that $\sigma\mathcal P_r=\mathcal P_{r+1}$. All phase conditions use the **integer coefficient actually in the rule**:
$$
                    x(i)-i+a-1\equiv 2^i p\pmod D,\quad
                             p\in\mathcal P_r .                    \tag{1}
$$
Use $\Xi$ of [UnitFront](UnitFront.md) for the probability measure on the whole cycle divided by $D$. Here the target at time $S$ is $bS$. The unit-speed coefficients in [FiniteUnitBracket](FiniteUnitBracket.md) are different integers.

## The finite test

For definiteness fix the absolute integer $D_0=10^8$. It provides room for a lower estimate on a much shorter clock in [FastTracking](FastTracking.md). Put
$$
 \begin{gathered}
     k=\lfloor b/10\rfloor,\quad R_0=\lceil b/10\rceil,\qquad
       -R_0\le a\le\lceil 3b/5\rceil,\qquad k\le n\le 2k,\\
     S=b^n,\quad H_n=b^4 n^{12},\qquad
           \Gamma_n(a)=b^{n-D_0-10}+(a+R_0)b^4 .
 \end{gathered}
$$
Only sufficiently large bases are considered, in particular $k>2D_0+100$. At each trial ask whether a nonnegative portion at (1) with
$$
               x(i+1)\le F(x(i))+a-s(i),\qquad 0\le i<S
$$
can reach $bS-\Gamma_n(a)$ by clock $S$, from height at most $H_n$ at any nonnegative entry clock. Let $f_r$ be the least coefficient with a success at some tested order on the specified orbit. The notation $f_r$ here always refers to this integer test.

**Theorem.** The integers $f_r$ exist for all sufficiently large bases and satisfy
$$
                f_r/b=\Xi+o(1),\qquad f_{r-1}\le f_r+1 .           \tag{2}
$$
More precisely the following two bounds hold, uniformly over all the nonzero cycles and their minimal orbits.

* At **every** integer $a<f_r$, a nonnegative upper portion from any entry of height at most $b^4 h^{12}$ on $[0,b^h]$ has peak
$$
                              o(b^{h+1}).                           \tag{3}
$$
  The error is relative to $b^{h+1}$ and tends to zero as $b$ grows, uniformly for $h>2k$. One may use any fixed polynomial in $h$ with coefficients depending on the base if the height limit is taken first.
* At **every** $f_r+2\le a\le 2b$ the signed lower comparison at (1) from clock zero, one or two, with initial height at least $-2Dh$, reaches each $E=j b^h$, $1\le j\le b$, by clock $E/b$ or ends within $O_b(1)$ below it, for all sufficiently large $h$ at the fixed base. Use ordinary digits on nonnegative inputs, $Dh-1-s(-1-x)$ below zero, and permit extra nonnegative multiples of $D$ in the updates. There is no exit below $-b^h$ before stopping. The assertion also holds with a greater signed order and its corresponding initial allowance.

The second assertion is proved in FastTracking. In particular define the upper and exact thresholds as in [SpeedFront, (2)](SpeedFront.md), restricting the initial phase parameter to $\mathcal P_r$: seek a passage from a fixed finite floor to $b^{h+1}-o_h(b^{h+1})$ by $b^h$ at unbounded heights. Both least coefficients lie in
$$
                         \boxed{[f_r,f_r+2]\cap\mathbb Z.}        \tag{4}
$$
Outside the two coefficient values $f_r,f_r+1$ we have the directly opposed conclusions (3) and the signed lower passage, with the stated coefficient range on the latter. The three candidates in (4) describe a **least** coefficient. No monotonicity of exact trajectories in the coefficient is assumed. A hit by the following clock is automatic on the lower side because the digit sum just below the target tends to infinity at fixed base.

The test uses one integer per clock and phase and $b^{O(b)}$ operations. Use the ordered maximum of FiniteUnitBracket, Section 1. The scan below its current maximum needs only $D(n+1)$ earlier positions by the digit bound before success. The phase orbits can be found at order $k$ since their groups stabilize by order $\lceil\log_2 b\rceil$. There is no claim of a practical computation or an explicit cutoff on the base.

## 1. Two bounds at a finite height

Write $T=b^n$, $n\ge k-1$. There are two estimates in which we do not first take the height limit at fixed base.

**A fixed margin.** For any fixed $\eta>0$, if $-2b\le a\le b(\Xi-\eta)$, from height $o(bT)$ at an arbitrary clock on $[0,T]$ the peak is $o(bT)$ as $b\to\infty$. This is the weighted upper argument of SpeedFront, Sections 3–5, for a single time period. We detail the quantifier here. On a contrary sequence first take a weak limit of the measures and a limit of $a/b$. For each fixed weight exponent $\lambda>0$ choose the number $p$ of small spatial digits and the group size $M$ fixed as in that proof. The number of free higher digits $n+1-p$ tends to infinity. The initial mass relative to a whole spatial interval tends to zero: for each fixed fraction $\delta$ cover the initial part by $\lceil\delta b\rceil$ intervals of size $T$, charge at most $O_\lambda(\delta+1/b)$ and then shrink $\delta$. The removed mass and shortened groups cost $O_{p,\lambda,M}(1/b)$ of a whole interval after the erasure width is fixed. No finite rotation estimate in that proof uses the number of higher digits. Thus the same limiting budget $e^{-\lambda\eta}$ holds for the normalized weight of a proposed fixed gain, on first choosing $p,M$ and the cutoffs as in SpeedFront. A fixed first fraction $\delta>0$ of the spatial interval has limiting weight fraction $(1-e^{-\lambda\delta})/(1-e^{-\lambda})$, by summing over its first digit. Choosing $\lambda$ large excludes such a gain. This reasoning also applies to $[0,bT]$ in units of $b^2T$.

Conversely at $a/b\ge\Xi+\eta$, $a/b\le0.6$, there is a success of the finite test at $n=k$ on every orbit. Use the finite block in SpeedFront, Sections 1–2, of spatial order $p$ bounded in terms of $\eta$, beginning in the required residue at a height in $[0,D)$. Use the signed lower rule of order $k+1$ below zero with no added boost. The initial block argument works from this nonnegative entry. All subsequent waits are at orders at least $p$, and at the time of the large target the unhit deficit is at most $b^p$. This is also the fixed-margin case of the mesh argument in [RelativeSpeedB, Section 2](RelativeSpeedB.md). Only this deficit is needed, so no last-step recovery at the tested order is required. The last nonnegative portion witnessing the near hit starts at height at most $D(k+1)+2b$, even if it is a fresh crossing. It is an allowed upper witness with the original phase parameter. The error $b^p$ fits inside $\Gamma_k$.

These two bounds prove existence and the asymptotic formula in (2). Delaying a successful witness by one step gives an upper witness at $a+1$ on $\mathcal P_{r-1}$ by $s(i+1)\le1+s(i)$, dropping a last step if necessary. The change of $b^4$ in the allowance covers the possible lost gain $D(n+1)+a$. This proves the adjacent inequality.

**A cell with a larger starting allowance.** For $-b/10-1\le a\le0.56b$, any nonnegative upper portion from height at most $\theta bT$, $\theta=1/20$, at any clock in $[0,T]$, satisfies
$$
             \operatorname{peak}\le bT+T^{1/4},\qquad
                         x(T)\le bT+2b\quad\text{if present}.      \tag{5}
$$
Indeed the normalized bound preceding (6) of [FiniteSpeedB](FiniteSpeedB.md) uses no phase or lower coefficient condition. Use its parameter $Z=\log b$. It bounds the running maximum in units of $bT$ by $\theta+i/T+O((\log b)^{-7})$ up to normalized height two. Thus a hit of $bT$ is later than $0.9T$. On the excess above $bT$ remove the time prefix $\lfloor0.9b\rfloor T/b$. The new coefficient is at most $a+1-\lfloor0.9b\rfloor<-b/4$. The crossing height is $O(b(n+1))$. By the arbitrary-floor bound in [FasterMargin](FasterMargin.md) on this cycle the excess remains below $b^{3p_n}$ with $p_n=\max(h_0,\lceil\log_b(4b(n+2))\rceil)$, where $h_0$ is the small order of that result. We have $3p_n+2<n/4$ uniformly. Prefix subtraction preserves the ordered phase and a carry in position gives only an upper inequality.

In the last $b^{3p_n+1}$ clocks the time digit sum is at least $D(n-3p_n-1)$. Above $bT$ the digit sum of the input is at most $1+D(3p_n+1)$. Any inherited excess ends in this interval and a fresh crossing from below cannot persist for two steps there. At the final output the crossing overshoot is at most $D+a-1$, by the last clock digit sum $Dn$ and the largest value of $F$ below $bT$. This proves (5).

## 2. Propagating a failed finite test

Choose any fixed $0<\eta<1/(1000(D_0+50))$ and put
$$
                   a_-=\lfloor(\Xi-\eta)b\rfloor .
$$
For large $b$, all $a_-\le a\le f_r$ are in the coefficient range of (5), and $f_r-a_-\le2\eta b$. Use integer $i\ge0$, $a=a_-+i<f_r$, and
$$
               m_i=k+(D_0+40)i,\qquad \rho_i=\eta+2i/b .
$$
Then $m_i\le2k$ and $\rho_i<\theta$. We claim at every $n\ge m_i$ with $T=b^n$:

1. the test at $a,n$ fails, using its formula also beyond the original search range;
2. on $[0,bT]$ from any entry at most $\theta bT$, the peak is at most $\rho_i b^2T$.

At $i=0$ both statements follow from the fixed-margin estimate, at lengths $T$ and $bT$ respectively. At $i\ge1$ use induction first on $i$ and then on $n$. Failure at $m_i$ holds by the test definition. Suppose failure at $n$. In the first cell of length $T$ use (5). In the second remove time $T$ and position $bT$ on nonnegative excesses. The inherited excess at the cut and all fresh entries fit $H_n$. Indeed these have height at most $2b$ or $D(n+2)+2b$. The matching prefixes preserve the coefficient and the orbit. Thus in this second cell
$$
                             x<2bT-\Gamma_n(a).                    \tag{6}
$$
If the position prefix incurs a carry, subadditivity suffices. An original entry in this cell is below the first pivot.

On later excesses over $2bT$ use time origin $2T$. Every crossing has delay at least $\Gamma_n(a)/I_n$, $I_n=D(n+2)+2b$, and height at most $I_n$. This follows from (6) and the digit bound below the pivot, also for a later original entry. The translated upper coefficient is $a$. At a local entry clock $t$ with further inputs choose $V=b^l\le t<bV$. Then
$$
                    V\ge b^{n-D_0-11}/I_n,\qquad
                    l\ge m_{i-1},\qquad I_n\le\theta b V .
$$
For the latter two inequalities use $I_{m_i}=O(b^2)$, the margin of forty orders, and monotonicity of $b^n/I_n^2$. Remove $V$ from time alone on $[V,bV)$. This costs one in the coefficient and rotates the phase inside the same orbit. The induction at $i-1$ bounds the excess by $\rho_{i-1}b^2 V$, within the starting allowance for the next power $bV$. Repeat up to the end of this portion. Every power used is at most $T$, since the original horizon after removing $2T$ is $(b-2)T$. An entry on the last output needs only the crossing bound. Adding back $2bT$ proves assertion 2. This bound excludes success at height $n+1$ since $H_{n+1}\le\theta bT$ and $\rho_i\le5\eta$, closing the induction.

For $h>2k$ apply assertion 2 at $n=h-1$ and then decrease $\eta$ arbitrarily. All smaller coefficients down to $-2b$ use the fixed-margin estimate. Below $-2b$ the invariant ceiling of [SpeedB, Section 1](SpeedB.md) suffices. This proves (3). $\square$

The [finite checks](verify_fast_bracket.py) test the finite allowance, prefix removal, delayed lower order and passage arithmetic. They do not run the large-base algorithm to a specific cutoff.
