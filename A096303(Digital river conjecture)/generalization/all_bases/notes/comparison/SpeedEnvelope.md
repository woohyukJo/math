# A power saving below the speed-$b$ boundary

Fix $b$ sufficiently large, $D=b-1$, $s=s_b$ and $F(x)=x+s(x)$. Use any stable nonzero doubling cycle modulo $D$, with representatives $d_i$ and uniform measure $\mu$ on $d_i/D$. Let $a_0$ be the ordered upper threshold on this cycle, and write
$$
 U=\sup_z\int\{z+x\}\,d\mu(x),\qquad
 \xi_0=U+a_0/b,\qquad \omega=1-\xi_0,\qquad L=\log b.
$$
All constants in the estimates below are absolute unless a subscript indicates dependence on fixed parameters. We study
$$
 x_{i+1}\le F(x_i)+a-s(i),\qquad x_i-i+a-1\equiv d_i\bmod D, \tag{1}
$$
allowing any rotation of the cycle, any nonnegative entry clock and nonnegative states. The result applies in particular to the exact comparison.

## 1. Statement

Put $m_0=\lceil L^{60}\rceil$, $T=\lceil b/m_0\rceil$ and
$$
       \lambda_0=\frac{L-150\log L}{\omega}.
$$
Here $\omega\gg L^{-2}$ uniformly by Section 2 below. For each integer $|a|\le2b$ put $\xi=U+a/b$. At $P=b^h$ let $g_h(\xi)$ be the maximum height divided by $T bP$ from an entry of height at most $h^{12}$ on the clock interval $[0,TP]$. Take the maximum over all allowed paths and entry clocks, and set $g(\xi)=\limsup_{h\to\infty}g_h(\xi)$.

**Theorem.** For $\xi_0\le\xi\le1$ one has
$$
 \boxed{\quad
    g(\xi)\le 2\exp\!\left(\xi-1-\lambda_0(1-\xi)-(1-\xi)^2\right)
       \ \le\ 2\left(\frac{L^{150}}{b}\right)^{(1-\xi)/\omega}.
       \quad} \tag{2}
$$
For $\xi<\xi_0$ one has $g(\xi)=0$. Thus a fixed fraction of the way from the upper threshold to $1-U$ in the coefficient divided by $b$ gives a power bound on the growth per clock, measured in units of the speed $b$.

The proof uses two scales of the **same limiting upper bound**, with the limit only in the height at each fixed $b$. At an argument where the ratio to the proposed bound is largest, the smaller cells would have to approach equality in an exponential-weight estimate over almost every time period. The integer parts of time and space change at different rates. This forces a quantitative loss. An additive term from discarding an incomplete initial spatial interval determines how far we can approach the exponent one in (2).

## 2. Width of the parameter interval and a first bound

Put $H=\tfrac12\int\|x\|\,d\mu(x)$, where the norm denotes distance to an integer. We have $H\gg1/L$ by [PhaseSpeed](PhaseSpeed.md). For any $z$, use the oriented distances $v(x)=1-\{z+x\}$. Then $\|2x-x\|\le v(2x)+v(x)$ by the triangle inequality on the circle. Invariance gives $1-U\ge H$. By [BroadRows](../rivers/BroadRows.md) and [FasterMargin](FasterMargin.md),
$$
          \frac{a_0}b\le-\Lambda(\mu)+\eta_b+2/b
             \le\frac H{1+2H}+\eta_b+2/b .
$$
This gives $\omega\gg H^2\gg L^{-2}$. Also $\xi_0\ge1/4$ eventually since $U\ge1/2$ and $|1-a_0|\le b/5+O(1)$. In particular $\lambda_0=O(L^3)$. Below $a_0$ the linear peak bound gives $g(\xi)=0$.

For all the coefficients in our range we first have
$$
                            g(\xi)\le e^{\xi-1}+O(L^{-60}). \tag{3}
$$
Use [GroupSpeed, Sections 1–4](GroupSpeed.md) with $\epsilon=1/20$. Each time interval of $P$ clocks adds at most $(e^{\xi-1}+O(b^{-1/5}))S^h$ to its nondecreasing weight function, where $S=\sum_{i=0}^{D}\exp(-i/b)$. A complete position interval of size $bP$ with index $j\le20T$ has weight at least
$$
             e^{-j/b}\big(1-O(b^{-1/4})\big)S^h .
$$
Indeed remove the row prefix $j$ and use the same erased-weight sum over orders through $h$, including the rows erased at its left endpoint. No higher order occurs since $20T<b$. Within the first $20T$ such intervals the lower bound is $(1-O(L^{-60}))S^h$. The initial height has negligible weight at fixed $b$ as $h\to\infty$. Since $\xi\le3$, the trajectory cannot reach the end of all $20T$ intervals. Counting the complete ones and allowing one extra proves (3). In particular $g\le10$ for all sufficiently large $b$.

## 3. Removing a pair of prefixes inside a shorter time interval

Use normalized time $t=i/P$ and normalized running maximum $y(t)$ in units of $bP$, with constant extensions at the ends of a path. We use only the values at integer multiples of $1/b$. Split each of the $T$ unit periods into $m_0$ intervals of lengths $\Delta t$ equal to $\lfloor b/m_0\rfloor/b$ or $T/b$, with endpoints on this grid. Let $w=T/b$. For each interval with left time $t$ and $y=y(t)$ put $z=\{y\}-\{t\}$.

If $y$ increases on this interval there is a coefficient with parameter $\xi'$ such that
$$
              \xi'\le\xi+z+O(w),\qquad
              \Delta y\le \Delta t\,g(\xi')+O(1/b)+o_h(1). \tag{4}
$$
We use this only for $\xi_0\le\xi<1$. The little-oh term is at fixed $b$.

Indeed put $Q=P/b$, $q=\lfloor b y\rfloor$ and use position pivot $(q+1)P$. If this pivot is not attained just charge $\Delta y\le1/b$, using $a'=-2b$ for the parameter in (4). Otherwise take the last nonnegative portion above it ending at the new maximum. The crossing into this portion has height $O_b(h)$ by the digit bound from Section 2, below $(h-1)^{12}$. Take time origin $jQ$ at or immediately before the crossing, so $j=\lfloor i_{\rm crossing}/Q\rfloor$. A crossing exactly at the right endpoint needs only the single-step error and the same $1/b$ charge.

All remaining input clocks are in the same $P$-period as the crossing. On subtracting $jQ$ from time and $(q+1)P$ from the state, the clock prefix adds exactly and the position prefix gives an upper inequality by subadditivity. The coefficient becomes
$$
                           a'=a+s(q+1)-s(j).
$$
The phase is unchanged up to a rotation by the time shift. The new clock is nonnegative and starts below $Q$. It ends no later than $TQ$, since the pivot $jQ$ is at or after the left endpoint of the chosen interval. Thus use the defining test at exponent $h-1$. The height in normalized coordinates is bounded by $(T/b)g_{h-1}(\xi')$, apart from the initial $1/b$ charge, where $\xi'=U+a'/b$. There are finitely many such coefficients at fixed $b$.

We have $s(q+1)\le s(q)+1\le b\{y\}+20T+1$ by Section 2, and $s(j)\ge b\{t\}$ by the clock alignment. This gives the first inequality of (4), and $|a'|\le2b$ since $a_0\le a\le b(1-U)$. A position carry can only lower the required upper bound. Replacing $T/b$ by $\Delta t$ costs at most $10/b+o_h(1)$, proving (4).

## 4. At a maximizing parameter

Set
$$
     f(x)=\exp\big(x-1-\lambda_0(1-x)_+-(1-x)_+^2\big).
$$
Suppose $\max g(\xi)/f(\xi)>2$ over the finite coefficient range in Section 1. Choose a maximizer $\xi$. By Section 2 it lies in $[\xi_0,1)$, and, writing $G=g(\xi)$ and $\rho=L^{-4}$, we have for large $b$
$$
 G>2f(\xi)\gg L^{150}/b,\qquad
                       1-\xi\ge 10\rho. \tag{5}
$$
The first bound uses $f(\xi)\ge f(\xi_0)$ and $\lambda_0\omega=L-150\log L$. If $1-\xi<10\rho$, then $f(\xi)=1-o(1)$ since $\lambda_0=O(L^3)$, contradicting (3).

Choose a sequence attaining this limsup. For fixed $b$ pass to a subsequence on which $y(t)$ at all the grid endpoints has a limit. We may work on the original sequence with errors tending to zero before taking limits, so that fractional parts at integer heights have their actual values. The total increase of $y$ tends to $TG$. Put $\lambda=1+\lambda_0+2(1-\xi)$. For $|z|\le1$,
$$
      f(\xi+z)\le f(\xi)\exp\big(\lambda z-\min(z^2,(1-\xi)^2)\big). \tag{6}
$$
This follows by expanding the square when $\xi+z\le1$ and using the slope one above that point. The function is increasing and its logarithmic slope on the relevant bounded interval is $O(L^3)$. By (4), maximality and (6),
$$
  \Delta y\le \Delta t\,G e^{\lambda z}
        \big(1-\tfrac12\min(z^2,(1-\xi)^2)+O(L^3w)\big)
              +O(1/b)+o_h(1). \tag{7}
$$
This also covers intervals charged only $1/b$ and those with zero growth. We have the two additional bounds
$$
 \Delta y\le12\Delta t,\qquad
             |z|\le\rho^2\quad\Longrightarrow\quad
                    \Delta y\le(1-\rho)\Delta t . \tag{8}
$$
These hold on the sequence for sufficiently large $h$ at fixed large $b$, by (3)–(5) and $1/(b\Delta t)=O(1/T)$.

## 5. A definite loss during every period

In each unit time period consider the intervals with left fractional time in $[\rho,2\rho]$. The total length of those with
$$
                             |z|>\rho^2/100
$$
is at least $\rho^2/1000$. Otherwise there are two left endpoints with $|z|\le\rho^2/100$, one in the first quarter of this time range and one in the last quarter, since $w=o(\rho^2)$. Write $d$ for their time difference, so $d\ge\rho/2$. The increase of $y$ between them is at least $d-2\rho^2/100$ by monotonicity of the integer part. By (8) it is at most $(1-\rho)d+12\rho^2/1000$, a contradiction.

Put $W_\lambda(y)=\int_0^y e^{-\lambda\{s\}}\,ds$. Except on intervals where the integer part of $y$ increases, the increment in $W_\lambda$ is at most $e^{-\lambda\{y\}}\Delta y$. On an interval where it increases add at most $12w$ to this upper bound. There are at most $TG+1+o_h(1)$ such intervals. Multiply (7) by $e^{-\lambda\{y\}}$ and sum over the grid. The $e^{\lambda z}$ factor then leaves exactly $e^{-\lambda\{t\}}$. In the time range just considered this weight is at least $1/2$, since $\lambda\rho=o(1)$. There the loss from the minimum in (7) is at least a fixed multiple of $\rho^4$ on a total length at least $\rho^2/1000$ in every period. Replacing the left endpoint sum of time weights by its integral costs at most $O(T\lambda w)$, including all the seams.

Write $A_\lambda=\int_0^1 e^{-\lambda s}\,ds$. Since $|W_\lambda(y)-A_\lambda y|\le1$, the result on taking the limsup and dividing by $T$ is
$$
 A_\lambda G
 \le A_\lambda G-c_*G\rho^6+
                    O(G L^3 w+1/T)
$$
for some absolute $c_*>0$. The additive $O(1/b)$ per interval costs $O(m_0/b)=O(1/T)$ here. But $\rho^6=L^{-24}$, $L^3w=O(L^{-57})$ and $1/T=O(L^{60}/b)=o(G\rho^6)$ by (5). The contradiction proves (2). $\square$

## 6. A longer exclusion at nonzero starting heights

For clarity return to the convention of [RaisedCoefficient](../rivers/RaisedCoefficient.md), using $P=b^h$, $Q=P/b$. Take $a_0\le a\le b(1-U)$, $\xi=U+a/b$ and $\theta\ge0$, with
$$
                       D_* =1-\xi-\theta \ge L^{-3}.
$$
For every sufficiently large $h$ an entry at most $\theta P+o(P)$ cannot reach $(\theta+D_*/4)P$ by clock
$$
                        \left\lfloor D_* e^{\lambda_0 D_*/2}/100\right\rfloor Q . \tag{9}
$$
The adjoined $o(P)$ is at fixed $b$ as usual. The assertion is useful when the displayed multiplier is large.

Indeed split the clocks in units of $Q$ as in Section 3 and the heights in units of $P$. Stop at the first crossing of the stated level. The left position prefix in every subinterval then has digit sum at most $b(\theta+D_*/4)+1$. Thus in (4) the coefficient parameter is at most $1-3D_*/4+1/b\le1-D_*/2$. Although the initial height is now of order $P$, removing the next pivot still gives the same small crossing height used in (4). The number of whole periods in (9) is at most $\sqrt b$, so $|a'|\le2b$ as before. By (2) and the zero bound below $\xi_0$, the total increase per period is at most
$$
                  2e^{-\lambda_0D_*/2}+O(1/T)+o_h(1).
$$
Since $\lambda_0 D_*\le L$, the second term is negligible. This excludes the required gain. More generally $1/2$ in the exponential may be replaced by any fixed $\nu<1$, using a target $\theta+(1-\nu)D_*/2$ and replacing $1/100$ by $(1-\nu)/100$.

For cycles of length at least $b^{3/4}$, [GroupSpeed](GroupSpeed.md) gives $U=1/2+O(b^{-1/5})$. In particular when $|a|\le b/5$ and $a\ge a_0$, starting at height at most $(1/2-a/b-\epsilon)P$ for fixed $\epsilon>0$ precludes a hit of $P$ for at least $b^{\epsilon/4}Q$ clocks for large $b$. On the other side, from clock zero and height at least $(1/2-a/b+\epsilon)P$, [SpeedB, part 1](SpeedB.md) forces a hit by $Q$. For the latter assertion subtract the greatest multiple $jQ$ of $Q$ below the starting height, if the target has not yet been hit. The coefficient becomes $a+j\ge b/2+\epsilon b-1$ while the excess is below $(b-j)Q$. Thus the time bound is $(b-j)Q/b+1\le Q$. The upper exclusion concerns (1), the lower guarantee concerns the exact rule. The two apply simultaneously to the exact rule.

## 7. A wider range of initial heights in the count of exceptional paths

With the notation of [RaisedCoefficient](../rivers/RaisedCoefficient.md), let
$$
 \sigma=\frac1{1000}\left(\frac{\log L}{L}\right)^{1/3},
 \qquad J'=\lfloor b\sigma\omega\rfloor .
$$
Uniformly for $a_0\le a\le C+4$, entries below $J'Q+o(P)$ cannot reach $P/2$ by clock $(\Delta+6)Q$ for large $h$. In fact $\eta_b=b^{-(1000/30)\sigma}$, so $(a-a_0)/b=o(\sigma\omega)$ and $\Delta+6\le b^{1-6\sigma}$. Until a first attainment of $2\sigma\omega P$, repeat the subinterval argument in Section 6. Its local parameter is at most
$$
                 \xi_0+3\sigma\omega=1-(1-3\sigma)\omega .
$$
By (2) its bound for the increase per period in position units $P$ is
$$
       2(L^{150}/b)^{1-3\sigma}+O(1/T)+o_h(1)
                        \le b^{-1+4\sigma}+o_h(1).
$$
The alternative in [BaseScales, Section 3](../common/BaseScales.md) uses $30\sigma,32\sigma$ in place of $4\sigma,6\sigma$ and gives the same total bound. With the displayed choice, after at most $b^{1-6\sigma}$ periods this gives $o_b(\sigma\omega)$ in the limit superior as $h\to\infty$, precluding the first attainment.

Thus the initial-height allowance $J$ in [FirstUnitCoefficient](FirstUnitCoefficient.md), [RecordLaunches](RecordLaunches.md) and [IntermediateCounts](IntermediateCounts.md) can be replaced by $J'$ in the following sense. For the first note we only require the upper cell exclusion at $C$ and below, by $(\Delta+5)Q$. In the second, (7) uses the same exclusion at the smaller scale and the same fixed integer clock cutoff. In the third we can consequently test the larger threshold $J'B/b$ in the definition of a high record. Formula (3) of IntermediateCounts holds for $K=J'-l-6$ and the correspondingly narrower set of endpoints $[J'B,(d-J')B]$. The physical application for $d=b-3$ uses the wider right-hand entrance range $[P-J'Q-o(P),P+H+o(h)]$ of block 2, by the exclusion just proved at $C+2$. The left-hand entrance is unchanged. For long cycles this gives the order $b(\log\log b/\log b)^{1/3}$ for the number of records charged per exceptional exponent.

There are two different uses of the earlier allowance in [RecordRuns](../rivers/RecordRuns.md). The present argument does **not** replace the number of blocks by $J'$: for an index $j$ approaching $J'$ one would need a clock cutoff of order $jQ$ at coefficient $C+j$. Here we only asserted the new exclusion up to $C+4$.

The [finite checks](verify_speed_envelope.py) test prefix removal, the supporting exponential and the weighted loss in a period. They do not compute a large-base cutoff.
