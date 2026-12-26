# A unit speed bound in a growing interval above the threshold

Let $D=b-1$, $s=s_b$, $F(x)=x+s(x)$. Use the unit-stride ordered upper comparison modulo $D$ on any one stable nonzero cycle, with starting phase in a nonempty set $\mathcal P$ preserved by every sufficiently high aligned clock translation. Write $A$ for the upper threshold on this set. Use the notation of [PhaseBridgeGrid](PhaseBridgeGrid.md). No exact exit assumption is needed.

**Theorem.** For all sufficiently large $b$, uniformly in the cycle and allowed set, there is an allowance $J_b\gg b/(\log b)^4$ with the following properties. Take any integer $0\le j\le J_b$ and the ordered upper rule
$$
 x(t+1)\le F(x(t))+A+j-s(t),\qquad
 x(t)-t+A+j-1\equiv 2^t p\pmod D,\qquad p\in\mathcal P. \tag{1}
$$
With $P=b^h$, $Q=P/b$ and $h\to\infty$ at fixed $b$,

1. No path from height at most $M Q+o(P)$ can reach $P-o(P)$ by clock $N Q$ along arbitrarily large heights, for $0\le M,N\le J_b$. Arbitrary nonnegative entry clocks are allowed.
2. Every record limit from zero at coefficient $A+j$ is at most the line of slope one on its entire interval.

Consequently the terminal reduction of [PhaseBridgeSeveral](PhaseBridgeSeveral.md) needs no extra bound on the spread of the upper thresholds for sufficiently large bases. See Section 6 below.

The main step uses the residue of a last passage time **inside** the current clock cell. It can be subtracted from the coefficient when bounding the time needed to get through a smaller spatial cell. Thus successive steps which do not cross a clock boundary have progressively less available digit sum.

## 1. A lower bound for the time from zero

Put
$$
 B=\lfloor b/(\log b)^2\rfloor,\quad B_0=\lfloor B/2^{16}\rfloor,\quad
 \rho=\lceil\log b\rceil,\quad K=\left\lceil B_0^{\rho/(\rho+1)}\right\rceil,
 \qquad J_b=\left\lfloor\frac{K}{1000\rho^2}\right\rfloor .
$$
In particular $K\ge B_0/e$ and $K\gg\rho^3$ for sufficiently large $b$. All logarithms without a subscript are natural.

Use a record limit $f$ as in [CriticalSpeed](../comparison/CriticalSpeed.md), obtained from running maxima on the scale $P$, with initial constant extension if the start is late. For each terminating level $y$ with $f(0)\le y<f(T)$, where $T$ is the end of the time interval, write $g(y)$ for the last clock at that level. At coefficient $A+j$ it is terminating with
$$
                           S(g(y))\le S(y)+j . \tag{2}
$$
Here $S$ denotes digit sum on terminating expansions. This is the phase-restricted last passage theorem together with [GrowthEquivalence](../comparison/GrowthEquivalence.md).

For $0\le p\le B$ let $m(p)$ be the minimum of $b$ and all integers $\lfloor b g(1)\rfloor$ obtained at coefficients $A+j$ with $0\le j\le p$, from record limits with $f(0)=0$ and $f(T)>1$. Use $b$ if there are no such limits. Thus $m$ is nonincreasing. Always
$$
                              m(p)\ge2 . \tag{3}
$$
Otherwise the fractional part of $b g(1)$ is at most $(B+1)/b$ by (2), so $g(1)\le (1+(B+1)/b)/b$. Use the local cost proof in Section 1 of PhaseBridgeGrid at scale $Q$ in place of $P/b$ for the clock and $P$ for the position. More explicitly, with $r=e^{-1/b}$, $L=\sum_{i=0}^D r^i$, the required increase of the monotone function in [PhaseSpeed](../comparison/PhaseSpeed.md) is at least $(1-O(1/b)-o_h(1))L^{h-1}$ through $P-o(P)$. For the first $Q$ clocks the available increase is at most $(1-0.0005H_\mu)L^{h-1}$ by its Section 3, where $H_\mu\gg1/\log b$. The cost hypothesis there still holds: $j/b\le1/(\log b)^2=o(H_\mu)$ and the lower path at the coefficient in [FasterMargin](../comparison/FasterMargin.md) exists on any chosen starting rotation. Thus $(1-A-j)/b\ge-1.001H_\mu$, just as in PhaseBridgeGrid. The additional $B+2$ intervals of $Q/b$ clocks cost at most $O((B+2)L^{h-2})$. This relative error is $O(1/\log^2 b)$, below the margin. The path in the approximating sequence must have attained $P-o(P)$ before the end of these intervals. This contradiction proves (3).

## 2. What happens before the next change in the integer part

Consider any record limit at $0\le j\le B$. We use consecutive interior levels $i/b$, starting with some $i_0\ge1$. Require that $f(0)<i_0/b$ and that the last level used is strictly below $f(T)$. Write
$$
 t_i=g(i/b),\qquad n_i=\lfloor b^2t_i\rfloor=b u_i+z_i,\qquad
 u_i=\lfloor b t_i\rfloor,\quad 0\le z_i<b .
$$
For a step $i\to i+1$ put $p=j+i\le B$. We have $s(n_i)\le p$ by (2), hence $d_i=p-z_i\ge0$. If $u_{i+1}=u_i$ then
$$
                n_{i+1}-n_i\ \ge\ m(d_i),\qquad
                d_{i+1}\le d_i+1-m(d_i). \tag{4}
$$

**Proof.** Choose a time $t>t_{i+1}$ still in the limiting interval with $b^2t<n_{i+1}+1$. In particular the time prefix $n_i$ can be removed all the way through this time without a carry, since $n_{i+1}<(u_i+1)b$. At $n_i/b^2\le t_i$ the running maximum is at most $i/b$. By $t$ the maximum strictly exceeds $(i+1)/b$.

On the approximating paths take the last nonnegative portion above $iQ$ ending at a record by $t$ strictly above $(i+1)Q$ by a fixed fraction of $Q$. Start it no earlier than clock $n_i P/b^2$. Its first excess is $o(P)$ by the initial bound or by the $O_b(h)$ crossing bound on a single step. Subtract $iQ$ from position and $n_iP/b^2$ from clock. Subadditivity in the position and exact digit addition in the clock give the upper comparison at coefficient
$$
                 A+j+i-s(n_i)\ \in\ [A,A+d_i].
$$
The residue expression is unchanged modulo $D$ and the new clock origin induces an allowed phase rotation for all large $h$. Take a record limit of this translated portion on scale $Q$. It starts at zero and rises strictly above one by clock at most $b(t-n_i/b^2)$. Its integer part for the last passage of one in units $1/b$ is therefore at most $n_{i+1}-n_i$. This proves (4) including when the original record had plateaus. $\square$

## 3. A decreasing function of the remaining budget

Define
$$
 \beta(p)=\frac1{100\rho^2}\left(\frac{B_0}{p+K}\right)^\rho
                    \qquad(0\le p\le B).
$$
We show $m(p)-1\ge\beta(p)$ simultaneously. The following calculation applies whenever $0<\lambda\le1$ is such that
$$
        m(p)-1\ge r(p):=\lambda\beta(p)\qquad(0\le p\le B).
$$
Extend $r$ to real arguments by its formula, and put
$$
             \Psi(x)=\frac{x+K}{(\rho+1)r(x)},\qquad \Psi'(x)=1/r(x).
$$
Since $K^{\rho+1}\ge B_0^\rho$, we have $r(0)\le K/(100\rho^2)$. At a step with $u_{i+1}=u_i$, (4) implies $d_{i+1}\le d_i-r(d_i)$. Hence
$$
 \Psi(d_i)-\Psi(d_{i+1})\ge
 \frac{r(d_i)}{r(d_i-r(d_i))}
 =\left(1-\frac{r(d_i)}{d_i+K}\right)^\rho
 \ge 1-\frac1{100\rho}=:\theta .
$$
The argument in the denominator is nonnegative since $d_{i+1}\ge0$.

Let $v_i=\Psi(d_i)/\Psi(p)\in[0,1]$ with $p=j+i$. The denominator increases, so on the same step $v_{i+1}-v_i\le-\theta/\Psi(p)$. When $u$ increases we have $v_{i+1}-v_i\le1$. In either case
$$
 u_{i+1}-u_i\ge
 \frac{\theta}{\Psi(p)+\theta}
 +\frac{\Psi(p)}{\Psi(p)+\theta}(v_{i+1}-v_i).
$$
The coefficient of the difference is increasing and between zero and one. Summation by parts therefore bounds the total of the difference terms from below by $-1$ on any consecutive range. Moreover $1/\Psi(p)\le(\rho+1)/(100\rho^2)$, so
$$
 \frac{\theta}{\Psi(p)+\theta}
 \ge\left(1-\frac1{10\rho}\right)
           \frac{(\rho+1)r(p)}{p+K}.
$$
For steps from $p=a+1$ through $p=B_0$, integrate the decreasing right side from $a+1$ to $B_0+1$. The total increase of the $u_i$ on these steps is at least
$$
 \left(1-\frac1{10\rho}\right)\frac{\rho+1}{\rho}
                \big(r(a+1)-r(B_0+1)\big)-1
 \ \ge\ \left(1+\frac1{2\rho}\right)r(a)-2 . \tag{5}
$$
For the last inequality use $r(a+1)\ge(1-\rho/K)r(a)$, $K\gg\rho^3$ and $r(B_0+1)\le1/(100\rho^2)$.

## 4. Closing the simultaneous estimate

For the remaining steps $B_0<p\le B$, use only (3) and (4). Put $y_i=z_i/p$. If $u_{i+1}=u_i$ then $y_{i+1}-y_i\ge1/(p+1)$, since $z_{i+1}\ge z_i+2$ and $z_i\le p$. If $u_{i+1}>u_i$ the difference is at least $-1$. Consequently
$$
 u_{i+1}-u_i\ge\frac1{p+2}-\frac{p+1}{p+2}(y_{i+1}-y_i).
$$
Again the weighted differences cost at most one, so these steps give at least $\sum_{p=B_0+1}^{B}1/(p+2)-1>8$ changes in the integer part, for sufficiently large $b$.

If the minimum of $(m(p)-1)/\beta(p)$ over $0\le p\le B$ is at most one, use this minimum as $\lambda$ in Section 3. At a minimizing $a$ we have $m(a)=1+r(a)$. Since $m(a)\ge2$, we have $a<B_0$ and $m(a)<b$. Take a record limit attaining $m(a)$, with actual coefficient $A+j$, $j\le a$. Use all steps $a+1\le p=j+i\le B$ in Sections 2–4. These are available since $i\ge1$, $i+1<b$, and the record rises from zero to strictly above one. The total increase of $u_i$ is at most $\lfloor b g(1)\rfloor=m(a)$. But (5) and the remaining steps give strictly more than $r(a)+1$. This contradiction proves the simultaneous estimate.

Using a minimum ratio here is essential to the argument: the parameter $d_i$ in (4) may be **smaller** than the parameter of the original comparison. A downward induction on that parameter alone would not justify (4) at the required strength.

## 5. The two conclusions

For conclusion 1 it suffices to use $M=N=J_b$. Take a record limit of a contradicting sequence on $[0,N/b]$. Use the steps from $i=M+1$ through $B-j$. All levels used in the sum are strictly between the records at the endpoints. Take $\lambda=1$ and $a=j+M$ in (5). Since $a\le2J_b$, $K=\lceil B_0^{\rho/(\rho+1)}\rceil$ and $\rho\to\infty$,
$$
 r(a)\ge(1-o(1))\,\frac{K}{100\rho^2} .
$$
Indeed the rounding changes $B_0^\rho/K^{\rho+1}$ by $1+o(1)$ and $(1+a/K)^{-\rho}=1+o(1)$. Thus (5) exceeds $J_b$, but the entire clock supplies at most $J_b$ in these units.

For conclusion 2, if a record from zero strictly exceeds one before clock one, (2) gives $g(1)\le(1+j)/b$ by $g(1)<1$. This contradicts $m(j)-1\ge\beta(j)>j$. The same prefix subtraction as in [PhaseBridgeGrid, Section 3](PhaseBridgeGrid.md) gives $f(t)\le t$ everywhere. This proves the theorem. $\square$

## 6. All rotations of one cycle

At the thresholds $a_r$ in [PhaseBridgeSeveral](PhaseBridgeSeveral.md), the stable rotations all belong to the same cycle and hence have the same rotation measure. The upper and lower bounds of [FasterMargin](../comparison/FasterMargin.md), with margin $\eta_b$, imply
$$
 \max a_r-\min a_r\le2b\eta_b+O(1)=o\big(b/(\log b)^4\big).
$$
Indeed the bounded side applies to arbitrary fixed floors, and on the growing side one may choose an exact start with nonnegative count in any desired rotation. The assumed exits identify the thresholds modulo $m$ with the corresponding stable ones modulo $D$. Since $\eta_b$ decays faster than any inverse power of $\log b$, conclusion 1 supplies all crossing bounds needed in PhaseBridgeSeveral.

The [integer checks](verify_phase_bridge_several.py) test the shifts and the subdivision inequalities at finite sizes. They do not estimate a growth threshold from a sample.
