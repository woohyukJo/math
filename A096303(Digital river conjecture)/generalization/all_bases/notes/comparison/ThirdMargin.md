# A normalized cost margin of any power below one third

**Status.** Hand argument improving [PowerMargin](PowerMargin.md). It concerns the integer comparisons, uniformly over every cycle and every order of the target. It has no effective first base.

**Theorem.** Let $0<\gamma<1/3$ be fixed. For all sufficiently large $b$ the theorem of [PowerMargin](PowerMargin.md), with both its lower and upper conclusions, holds with
$$
       \boxed{\quad
         \varepsilon=b^{-\gamma},\qquad
         h=2+\left\lceil\frac65
                   \sqrt{\frac{\log b}{\log\log b}}\right\rceil .
             \quad}                                                \tag{1}
$$
In particular the exact finite-peak thresholds $c_i$ on **all** rotation orbits of a nonzero stable doubling cycle satisfy
$$
                      |c_i+b\Lambda(\mu_b)|\le b^{1-\gamma}+2 .      \tag{2}
$$
Here $\mu_b$ assigns equal masses to the phase fractions on the full cycle. The implied condition on $b$ depends only on $\gamma$.

There are three changes. At the lowest scale we sample along the moving reference itself. A shift by one in the first velocity function costs exactly one in velocity. At all higher scales we compare on any integer number of periods up to a common maximum, allowing a shortened cell at either end.

## 1. Sizes

Keep the notation and equations (1), (4) of PowerMargin. Put
$$
 \begin{gathered}
 N=\lfloor b^{2/3}\rfloor,\quad
 \tau=\varepsilon/(h+1)^3,\quad e_j=10j\tau,\quad
                    \eta_j=e_j+4\tau,\\
  G=2^{-h-22}\varepsilon^2,\qquad
  G_s=2^{-h-16}\varepsilon,\qquad
  \gamma<\beta<1/3 .
 \end{gathered}
$$
Write $\lambda=\Lambda(\mu_b)$. By [DescentTime](DescentTime.md) the width $1+p_{h-2}-q_{h-2}$ is at most $b^{-9/25+o(1)}=o(\varepsilon)$. The speed bounds (3) in PowerMargin therefore apply with these $h,\varepsilon$ by [LinearMargins](LinearMargins.md). They exceed $G_s$ in magnitude. The coefficient $c$ for [FourPeriods, (1)](FourPeriods.md) at the higher scales is still $b^{-o(1)}$ by [UnitDrop](UnitDrop.md).

Our error bounds per time period, valid on all its subintervals, are
$$
 \begin{array}{ll}
   E_2=b^{-\beta+o(1)}+b^{-(1-\beta)/2+o(1)}
                         =o(G_s),\\
   E_j=O(h/b+1/N)=o(G) & (3\le j\le h).
 \end{array}                                                       \tag{3}
$$
In fact $E_2=o(\tau/h)$ and $\max_{j\ge3} E_j=o(c\tau^2/h)$. For later use,
$$
     1/G=o(N),\qquad 1/G=o(b\varepsilon),\qquad bG\longrightarrow\infty .
                                                                    \tag{4}
$$

We prove for each $2\le j\le h$ the period inequalities (5) of PowerMargin with **every integer $1\le n\le N$** in the time endpoints and the main terms:
$$
 \begin{split}
       X(n)-X(0)&\ge n f_{j-1}(a+\eta_j)-2,\\
       X(n)-X(0)&\le n f_{j-1,-}(a-\eta_j)+2
 \end{split}                                                       \tag{5}
$$
for the lower and upper rules respectively, with $a=\delta/b$ and $X(t)=x_i/b^j$ interpolated in time $t=i/b^{j-1}$. Here the domain (4) of PowerMargin is required only through the specified endpoint. We first establish the local estimate needed for (5) at $j=2$.

## 2. Comparing directly with a reference at the first scale

In a period of $b$ clocks use local time $t\in[0,1]$. With $q$ the period index, $i=qb+u$, $t_i=u/b$, define $Z(t)=t+a-X(t)$ and $m_i=\lfloor x_i/b^2\rfloor$. The count formula in PowerMargin, Section 2, gives a lower count increment of at least
$$
       \epsilon_i-\lfloor Z(t_i)+\alpha_i+\theta_i\rfloor-m_i,
       \qquad |\theta_i|\le O(h(N+1)/b)=o(\tau),
                                                                    \tag{6}
$$
where $\alpha_i=d_i/(b-1)$ and $\epsilon_i=\lfloor2\alpha_i\rfloor$. It gives the corresponding upper inequality. Each increment on the right is $O(h)$, since $m_i$ cancels the integer part of the height. On a consecutive list of whole steps, conversion to displacement uses multiplier $(b-1)/b^2$ and endpoint error $O(1/b)$. Thus division of the right side by $b$ costs at most $O(h/b)$ in total. All estimates on subintervals allow two further partial steps at that cost.

Here is the precise rule used with [MovingArgument](MovingArgument.md). Take $\rho=\tau/4$. Suppose a reference $z$ satisfying its hypotheses obeys $Z(t_i)+\theta_i\le z(t_i)$ on the list. Then for the lower comparison its displacement is bounded below, up to error $E_2$, by the integral over the list of
$$
                        f_0(z(t)+2\rho)-m_i                         \tag{7}
$$
where $i$ is still the input index of the time step at $t$. Indeed first use (2) of MovingArgument at $z(t_i)$, and then monotonicity since the reference changes by $O(h/b)<\rho$ on a single step in all applications. For the upper comparison require $Z(t_i)+\theta_i\ge z(t_i)$ and use $f_{0,-}(z(t)-2\rho)-m_i$. The conversion of the count multiplier is made in (6) before using a different argument. Only bounded integrands of size $O(h)$ are used after comparison, so omitting the two partial steps is harmless. The error $O(h/b)$ is absorbed into (3).

Let $Y$ solve the rotation rule with input $f_0$ and parameter $A=a+\eta_2$ from $Y(0)=X(0)$ on the lower side. Within a period use its actual height, without changing the integer part. On any subinterval of $\tau\le Y-X\le2\tau$ take
$$
                           z(t)=A+t-Y(t)-2\tau .
$$
This is permitted by Section 5 of MovingArgument. The bound for the lower rule in (7) applies since $A-a=24\tau$. Also $m_i\le\lfloor Y(t)-\tau/2\rfloor$ throughout the step. By $f_0(s+k)=f_0(s)-k$ for integer $k$, (7) is at least the first term of $S_+$ in (2) of FourPeriods. For $A=a-\eta_2$ on the upper side and $\tau\le X-Y\le2\tau$ use $z(t)=A+t-Y(t)+2\tau$ and $m_i\ge\lfloor Y(t)+\tau/2\rfloor$. This gives the upper integrand in $S_-$ there. In either case the corresponding surplus inequality (4) of FourPeriods follows.

At this scale $f_0(s)-f_{0,-}(s+1+\tau/2)\ge1$. Thus (1) there holds with $c=2/\tau$ and the error required by (5) there is available by $E_2=o(\tau/h)$. The comparison stays within the one-sided allowance $2\tau$, proving (5) at $j=2$ by the finite displacement bounds for $Y$. The argument avoids paying a separate error at each crossing of a spatial integer by $X$.

## 3. Higher scales and cells of variable length

Take the translation and the local inequalities (6) of PowerMargin at $j\ge3$. In a given subinterval of the period, partition the **complete** blocks of $b^{j-2}$ clocks aligned at multiples of that length into groups of at most $N$ consecutive blocks. Use $N$ whenever possible. A group of $n$ such blocks now uses (5) at $j-1$ with that value of $n$. Each group has scaled duration at most $N/b$, and $hN/b=o(\tau)$ since $\gamma<1/3$. The same bound applies to the rounding of the new cost even at the largest time and position in (4) of PowerMargin. The induction still has slack $\eta_{j-1}+\tau<e_j$. Thus each group gives the asserted inequality with error $2/b$.

There are at most $b/N+1$ groups. Only two incomplete blocks, each of normalized duration at most $1/b$, are left over. Their cost including the displacement is $O(h/b)$. This proves the second part of (3). By FourPeriods at $c=b^{-o(1)}$ the estimate suffices for the strip comparison of PowerMargin, Section 3. It works through any of the indicated endpoints. This proves (5) at every remaining scale.

## 4. The initial climb

At levels $j\ge3$ use the single-strip comparison (10)–(12) of PowerMargin with a starting allowance $t_0\le b^{-1}$ in scaled time. Indeed the first clock is at most $\sqrt b$, so the allowance holds even at $j=3$. A restart from an aligned period begins at zero. We have $b^{-1}=o(G)$. Thus by time $\varepsilon/16$ the protection in (11) there applies, and a completed period gains at least $G/2$ unless a target or negative output intervenes.

At level two, $E_2$ need not be $o(G)$. Instead take $A_0=\lambda-\varepsilon/4$ and use the reference $Y_0$ in [LinearMargins, (10)](LinearMargins.md) for $f_0$. It has the stronger property
$$
                    Y_0(t)\ge \varepsilon t/16 .                   \tag{8}
$$
For the straight line this is immediate. Otherwise write $\phi(s)=1/(1-f_0(s))$ where $f_0<1$ and $B(A_0)=\int_{A_0}^{A_0+1}\phi$. On $[A_0,\lambda]$ the velocity is nonnegative, and
$$
                  \phi(s)-\phi(s+1)\ge1/2
$$
since $f_0(s+1)=f_0(s)-1$. As $B(\lambda-\eta)>1$ for every $\eta>0$, integration through $\lambda-\eta$ and passage to the limit give $B(A_0)\ge1+\varepsilon/8$. The inverse-time comparison gives (8) by $1-1/B(A_0)\ge\varepsilon/16$.

At $a\le\lambda-\varepsilon/2$ and on $0\le X(t_0)+Y_0-X\le\tau$ in the nonnegative strip, apply (7) with $z(t)=A_0+t-Y_0(t)-2\tau$. This is the other reference of MovingArgument, Section 5, and $m_i=0$ at the inputs. The integral dominates the reference gain by the strict separation in its argument. Use the last zero of the difference, or the initial difference at most $t_0\le b^{-1/2}$, as in (12) of PowerMargin. We get
$$
                  X(t)\ge X(t_0)+Y_0(t)-t_0-E_2 .
$$
The error and the initial omission are $o(\tau)$, so the gap cannot reach $\tau$. The digit count in [ShrinkingMargin, Section 2](ShrinkingMargin.md) protects the first quarter of the first period at this level. By (8) the rest is protected and a completed period gains at least $\varepsilon/32$ unless a target is reached. Every later period in this initial climb begins above that amount.

For the protective strip at the preceding scale of a higher climb use the proof of PowerMargin, Section 5. The smallest intermediate width is $\varepsilon/(32\cdot 2^h)$ and all errors in (3) are negligible compared with it. When this preceding scale is two and the input satisfies $X\ge1-\varepsilon/32$ and $a\le\lambda-\varepsilon+\varepsilon/16+1/b$, use the affine reference
$$
                        z(t)=\lambda-1+t-\varepsilon/2
$$
in (7). Its argument has the required upper slack in (6) and $m_i=0$. Throughout the period $f_0(z(t)+2\rho)\ge G_s$ by (3) of PowerMargin. Hence complete periods gain and the two incomplete ends cost at most $2E_2$. The same conclusion at higher preceding scales uses (10) of PowerMargin. This verifies the induction excluding earlier negative outputs.

Every full period before the target thus gains at least $G/2$ in the first $\lceil4/G\rceil$ periods. Their prefix cost is $o(b\varepsilon)$ by (4). For the deadline at $d b^{j-1}$ with $1\le d<\lceil4/G\rceil$, use **all $d$ periods**. Unless $b^j$ has already been reached, the gain $dG/2$ is greater than $d/b$ by (4). Larger $d$ use the full hit. This removes the earlier requirement $bG^2\gg1$.

## 5. Higher carries and upper floors

For the signed lower and upper end estimates at level $h$ in PowerMargin, Section 4, use velocity $G_s$ on the specified end of length $\varepsilon/8$. By (3), $E_h=o(G_s\varepsilon)$. An omitted start of length at most $b^{-1/3}$ still leaves all but $o(\varepsilon)$ of the initial segment. Thus each required full period of the signed ascent gives gain at least $G_s\varepsilon/16$, unless already at the target. The number of periods needed is $O(1/G)$ and the cost of their prefix fits (4). The large-carry recovery length $O(\varepsilon^{-1}b^3)$ is negligible against $b^{h-1-1/3}$. The elementary higher-floor inductions in [ShrinkingMargin, Sections 3–4](ShrinkingMargin.md) use $h\to\infty$, $h=O(\sqrt{\log b})$, and $(100h+5)b<\varepsilon b^h/128$, all satisfied here. The signed strip and floor assertions therefore continue through every order as in PowerMargin. This proves (1) and the same pivot proof gives (2). $\square$

For example $\varepsilon=b^{-3/10}$ can now be used in [SingleCost, Section 3](../rivers/SingleCost.md). The implication at a fixed base still requires the stated hypotheses there. The [checks](verify_third_margin.py) concern the scale counts and parameter inequalities. The estimates at growing $b$ are hand arguments.
