# An explicit number of rotation steps at unit speed

**Status.** Hand proof candidate. The result is for the real rotation operator. In particular, the step count below controls one ingredient of [AllLargeBases](../rivers/AllLargeBases.md).

Let $\mu$ be **any** doubling-invariant probability measure on the circle, including atomic measures. Use the right-continuous velocities of [RotationIteration](RotationIteration.md) and the left limits denoted by a subscript minus. Thus
$$
 f_0(a)=\int(\alpha-\lfloor a+\alpha\rfloor)\,d\mu(\alpha),
 \qquad f_{j+1}=R f_j,\qquad
 K_j=\sup_s (f_j(s))_+e^s,\qquad s_*=-\Xi(\mu).
$$
By [RotationStep](RotationStep.md), $-1/2\le s_*\le0$ and $K_j\downarrow e^{s_*}$. For $0<\delta\le10^{-3}$ put
$$
              N=\lceil 10^{62}\delta^{-3}\rceil,\qquad \gamma=e^{-N}.
$$

**Theorem.** We have
$$
                  K_N\le e^{s_*+5\delta}.                          \tag{1}
$$
For some $0\le j<N$ there is a Lipschitz path on $[0,1]$ with
$$
 \begin{gathered}
  y(0)=-w,\quad \gamma\le w\le1-\gamma,\quad
  -1+\gamma\le y(t)\le1-\gamma,\qquad y(1)\ge1-w+\gamma,\\
  \dot y\le f_{j,-}(s_*-5\delta+t-\{y\}-\mathbf1_{\mathbb Z}(y))
                    \quad\text{almost everywhere},\qquad |\dot y|\le 4 .
 \end{gathered}                                                     \tag{2}
$$
Thus the finite tests in [UnitFront](UnitFront.md) have an explicit uniform precision. In particular $s_*-5\delta\le h_N\le s_*$ for the unit level $h_N$ there. The same conclusion holds for the finite cycles of [RelativeSpeedB](RelativeSpeedB.md) without any hypothesis on their weak limits. [LagGain](LagGain.md) is more economical when the measure is close to the point mass at zero.

Here is the idea. Curvature in the logarithm of a velocity bound measures the loss in a whole period if the predicted velocity differs from one. The more delicate case is a small positive deficit from one. Its reciprocal counts how long the lag can stay between two integers. After a short initial interval of lags this count can be charged at a **larger** parameter. This makes the estimate propagate from the zero-velocity region a definite distance at a time.

## 1. A loss from a curved bound

For $R\ge10$, let $F>0$ on $[-R-1,3/2]$ have quadratic logarithm with second derivative $-2k$, $0<k\le1$. At $a\in[-R,1/2]$ write $\lambda=-(\log F)'(a)$ and assume $0\le\lambda\le4$. Suppose $(f_{j,-})_+\le M F$ on the enlarged interval. Write $V=M F(a)>0$. Then $f_{j+1,-}(a)\le V$, and for $0<\tau\le1$,
$$
 |V-1|\ge\tau\quad\Longrightarrow\quad
 f_{j+1,-}(a)\le V-\min\big(\tau/20,\ Vk\tau^2/10^5\big).          \tag{3}
$$

Use any solution defining $Rf_j$ at $a$ on one aligned period, with time translated to $[0,1]$. Put
$$
 W(x)=\frac{\int_0^x e^{-\lambda\{s\}}ds}{\int_0^1 e^{-\lambda s}ds},
 \qquad T=W(t),\qquad z=t-\{y(t)\}.
$$
The map $W$ commutes with translation by one and is $5$-Lipschitz. At noninteger heights apply the upper velocity inequality and the exact quadratic expansion at $a$. On integer level sets $\dot y=0$ almost everywhere. Consequently
$$
 \frac{dW(y)}{dT}\le V e^{-k z^2},\qquad
 E(T)=W(y(0))+VT-W(y(t))\ \text{is nondecreasing}.
$$
If $|V-1|\ge\tau$ and $E(1)<\tau/20$, on a set of $T$ of length at least $2/5$ we have
$$
       \operatorname{dist}(W(y(0))+(V-1)T,\mathbb Z)\ge\tau/10 .
$$
Indeed the line sweeps length $l=|V-1|$ and the removed intervals have total length at most $(l+2)\tau/5$ in that coordinate. On the retained set $\operatorname{dist}(W(y(t))-W(t),\mathbb Z)\ge\tau/20$, hence $|z|\ge\tau/100$. Integrate $E'\ge V(1-e^{-kz^2})\ge Vkz^2/2$ there. This proves the asserted loss on every period. Summing is valid since $W(x)-x$ is bounded, and the upper mean velocity bounds $f_{j+1,-}(a)$ by (4) of RotationStep.

We will use the elementary bounds
$$
 -s_+\le f_j(s)\le (1-s)_+,\qquad f_{j,-}(s)\le e^{-s},
 \qquad p_0\le1/2,\qquad p_j\le1/6\quad(j\ge1),                    \tag{4}
$$
where $p_j$ is the upper endpoint of the positive velocities. These follow from [GeometricThreshold](GeometricThreshold.md), $K_j\le K_0\le1$, and [BroadRows, Section 2](../rivers/BroadRows.md) with the monotonicity of $p_j$. The affine bounds apply to the left limits as well.

**A fixed preliminary estimate.** Put $J=10^{48}$. Then
$$
                f_{j,-}(s)\le1+10^{-8}\qquad(j\ge J,\ s\ge-2).     \tag{5}
$$
Use $R=10^{12}$ and $F(s)=\exp(-10^{-9}s-10^{-22}s^2)$. Let $M_j$ be the larger of one and the supremum of $(f_{j,-})_+/F$ over $[-R,1/2]$. The bound extends to $[-R-1,3/2]$ by (4), since on the extra left interval $\log F\ge899$. We have $M_0\le 2R$ and $M_{j+1}\le M_j$ by (3). For $s\ge0$ the ratio does not exceed one by (4). For $s<0$ in the tested interval $F(s)\ge1$. Thus if $M_j>1+10^{-9}$, (3) applies there with $\tau=10^{-9}$. For $V\le3R$ its relative loss is at least $10^{-45}$, and for $V>3R$ use $f_{j+1,-}(s)\le1+R$ directly. Hence
$$
          M_{j+1}\le\max(1,(1-10^{-45})M_j)
                   \qquad(M_j>1+10^{-9}).
$$
Since $10^{-45}J=1000$, this gives (5) by $(1+10^{-9})e^{2\cdot10^{-9}}<1+10^{-8}$.

## 2. The alternative and a one-period estimate

Fix $-0.51\le A\le0$. A passage at $A$ means (2) with the parameter $s_*-5\delta$ replaced by $A$. We will show
$$
   \text{no passage at } A\quad\Longrightarrow\quad K_N\le e^{A+4\delta}.   \tag{6}
$$
Assume there is no such passage. Write
$$
 D_j(a)=1-\max(0,f_{j,-}(a)),\qquad H_j(a)=1/D_j(a)
                      \quad\text{when }D_j(a)>0 .
$$
The deficit $D_j$ is nondecreasing in $a$. First $D_0(A+2\delta)\ge\delta/100$. Otherwise start at $-\delta/2$, use slope $3/2$ up to zero, then slope $1-\delta/100$ until time one. On the negative strip the argument is at most $A+\delta/2-1$ and $f_{0,-}(s-1)=1+f_{0,-}(s)$. On the positive strip the lag never exceeds $\delta/3+\delta/100$. This is a passage. By $f_{0,-}(-1/2)\ge1$, we get $A+2\delta>-1/2$.

Take a parameter $a\ge A+2\delta$ with $D_j(a)>0$. On one aligned period of a solution for $f_j$ at $a$ translate the starting height to $-w$, $0\le w<1$. Write $L(t)=t-y(t)$. If $y(1)\le0$, the lag has reached at least the next integer at the end. Otherwise let $c$ be the first time at zero. Then
$$
 \begin{gathered}
          0\le c\le p_j-a,\qquad w\le3c,\\
  y(t)\in[-w,0]\ (0\le t\le c),\qquad
  0\le y(t)\le (1-D_j(a+c))(t-c)\ (c\le t\le1),\\
              L(1)-L(0)\ge (1-c)D_j(a+c)-(w-c).                  \tag{7}
 \end{gathered}
$$
Indeed a descent inside $(-1,0)$ followed by a return through the same heights is impossible. At a differentiability point of strictly negative derivative the lower velocity is negative, so at all slightly lower heights in this strip and later times the upper velocity is strictly negative. This also excludes a descent through $-1$ and return. A positive excursion requires $a+c\le p_j$ by the upper bound just above zero. Before $c$ the speed is at most three by (4). After $c$ the lag cannot go below $c$ because of the strict upper bound by one on the velocity for arguments at or slightly to the left of $a$. While the lag is at least $c$, the velocity off zero is at most $1-D_j(a+c)$ and it vanishes almost everywhere on the zero set. This proves (7).

Here is the useful consequence of the insertion in [LagGain, (5)](LagGain.md). Suppose $w>c$ and
$$
       \gamma\le \sigma/4,\qquad
       0<\sigma\le\min(\delta,1-w-\gamma),\qquad c+\sigma<1 .
$$
Before $c$, $L(t)\ge c$. In fact on this strip the velocity of $L$ lies between the two one-sided limits of a nondecreasing function of $L$. A descent below $c$ followed by a return is impossible by the strict negative derivative argument at a level of descent. Thus $f_{j,-}(a-1+c)\ge w/c$ by averaging up to $c$. Put $\nu=\sigma c/w$. Lower the initial segment by $\sigma$, insert the line of slope $w/c$ from $-\sigma$ at $c$ to zero at $c+\nu$, and finish with $y(t-\nu)$. This is an upper comparison at $A$. The cost reduction $a-A$ covers both $\sigma$ and $\nu$, and the inserted argument is at most $A+c+\sigma-1$. The new path starts at $-w-\sigma$, stays above or at $-1+\gamma$ and ends at or below $1-\nu\le1-\gamma$ by (7) and $\nu\ge\sigma/3$. This upper height bound holds throughout the last piece. Its absolute speed is at most four by (4) and $-1/2<a\le p_j$. Its displacement exceeds or equals the old displacement plus
$$
        \sigma-(1-D_j(a+c))\nu\ \ge\ \sigma(w-c)/w.                 \tag{8}
$$
Since there is no passage, the old lag increase must exceed $\sigma(w-c)/w-\gamma$.

Whenever $1-c\ge u>0$ and this insertion is available if $w>c$, (7) and (8) give
$$
 L(1)-L(0)\ge \sigma u D_j(a+c)/4
 \quad\text{provided}\quad \gamma\le\sigma u D_j(a+c)/4.           \tag{9}
$$
Indeed use (7) if $w-c\le uD_j(a+c)/2$, and (8) otherwise.

In counting periods below, crossings of an integer of the lag always refer to its values at integer times. If from any starting fractional lag the next strictly larger integer is reached or exceeded within $B$ periods, while those sampled lags never decrease, then $H_{j+1}(a)\le B$. Iterate the bound and use the upper mean velocity in (4) of RotationStep. In particular a positive lower bound on the increase while short of that next integer suffices.

## 3. Controlling a small deficit at a larger parameter

First reach (5) without losing positivity of the deficit. Put
$$
        \Delta=\delta/J,\quad r=\Delta^2/100,\qquad
                 a_j=A+2\delta+j\Delta\quad(0\le j\le J).
$$
Then $D_j(a_j)\ge r^{j+1}$. The initial case is in Section 2. Use (7) at $a=a_{j+1}$ and level $j$ for the inductive step. When $y(1)>0$, $c<1-\Delta$ by (4). Also $w\le1-\Delta$. Otherwise the initial argument on the negative strip is $a-1+w>a_j$, so the lag cannot decrease there, giving $c\ge w$. Use (9) with $\sigma=\Delta/2$, $u=\Delta$ and $D_j(a+c)\ge r^{j+1}$. The lag increases by at least $10r^{j+2}$ unless it already reaches its next integer. The number of periods needed is at most $r^{-(j+2)}$, as claimed.

From now on set
$$
 a_*=A+3\delta,\quad w_0=10^{-5}\delta,\quad
 \theta=10^{-6}\delta,\quad B_0=r^{-(J+1)},\quad C=10^4/\delta .
$$
For $J\le j<N$ and $a\ge a_*$ we have
$$
 \begin{split}
 H_j(a)&\le B_0 C^{l(a)},\qquad l(a)=\max(0,\lceil(1-a)/\theta\rceil),\\
 H_{j+1}(a)&\le0.001 H_j(a)+(200/\delta) H_j(a+\theta) .            \tag{10}
 \end{split}
$$
Here and below $H_j$ is asserted to exist, so $1\le H_j$. The bound in the first line also holds for $j=N$.

Indeed the first line holds at $J$ by the preceding induction. Given this line, use (5) and $p_j\le1/6$ in (7). When $y(1)>0$,
$$
          c\le2/3,\qquad w\le(1+10^{-8})c<0.68 .
$$
Thus (9) with $\sigma=\delta/2$ and $u=1/3$ gives a lag increase of at least $(\delta/100)D_j(a+c)$. For $w<w_0$ use $D_j(a+c)\ge D_j(a)$, and for $w\ge w_0$ use $c\ge\theta$ and $D_j(a+c)\ge D_j(a+\theta)$. Counting the periods before the next integer of the lag gives the second line of (10). The coefficient $200$ covers rounding in both ranges and the last period. This proves the next first-line bound, since $l(a+\theta)=l(a)-1$ for $l(a)>0$ and $0.001+200/(\delta C)<1$. For $a\ge1$ use $H_j(a)=1$.

For clarity, all uses of (9) in these two inductions satisfy its surplus condition. We have
$$
 \begin{gathered}
 l(a)\le 2\cdot10^6/\delta,\qquad
 \log(1/r)\le 10^3/\delta,\qquad
 \log(B_0 C^{\lceil2\cdot10^6/\delta\rceil})\le10^{52}\delta^{-2},\\
 \gamma<\min\left(r^{J+3},\
                   (\delta/100)\exp(-10^{52}\delta^{-2})\right).
 \end{gathered}
$$
These follow directly from the definitions, using $\log(1/\delta)\le1/\delta$. No regularity in the measure enters the count.

## 4. Propagating a fixed deficit

The following improvement of (10) is the reason a small deficit cannot persist:
$$
 H_j(a+\theta)\le10^5\quad\Longrightarrow\quad
                 H_{j+1}(a)\le0.001H_j(a)+81000 .                 \tag{11}
$$
Keep the first part of the count in (10) for $w<w_0$. For $w_0\le w<0.54$, as long as the next integer is not reached, $D_j(a+c)\ge10^{-5}$, $w-c\le10^{-8}$ and (7) gives
$$
 L(1)-L(0)\ \ge\ (1-w)10^{-5}-10^{-8}
                          \ \ge\ 0.997(1-w)10^{-5}.
$$
For the first inequality expand $(1-c)10^{-5}-(w-c)$ about $w$. Thus the remaining fractional distance to the next integer decreases geometrically. After at most $79000$ periods in this range we must have left it, since $\exp(-0.997\cdot0.79)<0.46$. When $w\ge0.54$ and the next integer is not reached, $a+c>0.039$ by (5), hence $D_j(a+c)\ge1-e^{-0.039}>0.03$ by (4). By (7) the increase then exceeds $0.009$. This takes at most $200$ further periods including the last, proving (11).

Put $B=\lceil10^{53}\delta^{-2}\rceil$. Induct downwards over the parameter, starting with $a\ge1$. For all $a\ge a_*$,
$$
               H_j(a)\le10^5
                  \qquad(J+l(a)B\le j\le N).                      \tag{12}
$$
In fact from the time when the preceding range at $a+\theta$ has this bound permanently up to $N$, apply (11) for $B$ steps. The initial term after iteration is at most $0.001^B\exp(10^{52}\delta^{-2})<1$, and $81000/(1-0.001)<82000$. The estimate persists. The largest starting time in (12) is below $N/2$. In particular all the velocities at parameters at least $a_*$ are at most $1-10^{-5}$ at every remaining step.

## 5. From a deficit to the exponential weight

Apply (3) once more, now with $R=10$ and
$$
            F(s)=\exp(-(s-a_*)-0.01(s-a_*)^2).
$$
Use $M_j$ as in Section 1, with this new $F,R$. Again the bound holds on the enlarged interval, by (4) and $F(s)>12$ on $[-11,-10]$. We have $M_j\le 40$ by (4). Suppose $j\ge\lceil N/2\rceil$, $j<N$ and $M_j>1+\delta$. At $s\le a_*$ in the tested interval, $V=M_jF(s)>1+\delta$. At $s>a_*$ we can use (12) on $f_{j+1,-}(s)$ itself. If $V>1-5\cdot10^{-6}$ there is already a relative loss of at least $5\cdot10^{-6}$. Otherwise $|V-1|\ge5\cdot10^{-6}$.

In all cases requiring (3) take $\tau=10^{-3}\delta$. For $V>30$ use $f_{j+1,-}(s)\le11$ instead. We obtain
$$
                 M_{j+1}\le\max(1,(1-10^{-13}\delta^2)M_j).
$$
At all steps $M_{j+1}\le M_j$, so $M_N\le1+\delta$ by the definition of $N$. In the tested interval $F(s)e^s\le e^{a_*}$. For $s<-10$ use $(1-s)e^s<e^{-1}$, and above $1/2$ use (4). Thus $K_N\le (1+\delta)e^{a_*}\le e^{A+4\delta}$, proving (6).

For (1) take $A=s_*+\delta$ if this is nonpositive. A passage there would give $h_{j+1}\ge A>s_*$ by repetition and order at separated parameters, impossible by UnitFront. When $s_*+\delta>0$, $K_N\le1$ suffices. For (2) take $A=s_*-5\delta$. If the passage does not exist then (6) gives $K_N\le e^{s_*-\delta}$, contradicting $K_N\ge e^{s_*}$. This proves both conclusions. $\square$

The [checks](verify_rotation_rate.py) cover the constants in (3), the insertion and the period counts, including rounding and the sizes of the two inductions. They do not compute the rotation operator. The next issue for an explicit base bound is the translation to integer digits and the other inequalities in the physical argument.
