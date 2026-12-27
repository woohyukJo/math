# Quantitative detection of unit velocity when the cycle concentrates at zero

Let $b\to\infty$, $D=b-1$, and let $\mu_b$ be the normalized uniform measure on a nonzero doubling cycle modulo $D$. Put $L=\log b$, and use the functions $f_j$, sign endpoints $p_j,q_j$, $\Lambda$ and $\Xi$ of [RotationIteration](RotationIteration.md), [RotationStep](RotationStep.md) and [UnitFront](UnitFront.md). Thus $f_{j+1}=Rf_j$, and
$$
   f_0(a)=\int(\alpha-\lfloor a+\alpha\rfloor)\,d\mu_b(\alpha),
   \qquad s_*=-\Xi,\qquad \beta=\Xi+\Lambda .
$$
Assume in this note that $\mu_b\to\delta_0$ on the circle. Then $\Xi,\Lambda,\beta\to0$. Indeed the point mass has $\Lambda=0$ and $f_0(a)=1$ for $-1<a<0$, so $\Xi=0$ there, and both thresholds are continuous. At the same time $\beta\gg L^{-2}$ by [SpeedEnvelope, Section 2](SpeedEnvelope.md), [FasterMargin](FasterMargin.md) and $\Xi\ge1-U$ with $U$ as in RotationStep. In particular $\beta>0$.

**Theorem.** Fix $0<\eta<1/100$. Put $n=\lceil(\log L)^3\rceil$ and $\gamma=e^{-(\log L)^3}$. For all sufficiently large bases along the given sequence,
$$
             K_n^+(1)=\sup_s(f_n(s))_+e^s\le e^{s_*+\eta\beta}.      \tag{1}
$$
At some $0\le j<n$ there is a Lipschitz function $y$ on $[0,1]$ with
$$
 \begin{gathered}
  y(0)=-w,\qquad \eta\beta/4\le w\le0.9,\qquad
        -0.9\le y(t)<1,\qquad y(1)\ge1-w+\gamma ,\\
  \dot y\le f_{j,-}(s_*-3\eta\beta/2+t-\{y\}-\mathbf1_{\mathbb Z}(y))
                 \quad\text{almost everywhere}.                    \tag{2}
 \end{gathered}
$$
Here $f_{j,-}$ is the left limit. In particular the index $h_n=\sup\{s:f_{n,-}(s)\ge1\}$ of UnitFront is within $3\eta\beta/2$ of $s_*$. The scale $\beta$ itself may vanish. The estimates give room for errors much smaller than any inverse power of $L$ in passing to finite integer comparisons.

## 1. A quantitative alternative on one period

Take $a=s_*\pm\eta\beta$, so $|a|<1/20$ eventually, and put $\delta=\eta\beta/2$. For a given $j$ let
$$
        d_j=\min(1,1-f_{j,-}(a)),\qquad
        W_j=\max(\delta,p_j-a),\qquad \kappa_j=\delta/(200W_j).
$$
We use the following assertion when $d_j>0$. Either a path as in (2) exists at parameter $a-\delta$ with surplus $\kappa_j d_j$ in place of $\gamma$, or
$$
                d_{j+1}\ \ge\
             \frac1{\lfloor3W_j/(\kappa_j d_j)\rfloor+2}.            \tag{3}
$$
In the first alternative the initial $w$ lies in $[\delta/2,0.9]$.

Use a solution at $a$ in the definition of $R$, on one whole period. Translate by integers to start at $y(0)=-w$, $0\le w<1$. If $y(1)\le0$, its lag $t-y(t)$ has reached the next integer by the end. Otherwise put $c$ equal to the first time at zero. We record the following bounds:
$$
      0\le c\le p_j-a\le0.55,\qquad
                w\le3c,\quad w<0.85,\quad y(1)\le(1-c)(1-d_j).      \tag{4}
$$

Here are the details. There can be no downward excursion into $(-1,0)$ and subsequent ascent back through the same interval. At an interior differentiability point of a strict descent with negative derivative, the lower velocity is negative. At any slightly lower height in the same strip and at later times, the upper velocity is bounded above by that negative number by monotonicity. Crossing back is impossible. This also rules out a fall through $-1$ and return by taking an intermediate height. Hence the solution stays in $[-w,0]$ before $c$ and is nonnegative afterwards. A positive excursion requires $a+c\le p_j$, since just above zero the upper velocity would otherwise be nonpositive. We used $p_j\le p_0\le1/2$. On the negative strip the bound $f_{j,-}(s)\le(1-s)_+$ from [GeometricThreshold](GeometricThreshold.md) gives
$$
              \dot y\le 2-a-t+y
$$
up to the first zero. The right side is positive on this portion, since $t\le0.55$ and $y\ge-1$. Thus $w\le3c$. Integration gives $0=y(c)\le (1-a-w)e^c+c+a-1$. For $w\ge0.85$ this last upper bound is at most $0.2e^{0.55}+0.55-1.05<0$ by maximizing first in $a$, then $w$, then $c$. Finally on the positive strip $y$ cannot overtake $t$, because $f_{j,-}(a)<1$ and this strict upper bound by one persists in a left neighborhood of $a$. Hence its derivative is at most $1-d_j$ there, and the derivative vanishes almost everywhere on $y=0$. This proves (4).

Suppose now $y(1)+w>1-\kappa_j d_j$. By (4),
$$
                         w-c>(1-c-\kappa_j)d_j>d_j/3 .
$$
In particular $c>0$. On the negative strip the lag $t-y(t)$ stays at least $c$, as in [UnitFront, Section 3](UnitFront.md). Indeed its velocity takes values between the two limits of a nondecreasing function of the lag. A descent below $c$ followed by a return would traverse a nonempty open interval in both directions, which monotonicity excludes. In detail a strictly negative derivative during the descent makes the upper velocity at all slightly lower lag values strictly negative. The mean velocity of $y$ up to $c$ therefore gives
$$
                       f_{j,-}(a-1+c)\ge w/c .
$$
Set $\sigma=\delta/2$, $\nu=\sigma c/w$. Form a new comparison at $a-\delta$ by the following three pieces.
$$
 \widetilde y(t)=
 \begin{cases}
  y(t)-\sigma,&0\le t\le c,\\
  -\sigma+(t-c)w/c,&c\le t\le c+\nu,\\
  y(t-\nu),&c+\nu\le t\le1 .
 \end{cases}                                                       \tag{5}
$$
The first and last arguments for the upper velocity have decreased by $\delta-\sigma$ and $\delta-\nu$. On the middle piece the largest argument is at its start and is below $a-1+c$. Thus (5) satisfies the required upper differential inequality. It stays in the stated strips, and its displacement exceeds that of $y$ by at least
$$
    \sigma-(1-d_j)\nu\ge\sigma(w-c)/w
                    \ge\delta d_j/(18 W_j)>2\kappa_j d_j .
$$
This proves the first alternative. The extra factor $1/W_j$ in this gain is useful when $\beta$ is small.

In its absence, in each period either the lag passes its next integer or the starting fractional lag is at most $3W_j$ and the lag increases by at least $\kappa_j d_j$. In both cases the lag is nondecreasing at integer times. Hence every $\lfloor3W_j/(\kappa_jd_j)\rfloor+2$ periods suffice to pass the next integer, including from an integer lag. Iterating this bound and taking mean velocities gives (3) by (4) of RotationStep.

## 2. Iteration

The initial deficit $d_0$ is at least $c_0/L$ with $c_0>0$ absolute. Indeed each string of $2\lceil\log_2 b\rceil+2$ phases includes a fraction in $[1/4,1/2)$, by the bound on constant binary runs on the nonzero cycle. The formula for $f_{0,-}(-1/20)$ is one minus the mass in $(1/20,1/2)$, since the mean of the phase equals the mass in the upper half by doubling invariance. This proves the bound at $a$ by monotonicity.

Suppose no first alternative with surplus at least $\gamma$ occurs. For the first $j_0=\lceil\log_2(4/\beta)\rceil$ iterations we have $W_j\le0.55$ and (3) gives $d_{j+1}\ge c_1\delta d_j$ with $c_1>0$ absolute. Here and below this is inductive. The lower bounds through these $O(\log L)$ steps are $\exp(-O_\eta((\log L)^2))$, so $\kappa_jd_j>\gamma$ and the second alternative is indeed compulsory. By (1) of GeometricThreshold, for every $j\ge j_0$,
$$
                  W_j\le 2\beta,\qquad
       d_{j+1}\ge \frac1{4800\beta/(\eta d_j)+2}.
$$
For sufficiently small $\beta$ this at least doubles $d_j$ while $d_j\le1/8$, then keeps it at least $1/8$. The surplus bound remains available throughout. Consequently $d_n\ge1/8$.

It follows that $K_n^+(1)\le e^a$ in the absence of that alternative. For $s\le-1/4$ the bound $(1-s)e^s\le(5/4)e^{-1/4}<1$ suffices since $a\to0$. For $-1/4<s<a$ use $f_n(s)\le1$, by the unit line at the largest low phase fraction with negative sign in RotationStep, Section 1. For $a\le s\le p_n$ use $(7/8)e^{p_n}$ with $p_n\to0$, and for $s>p_n$ use the sign bound.

At $a=s_*+\eta\beta$ the first alternative is impossible even with arbitrarily small positive surplus. A unit displacement of the comparison at $a-\delta>s_*$ implies $h_{j+1}\ge a-\delta$ by comparison and repetition at separated parameters, contrary to UnitFront. This proves (1). At $a=s_*-\eta\beta$, the inequality $K_n^+(1)\le e^a$ contradicts $K_n^+(1)\ge e^{s_*}$. We obtain (2). $\square$

The [arithmetic checks](verify_lag_gain.py) test the time insertion, lag increment, and iteration constants. See [RelativeSpeedB](RelativeSpeedB.md) for the transfer to digit sums.
