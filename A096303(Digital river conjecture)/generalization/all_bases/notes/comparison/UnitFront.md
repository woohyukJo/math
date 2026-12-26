# Detecting the limiting step by finite periods at speed one

Keep $f_j,R,\mu$ of [RotationStep](RotationStep.md) and write $s_*=-\Xi(\mu)$. We have $-1/2\le s_*\le0$. Define
$$
                      h_j=\sup\{s:f_{j,-}(s)\ge1\}.
$$
This is a level of the velocity function, distinct from the sign endpoints in [RotationIteration](RotationIteration.md). A solution on one period means a solution of (1) of RotationStep on $[0,1]$.

**Theorem.** We have
$$
                  \boxed{\quad h_j\uparrow s_*=
                           \inf_j\log K_j^+(1).\quad}              \tag{1}
$$
Moreover, for every $a<s_*$ there are a finite $j$, $a'>a$, and $0<w<1$ with a strict one-period passage. In detail there is a Lipschitz function $\phi$ in $(-1,1)$ with
$$
    \phi(0)=-w,\qquad \phi(1)>1-w,\qquad
     \dot\phi\le f_{j,-}(a'+t-\{\phi\}-\mathbf1_{\mathbb Z}(\phi))
                         \quad\text{almost everywhere}.             \tag{2}
$$
Thus every lower trajectory at parameter $a$ starting at height at least $-w$ also ends strictly above $1-w$ if continued. The number $\Xi$ is continuous in the weak topology on the doubling-invariant measures.

The distinction between (1) and pointwise convergence is significant. Values strictly less than one at every finite stage could otherwise approach one from below. The crossing in (2) is used to start the next period even with a small error in the finite digit comparison.

## 1. Ordering and the displacement in one period

All applications of order use separated parameters as in RotationIteration, Section 1. A path satisfying the lower inequality at the smaller parameter dominates a path satisfying just the upper inequality at the larger parameter if the initial heights are ordered. Integer translations of either coordinate preserve the rule. In particular a single solution at $a$ with $y(1)\ge y(0)+1$ implies $h_{j+1}\ge a$ for the rule of $f_j$. Compare at every smaller parameter with repeated copies of this one-period path, translated by one in height each time. For arbitrary actual starting values one first translates the comparison by an integer. This gives lower mean speed at least one.

The same argument with the line $y=t$ in the upper inequality gives $h_{j+1}\ge h_j$. Also $h_j\le s_*$, since persistence at any parameter greater than $s_*$ would contradict RotationStep. Write $h_\infty=\lim h_j$.

## 2. A uniform cost for remaining just below one

Suppose $h_\infty<s_*$. Choose $0<\delta<1/1000$ so small that
$$
         a=s_*-\delta,\qquad a'=a-8\delta>h_\infty,\qquad
                   1+s_*-3\delta>\Lambda(\mu).
$$
The last choice is possible by $s_*\ge-1/2$ and $\Lambda\le1/6$ from [BroadRows, Section 2](../rivers/BroadRows.md). At either parameter **every** solution for $f_j$ has displacement strictly less than one on every aligned unit period.

Write $\eta=\delta/100$, $d=1-f_{j,-}(a)>0$. At all sufficiently large $j$ we have $d<\eta$. By RotationStep on the compact range of arguments needed here, including the integer conventions,
$$
  -\eta\le f_j,\ f_{j,-}\le1+\eta,\qquad
  f_j\ge1-\eta\ \text{below }s_*-\delta/2,\qquad
  f_{j,-}\le\eta\ \text{above }s_*+\delta .
$$
For the first pair of bounds we can use monotonicity and evaluate at the two ends of a larger compact interval. In addition $f_{j,-}(z)\le0$ for $z\ge 1+s_*-3\delta$ by convergence of the upper end of the positive interval to $\Lambda$.

Use parameter $a$ and write the lag as $t-y(t)$. Its values at integer times strictly increase. In a single period translate the coordinates so that $y(0)=-w$, $0\le w<1$. The fractional part of the starting lag is $w$. We prove two assertions.

**Large fractional part.** If $w\ge3\delta$, the lag passes or reaches the next integer by the end of at most two periods. Indeed it suffices to consider $y(1)>0$. As long as $y>0$ one has $y\le t-w+\eta$, so $0<y<1$ and $a+t-y\ge s_*+\delta$. Its derivative there is at most $\eta$, giving $y(1)\le\eta$. Thus the next period starts with $w\ge1-\eta$ after translation. A positive height there would have argument at least $a+1-2\eta>1+s_*-3\delta$, where the upper velocity is nonpositive. It cannot rise from zero. This proves the assertion, including the case where $y$ never reaches zero.

**Small fractional part.** If $w<3\delta$, either the lag reaches its next integer by the end of this period or its increase is at least $d/4$. Suppose $y(1)>0$. Let $c$ be the first time at zero, taking $c=0$ for $w=0$. We have $c\le4\delta$: on the negative side before this time the argument is $a+t-1-y<s_*-\delta/2$ and the velocity is at least $1-\eta$. This estimate justifies the range up to the crossing. There is no subsequent negative excursion. In fact any such excursion would have $y\ge-\eta$ and argument at most $a+\eta<s_*-\delta/2$. On the nonnegative part $y\le t$ and $\dot y\le1-d$ almost everywhere. For this use the upper bound at $a$ while $0<y\le t$ and the derivative zero on the level set $y=0$. The strict upper bound persists for $y-t$ in a small right neighborhood of zero by the left limit at $a$, so $y$ cannot pass $t$.

Consequently the increase in lag on this period is at least
$$
                                (1-c)d-(w-c).                    \tag{3}
$$
This suffices if $w-c\le d/2$. Otherwise $c>0$ and the mean velocity before reaching zero is $w/c>1+d/(8\delta)$.

At the smaller parameter $a'$ take a solution $v$ starting at $-w-4\delta$ and let $c'$ be its first time at zero. The same bounds give $c'\le8\delta$ and $c'-c\ge3\delta$, using
$$
                   c'\ge(w+4\delta)/(1+\eta),\qquad
                   c\le w/(1-\eta).
$$
Throughout its initial negative portion $v$ has argument
$$
           a'+t-1-v(t)\le a-1-8\delta+w+4\delta+\eta t<a-1 .
$$
The first path before $c$ has argument at least $a-1$. Thus the second velocity before $c'$ is at least $w/c$ by monotonicity, even at jumps of the rule. On $[c,c']$ the first path has velocity at most one. At $c'$ we therefore have
$$
                  v(c')-y(c')+4\delta
                       \ge(c'-c)(w/c-1)>d/4 .
$$
This gain cannot be lost through the end of the period. Both heights are nonnegative after $c'$ by the same argument preventing a negative excursion, and $v(t)<1$ by $v(0)\le-4\delta$ and the global velocity bound. If $v-y$ is near $-4\delta+d/4$, the first height is positive and its argument exceeds the second by at least $3\delta$. Thus $\dot v\ge\dot y$ almost everywhere there by monotonicity. Integrate on this strip to prevent a crossing downward. The displacement of $v$ is strictly below one by Section 1, proving the claimed increase in the lag of $y$.

Together the two assertions show that, from any starting fractional part, the next integer of the lag is attained or exceeded at an integer time in at most
$$
                          \lceil12\delta/d\rceil+3
$$
periods. When the starting fractional part is zero we mean the next strictly larger integer. Iterating gives
$$
  1-f_{j+1,-}(a)\ge1-v^+(a)
       \ge\frac1{\lceil12\delta/d\rceil+3}>2d
$$
by (4) of RotationStep and $d<\delta/100$. This is impossible for all large $j$ since these positive deficits tend to zero. We have proved (1).

## 3. Strict passage with a margin

Fix $a<s_*$. First, if $a<h_0$, choose $a<a'<s<h_0$ with $f_0(s)\ge1$. For a small $w>0$ with $w<s-a'$, begin at $-w$ with slope two until reaching zero, and use slope one thereafter. The negative portion has argument at most $a'+w-1<s-1$, where $f_0$ is at least two by its integer translation rule. On the positive portion the argument is $a'+w/2<s$. This gives (2).

Otherwise choose the first $j+1$ with $h_{j+1}>a$, so $h_j\le a$. Take $a<a'<a''<h_{j+1}$, with $f_{j,-}(a'')=1-d<1$. At $a''$ a one-period solution $y$ of (1) of RotationStep exists with displacement at least one. Indeed $v^+(a'')\ge1$ by (4) there and the definition of $h_{j+1}$, so the maximum displacement on one period is at least one.

Translate to $y(0)=-w$, $0\le w<1$. We give the details of the strict gain. Necessarily $y(1)\ge1-w>0$. After any visit to zero, a rise on the open strip $(0,1)$ has velocity at most $1-d$ while $y\le t$, and cannot cross $t$ by the same left-limit argument as in Section 2. Thus $y<1$, $w>0$ and $d<1$. For the first time $c$ at zero we have
$$
          1-w\le y(1)\le(1-c)(1-d),\qquad
                                  0<c<w<1 .                      \tag{4}
$$
This bound on the endpoint uses the final positive portion and does not require positivity on the entire interval after $c$.

In fact $-1<y(t)<0$ for $0\le t<c$ and $y(t)\ge t-w$ there. To see this put $L(t)=t-y(t)$. In $-1<y<0$ its velocity lies between $1-f_{j,-}(a''-1+L)$ and $1-f_j(a''-1+L)$, two one-sided values of an increasing function. It cannot traverse an open interval of $L$-values in both directions in this strip. Indeed at a continuity point in such an interval a strictly positive or strictly negative value excludes one direction in a neighborhood. If the velocity is zero at every continuity point there it vanishes throughout the interior. For a downward excursion of $y$ to $-1$, take an interval of $L$-values strictly between $w$ and one. It would have to be traversed upwards before the first visit and downwards after the last visit to $-1$, by $L(c)=c<w$. This is impossible. The same reasoning excludes $L>w$ in the strip before $c$. Also $f_{j,-}(a''-1+c)\ge1$, since $L$ must traverse values just above $c$ downwards. After reaching zero the path cannot fall to $-1$ and return to zero: any descent into the negative strip must traverse some interior height with strictly negative velocity, and return across it at a later time is excluded by monotonicity of the argument in time at the same height. More explicitly take a differentiability point of strict decrease there and a slightly lower height. At that lower height and at all later times the upper velocity is strictly negative in a neighborhood. Thus $y(t)>-1$ throughout.

Choose $0<\rho<\min(1-w,a''-a',1-c)$ sufficiently small that $y$ stays in $(0,1)$ on $[1-\rho,1]$. Define
$$
 \phi(t)=
 \begin{cases}
       y(t)-\rho,&0\le t\le c,\\
       t-c-\rho,&c\le t\le c+\rho,\\
       y(t-\rho),&c+\rho\le t\le1 .
 \end{cases}                                                     \tag{5}
$$
In the first and last parts the argument in the upper inequality at $a'$ is smaller than its old value since $a'+\rho<a''$. The middle part has constant argument $a'+c+\rho-1<a''+c-1$ and slope one. Thus $\phi$ satisfies the upper inequality. Its starting value is $-w-\rho$, and
$$
       \phi(1)=y(1-\rho)\ge1-w-(1-d)\rho>1-w-\rho .
$$
This proves (2) with $w+\rho$ in place of $w$. The path stays strictly inside the two strips including their common boundary. The order assertion follows from the separated-parameter argument stated in Section 1.

## 4. Dependence on the measure

For fixed $j$, $K_j^+(1)$ is continuous under weak convergence of the measures. Indeed [RotationIteration, Section 1](RotationIteration.md) gives convergence of $f_j$ at continuity points of the limiting function. The maxima lie in a common compact interval by (5) of RotationStep and the common lower bound $e^{-1/2}$. The supremum converges by testing continuity points for the lower bound and using monotonicity at a point just to the left of any limiting maximizer for the upper bound. Thus (1) gives upper semicontinuity of $s_*$.

For the lower bound take $a<s_*$ and (2). At parameter $a$ every solution from $-w$ has displacement strictly greater than one by a fixed margin. By compactness this persists for all sufficiently close measures, since any limit along a contrary sequence is a solution for the limiting measure. The passage of Section 1 gives $h_{j+1}\ge a$ for those measures. Hence $s_*$ is also lower semicontinuous. This proves continuity of $\Xi$. $\square$

The [integer comparison](SpeedFront.md) uses (2) within an aligned block and the upper weights in (1) on groups of such blocks. The [checks](verify_rotation_step.py) cover the strict inequalities between the constants in the period comparison.
