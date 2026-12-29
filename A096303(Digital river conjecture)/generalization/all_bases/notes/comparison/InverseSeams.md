# Bounding a first descent by inverse time

**Status.** Hand estimate with [rational and integer checks](verify_inverse_seams.py). No discrepancy bound on the phases is needed. We also retain the dependence between the final height and the increase in the lower endpoint of the cost interval.

On a nonzero finite doubling cycle take
$$
 f(z)=\operatorname{avg}_i(\alpha_i-\lfloor z+\alpha_i\rfloor),
 \qquad F=Rf,\qquad p=p_1,\quad q=q_1,\quad d=1+p-q
$$
as in [RotationIteration](RotationIteration.md). Write $q_0$ for the right end of the zero interval of $f$, $r=f(p)$, and $\phi=1/(1-f)$ at arguments at least $p$. The inverse-time identities there and in [UnitRotation](UnitRotation.md) are
$$
  \int_p^{1+p}\phi=1,\qquad \int_{q_0}^{1+p}\phi=q-q_0,
        \qquad \int_p^\infty(\phi-1)_+=d .
$$
In particular $0\le r<1$, $q\ge q_0\ge1/2$ and $0<p\le1/6$. Let
$$
         \Psi(v)=\int_{1+p}^{1+p+v}\phi,\quad v\ge0,
            \qquad K=\frac d{2-r}.
$$

**First descent.** For $s>0$ and a positive integer $n$,
$$
     2^{n-1}(s+K)-K<\Psi(1+s-d)
                  \quad\Longrightarrow\quad -F(q+s)\le1/n .         \tag{1}
$$
In particular
$$
  -F(q+s)\le
   \begin{cases}
      1/2&0<s\le\max(d,1/8),\\
      1&0<s\le11/20 .
   \end{cases}                                                      \tag{2}
$$

## 1. Moving between seams

On a completed descent through a spatial unit take the open interval after the last departure from the upper integer until the lower one is first reached. Translate the endpoints in space to one and zero. In each time period the argument is $\xi=q+s+t-y$ in local time and $\xi'=1-f(\xi)$ almost everywhere at $\xi\ge p$. In fact there the derivative is bounded away from zero since $f_-(p)<1$, so discontinuity levels in the open strip have measure zero. Use the free equation until the time seam, even if zero has already been hit. After such a hit the free height keeps decreasing because the argument is above $q_0$.

At departure the time fraction $t_0$ may be zero. We have $\xi_0=q+s+t_0-1\ge q_0$, since the open strip permits no descent below that argument. If the free final argument is $1+p+v$, with $v\ge0$, then
$$
    \Psi(v)=1-t_0+\int_{q_0}^{\xi_0}\phi-(q-q_0)
                      \le1-t_0+\xi_0-q=s .
$$
For a smaller final argument use the upper bound $1+p$ and set $v=0$.

The next period begins at an argument at most $p+v$. Its final argument is bounded by $1+p+v'$ where
$$
 \Psi(v')\le\int_p^{p+v}\phi\le2\Psi(v)+K .                         \tag{3}
$$
For the first inequality integrate the free equation, again using zero excess if necessary. If the initial argument is below $p$, begin counting at its first passage of $p$. The second inequality uses the exact identity
$$
 \phi(z)-2\phi(z+1)=\frac{\phi(z)-1}{2-f(z)}
                        \le\frac{(\phi(z)-1)_+}{2-r}
                     \qquad(z\ge p).
$$
A hit of zero would force a free final argument at least $1+q+s=1+p+(1+s-d)$. Thus (1) excludes a hit in the first part and the next $n-1$ periods, including their right ends. Each net descent through one unit needs at least $n$ interior time seams, distinct for disjoint units. Divide by the whole duration and take limits. The strict test holds also at slightly larger $s$, so it applies to the right-continuous velocity.

## 2. Two lower bounds on the time needed

For $0<s\le 8/13$ we have
$$
    \Psi(1+s-d)\ge \frac6{13}+\min\{(s-d)/2,(s-d)/4\}.             \tag{4}
$$
Indeed $\int_{1+p}^{2+p} f=-1-p$ by integration over a period of $f(z)+z$. Thus $\Psi(1)\ge1/(2+p)$ by Jensen. If $s<d$ the removed interval starts at $1+q+s$ with $\phi\le1/2$ there and afterwards. If $s>d$, the added interval ends below three, where $f(z)\ge-z$ gives $\phi\ge1/4$. Also $d\le13/72$ by [EightRotations, Section 1](EightRotations.md). Substituting $K\le d$ proves (2) through $1/8$ for the first line and over its entire range for the second. For a general use of (1), the bound $K\le d/(1+d)$ follows from $r\le1-\lambda-p$, where $\lambda=\min_z\operatorname{avg}\{z-\alpha_i\}$ and $\lambda+q-1>0$ by [BinaryWidth, (1)](BinaryWidth.md) and $1-q\le H/(1+2H)$ below.

We prove the stronger inequality
$$
                       \Psi(1)>2d+\frac d{2-r}.                     \tag{5}
$$
By (1) with $n=2$ this gives the first line of (2) through the actual width $d$. Put
$$
 H=\int_0^{1/2} f,\quad A=\int_p^{1/2} f,\qquad
                  d_*(r)=\frac{4+2r-3r^2}{24}.
$$
EightRotations gives $H,p\le1/6$, $d\le d_*(r)$ and $A\ge(1-r)d$ by the positive area formula. Apply the tangent inequality
$$
           \phi(z+1)=\frac1{2-f(z)}\ge 2a-2a^2+a^2 f(z)
$$
on the three intervals $[p,1/2],[1/2,1],[1,1+p]$ with $a=4/7,3/7,2/5$ respectively. The integrals of $f$ there are $A,-H,H-A-p$. Denote the sum of the integrated tangents by $T$. In $T$ the coefficients of $p,H$ are negative and that of $A$ is positive. In $(2-r)(T-2d)-d$, first replace $p,H$ by $1/6$ and $A$ by $(1-r)d$, then increase $d$ to $d_*(r)$ as its net coefficient is negative. The resulting lower bound multiplied by $117600$ is, at $z=r-1/2$,
$$
        13-106z+52264z^2-25320z^3-2448z^4
                   \ge13-106z+38992z^2>0 .
$$
This proves (5).

## 3. The width and the endpoint must be estimated together

Use the returns of [DigitProfile](DigitProfile.md) with input $f$, so $a_1=p$, $w_1=d$, $Q_1=q$, and $Q_i=1+a_i-w_i$. We assume these returns have been constructed up to the required order, using reductions $r_2,r_3,r_4$ in (5) there. Suppose $b\ge B\ge2^{16}$. Put $\varepsilon=25/B$. Then for some $0\le x\le d$,
$$
 \boxed{\quad
   w_4\le2\varepsilon+x/36,\qquad
   Q_4\ge q-r_2-r_3-r_4-3\varepsilon+35x/36 .\quad}                \tag{6}
$$
Thus an upper estimate on the width can keep a compensating improvement in the endpoint.

Write $M_i(s)$ for upper bounds on descending speed at $Q_i+s$, in the notation of DigitProfile. At every level $M_i(s)=1+s$ is available. In fact $L=\min_z\operatorname{avg}_i\{z+\alpha_i\}\ge H\ge p$ by [RelativeWidth, (2)](RelativeWidth.md) on the reflected cycle and [BroadRows, Section 2](../rivers/BroadRows.md). Apply the exponential argument of [GeometricThreshold](GeometricThreshold.md) with lower affine constant $L$, multiplying by the exponential of the full sum of fractional parts as in DigitProfile, (3). This gives the bound since $Q_i\le1+p$.

Let $y_i=1+a_{i+1}-Q_i$, so $-r_{i+1}\le y_i\le w_i$ and
$$
                     Q_{i+1}-Q_i=y_i-w_{i+1}.
$$
In particular, if $M_i\le1/k$ through $w_i$, (10) of DigitProfile gives
$$
                w_{i+1}\le (y_i)_+/(k+1)+\varepsilon.              \tag{7}
$$
This keeps the actual final argument $y_i$ in the first inequality there. We use [RoundedDescent](RoundedDescent.md) with $V=10$ and at most three cells, hence time loss $24/B$, then $1/B$ for rounding. For (7) one constant bound through $w_i$ suffices.

The first bound in (2) gives (7) with $k=2$ at level one, so $w_2<.061$. For the velocity update in DigitProfile, (11), use a step function with values $1/2,1,2$ on the three successive intervals with right endpoints $.125,.55,1$. If $G(t)$ is the integral of one over one plus that step function, set $D(t)=\max(0,G(t)-24/B)$. From one its first and second iterates exceed $.181+.26$ and $.181+.061$. Thus $M_2$ has the same three bounds up to $.061,.26,1$. In particular $w_3<.021$. With those new endpoints the third iterate exceeds $.061+.021$, so $M_3\le1/3$ through $w_3$. This proves (7) successively with $k=2,2,3$.

If $w_4\le2\varepsilon$ use $x=0$ in (6), by (7) and $y_i\ge-r_{i+1}$. Otherwise set $x=36(w_4-2\varepsilon)$. Reading (7) backwards,
$$
       w_3\ge y_3\ge x/9+4\varepsilon,\quad
       w_2\ge y_2\ge x/3+9\varepsilon,\quad
           d\ge y_1\ge x+24\varepsilon .
$$
In the three endpoint increments $y_i-w_{i+1}$ use (7) again. They are at least $2x/3,2x/9,x/12$ respectively. Their sum proves (6). $\square$

For a finer numerical illustration, the checks also use (1), (4) and the 129-cell grid of DigitProfile with time loss $150/B$. At $B=2^{23}$ the seed $.181$ gives $w_5<.000512$. Inequality (6) uses just the three-cell estimates.
