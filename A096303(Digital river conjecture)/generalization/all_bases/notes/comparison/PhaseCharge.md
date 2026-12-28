# An explicit speed gap from every nonzero doubling cycle

**Status.** Hand proof candidate. We work at a fixed $b\ge11$, $D=b-1$, $s=s_b$ and $F(x)=x+s(x)$. On a nonzero stable doubling cycle take $0<d_t<D$ with $d_{t+1}\equiv2d_t\bmod D$. In the ordinary comparison use
$$
       x(t+1)\le F(x(t))+a-s(t),\qquad x(t)-t+a-1\equiv d_t\bmod D.  \tag{1}
$$
The estimate applies to equality as well. The phase condition is imposed on the inputs.

Put
$$
 \begin{gathered}
       r=e^{-1/b},\quad L=\sum_{j=0}^D r^j,\quad R=\lceil\log_2 D\rceil,\quad
       X_t=\|d_t/D\|,\qquad
       m_R=\frac{1-1/D}{\sum_{j=0}^{R-1}e^{j/b}},\\
       E=\frac{2(1-e^{-1})}{L}+(1-1/L)^{-2}-1-2/L .
 \end{gathered}
$$
Here $\|\cdot\|$ denotes distance to the nearest integer.

**Theorem.** If nonnegative portions from $o(P)$ reach $bP-o(P)$ within $P$ consecutive updates on unbounded powers $P=b^h$, then
$$
              \boxed{\quad
                 a\ge1+b\log\frac{1-E}{1-0.45m_R}.
                    \quad}                                         \tag{2}
$$
This holds for any initial clocks and rotations. In particular for $b\ge100$,
$$
                 a>0.431\, b/R-1.14,\qquad a\ge6.                 \tag{3}
$$
One can use the larger of $m_R$ and
$$
        \frac{\sum_{t=0}^{l-1}X_t}{\sum_{j=0}^{l-1}e^{j/b}}           \tag{4}
$$
for a cycle of period $l$. The lower bound applies to every first speed-$b$ coefficient $g_i$ on the cycle.

Unlike [PhaseSpeed](PhaseSpeed.md) the estimate here uses a short **one-sided** weighting of a complete string of phases, with no discrepancy theorem. The constant in the savings is slightly smaller. The proof also replaces the erased regions at a carry by weights with a cap depending on the distance to the carry.

## 1. An elementary lower bound for a string of phases

We claim that every string of $R$ consecutive inputs satisfies
$$
                           \sum_{i=0}^{R-1} X_{t+i}\ge 1-1/D.       \tag{5}
$$
Write $x_i=X_{t+i}\in[1/D,1/2)$. Then $x_{i+1}=\min(2x_i,1-2x_i)$. If all $x_i<1/4$ up to $R-2$, the sum is $(2^R-1)x_0$ and suffices. Otherwise let $j\le R-2$ be the first index with $x_j\ge1/4$. Through $j+1$ the sum is $1-x_0$. Put
$$
               m=R-j-2,\quad u=Dx_0,\quad z=Dx_{j+1}=D-2^{j+1}u .
$$
We need at least $(u-1)/D$ in the remaining $m$ places. Since $z>0$, $u<2^{m+1}$, which handles $m=0$. If any of the remaining terms except the last is at least $1/4$, that term and its successor sum to at least $1/2$, also sufficient.

In the remaining case the tail times $D$ is $(2^m-1)w$, where $w=\min(2z,D-2z)$ is a positive integer. If $w\ge2$, use $u\le2^{m+1}-1$. If $w=1$, necessarily $D-2z=1$, so $2^{j+2}u=D+1\le2^R+1$ and integrality gives $u\le2^m$. This proves (5).

On any interval of $P$ consecutive clock inputs, multiply each complete instance of (5) by the weight $r^{s(t)}$ at its first input. Since $s(t+j)\le s(t)+j$ we have
$$
                     r^{s(t)}\le e^{j/b}r^{s(t+j)} .
$$
After summing, the weighted sum of the $X_t$ is at least $m_R$ times the sum of the clock weights, up to an additive error $O_b(1)$ from the last $R-1$ inputs. Using a whole period in place of (5) gives (4). The argument works also on a shorter interval, with the same error.

## 2. A level weight with small losses

On the spatial rows $qb,\ldots,(q+1)b-1$ let
$$
    p_q=r^{s(q)},\qquad
    w_q=\min\left(p_q,\ \min_{1\le i\le q} e^{(i-2)_+}p_{q-i}\right)
$$
with the second minimum omitted for $q=0$. Then
$$
                       \sum_{q<P} w_q\ge(1-E)L^h.                   \tag{6}
$$
For each earlier row $q-i$, use the highest differing place $k$ and put $u=q\bmod b^k$. We have $i\ge u+1$ and $s(q-i)\le s(\lfloor q/b^k\rfloor)+Dk-1$. A loss from this earlier row therefore requires $(u-1)_+<(Dk-1)/b<k$, hence $k\ge1$ and $u\le k$. For $k=1$ the maximal loss per allowed suffix is at most $1-e^{-1}$ times the prefix weight. For $k\ge2$ bound it by the prefix weight. Sum over $u$ and $k$, as in [SharpLines, Section 3](SharpLines.md). This gives $2(1-e^{-1})/L+\sum_{k\ge2}(k+1)L^{-k}=E$. In particular $E<1$ since $L>0.63b$.

For $x=(q+1)b-1-u$, $0\le u<b$, define the nondecreasing potential
$$
  V(x)=\sum_{i<q}w_i+w_q(1-\psi(u/b)),\qquad
                       \psi(z)=\min(1,1.5z).
$$
It is zero at the initial point of row zero. Changes caused by moving either endpoint by $o(P)$ are $o(L^h)$ by (6)'s unmodified row weights and a cover with two intervals of power length.

## 3. A single jump

For a positive integer $J$ let $X=\|(J-1)/D\|$. We show
$$
                V(x+J)-V(x)\le (1-0.45X)r^{s(x)+1-J}.              \tag{7}
$$
Write the destination as $(q+l+1)b-1-v$, with $z=u/b$, $y=v/b$, so $J=bl+u-v$. After division by the last factor on the right, the exponent from the departing row is $e^{1-l-2z+y}$. For $0\le l\le2$ all contributing row weights are at most $p_q$, so the quotient is at most
$$
                    (l+\psi(z)-\psi(y)) e^{1-l-2z+y}.              \tag{8}
$$
It is enough to give $0.775$ when not using $X$. At $l=0$ the bound is $1.5(z-y)e^{1-2(z-y)}\le0.75$.

At $l=1$ we have $X\le b|z-y|/D$. For $z\ge y$ use
$$
      f(t)=(1+1.5t)e^{-2t}\le1-t/2,\quad t=z-y,
$$
by $e^{2t}\ge1+2t+2t^2$ and $t\le1$. For $z<y\le2/3$ use $(1-1.5t)e^t\le1-t/2$ at $t=y-z$, by differentiation. As $D/(2b)\ge0.45$ these bounds suffice. For $z<2/3\le y$ the bound is $1.5z e^{1-2z}\le0.75$, and for $2/3\le z<y$ it is at most $e^{-1/3}$.

At $l=2$ with $z\ge y$ use $2/e$ by maximizing $(2+1.5t)e^{-1-2t}$ at zero. For $2/3\le z<y$ use $2e^{-4/3}$. For $z<y\le2/3$ maximize $(2-1.5t)e^{t-1}$ to get $1.5e^{-2/3}<0.775$. Finally for $z<2/3\le y$ put $w=1-y$. The bound is $f(z)e^{-w}\le(1-z/2)/(1+w)\le1-(z+w)/2$ because $z+w\le1$. In this case $X\le b(z+w)/D$ since $J-1\equiv b+u-v\bmod D$.

For $l\ge3$ the quotient is bounded by
$$
 \big(\psi(z)+K_l+e^{l-2}(1-\psi(y))\big)e^{1-l-2z+y},\qquad
                   K_l=\sum_{i=1}^{l-1}e^{(i-2)_+}.
$$
The maximum over $z$ is at zero, since $K_l\ge2$. Now $K_l/e^{l-2}\le2/e$ by induction from $l=3$. For $y\ge2/3$ this gives at most $2/e$. Otherwise maximize $(2/e+1-1.5y)e^{y-1}$, obtaining less than $0.66$. This completes (7).

Apply (7) to the full permitted jump $J=s(x(t))+a-s(t)$ whenever positive, using monotonicity for any smaller step. Then $X=X_t$ by (1). Nonpositive permitted jumps have nonpositive gain. The resulting sum is at most
$$
             e^{(a-1)/b}\left((1-0.45m_R)L^h+O_b(1)\right),
$$
by Section 1 and the clock weight bound $L^h$. Combining with (6) proves (2).

## 4. A numerical consequence and the four blocks

At $b\ge100$ one has $R/b\le0.07$ and $(R-1)/b\le0.06$ by checking the first range and then the jumps of the ceiling. The chord bound $e^x\le1+1.04x$ on $[0,0.07]$ gives $m_R>0.959/R$ by averaging over $j$. Also $E\le2/b+9/b^2$, since $1/L<1/(0.63b)$ and
$$
                   \sum_{k\ge2}(k+1)L^{-k}
                       =\frac{3/L^2-2/L^3}{(1-1/L)^2}.
$$
Thus $b\log(1-E)>-2.14$ and $-\log(1-0.45m_R)\ge0.45m_R$. Since $b/R\ge100/7$, we get (3), including $a>5$.

In [WeightedBridge](../rivers/WeightedBridge.md), if all the thresholds are equal to the common coefficient $c=C\le0$, the numeric conditions there now follow for **every $b\ge100$**. Indeed $g-c\ge6$, and $c+D\ge b-\lceil3b/8\rceil$ by UpperDigit, sufficient for its fast launch. Hence in this case only the early exit assumption remains. More generally any spread $\Delta$ there with
$$
 b\ge5(\Delta+2),\qquad
               g-c\ge2(\Delta+2)\log(2\Delta+5)
$$
satisfies its weight condition. For this take $r=\exp(-1/(2(\Delta+2)))$, use $L<1+2(\Delta+2)$, $\sqrt e+e^{-5/2}<1+e^{-1/4}$. The other hypotheses of WeightedBridge still apply.

The [checks](verify_phase_charge.py) include rational bounds for fixed constants, test (5) on complete stable sets in a finite range, and sample the real jump estimates numerically. The inequalities in this note are independent of those samples.
