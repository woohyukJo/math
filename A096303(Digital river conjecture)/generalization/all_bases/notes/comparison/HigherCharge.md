# Separating the zero line from all nonzero phases at higher speeds

**Status.** Hand proof candidate. Fix $b\ge11$, $D=b-1$, $s=s_b$ and a stable nonzero doubling cycle with a minimal rotation orbit as in [FastLines](FastLines.md). Let
$$
 l=\max\{d:0<d<D/2,\ d\text{ belongs to the full stable cycle}\}.
$$
For each integer $v\ge2$, write $B=b^v$ and $a_B=B-vD$.

**Theorem.** The first coefficients of a line of speed $B$ for the ordered upper and exact comparisons satisfy
$$
              \boxed{\quad a_B+1\le \bar g_v\le g_v\le a_B+1+l .\quad} \tag{1}
$$
The same upper endpoint works for a single exact trajectory from a bounded input at every prescribed phase parameter in the orbit. Consequently in [PowerTrials](PowerTrials.md) one may start at $a_B+1$ and stop at $a_B+1+l$, leaving at most $l$ strict changes regardless of $v$.

## 1. The upper endpoint

Write $d_t$ for the comparison phase in $[1,D)$. Let $e_t=D-d_t$ and $A=1+l$. Then $b-A=D-l$ is the least high phase on the negative cycle. By [StationaryCycles, Section 1](../rivers/StationaryCycles.md),
$$
                 u_t=A+e_t,\qquad u_{t+1}=F(u_t)-A .
$$
For a direct check, $u_t$ is below $b$ on low $e_t$ and in $[b,2b)$ on high $e_t$, since $A\le\lceil b/2\rceil$. Thus $s(u_t)=u_t-D\lfloor2e_t/D\rfloor$. All $u_t<B$. The ordinary trajectory
$$
                         x(t)=(t+1)B-1-u_t
$$
has $s(x(t))=s(t)+vD-s(u_t)$ and therefore satisfies (1) of [SupportedRecords](SupportedRecords.md) with $c=a_B+A$. Its residue $x(t)-t+c-1$ is $d_t\bmod D$. This gives the upper bound. The construction uses a complement inside each ordinary spatial row.

## 2. A cost that notices the forbidden jump

We sharpen [SharpLines](SharpLines.md) by one integer on nonzero phases. Use $r=e^{-1/B}$ and $L=\sum_{i=0}^D r^i$. In Section 1 there replace the jump cost at distance $J>0$ by
$$
               r^{s(x)+a_B-J-\mathbf1_{J\equiv1\bmod D}} .
$$
The exponent subtracted after $a_B$ is nondecreasing with $J$, so the minimum path cost is again nondecreasing. The full permitted positive jump $s(x)+a-s(t)$ cannot be $1\bmod D$ on a nonzero phase. Thus when $a\le a_B$ the increase in cost is at most $r^{s(t)}$, including every smaller step. Again a change of endpoint of size $o(P)$ only costs $o(L^h)$ for $P=b^h$ by the unit jumps.

Use the row weights $p_q,w_q$ of (3) of SharpLines with $K=1.4$, and the modified potential
$$
 \begin{gathered}
           \alpha=0.24,\quad \gamma=1/2,\quad M=1+\alpha/B,\qquad
                \phi(z)=\frac{z+\gamma\mathbf1_{z>0}}{rB},\\
  V((q+1)B-1-u)=M\sum_{i<q}w_i-p_q\phi(u).
 \end{gathered}
$$
With $0\le u,z<B$ and $J=dB+u-z>0$ we must bound the increment divided by $p_q$ by
$$
        \exp\left(d-1+\frac{u-z+s(u)+\mathbf1_{J\equiv1\bmod D}}B\right).
                                                                    \tag{2}
$$
The following slack holds whenever $u>0$:
$$
                   (u+\gamma)/r+\alpha\le u+s(u).                   \tag{3}
$$
Indeed $e^{1/B}-1\le1/(B-1)$, and if $s(u)=1$ we have $u\le B/b$, otherwise $s(u)\ge2$. Use $b\ge11$ and $B\ge121$.

At $d=0$, for $z>0$ the old difference $\phi(u)-\phi(z)$ is unchanged and (2) follows from $t\le e^{t-1}$ at $t=(u-z)/B$ since $s(u)\ge1$. For $z=0$ use (3) and that same inequality at $(u+s(u))/B$. At $d=1$ use $w_q\le p_q$ and $p_{q+1}\ge r p_q$. The upper bound for the increment ratio is
$$
                1+\alpha/B+\phi(u)-(z+\gamma\mathbf1_{z>0})/B .
$$
For $u>0$ use (3), and for $u=0,z>0$ use $\gamma>\alpha$. At $u=z=0$ the jump is $B\equiv1\bmod D$, so its cost pays for the extra $\alpha/B$. Apply the exponential tangent at zero.

For $d\ge2$ it suffices as in SharpLines to check $u=0$ with the indicator omitted, since the baseline exponential is at least one and the additional $\phi(u)$ fits by (3). At $d=2$ set $t=1-z/B$ and $C=\min(K,p_{q+1}/p_q)$. The increment ratio at $u=0$ is at most
$$
                 M(1-\beta_q)+C(M-(z+\gamma\mathbf1_{z>0})/B).
$$
This follows by $w_{q+1}/p_q\le C$, $p_{q+2}/p_q\ge r C$ and $\beta_q=(C-1)_+^2/2$. For $z>0$ the expression is at most $1-\beta_q+Ct$ since $C\ge r$ and $r(\gamma-\alpha)\ge\alpha$. This is at most $e^t$. For $z=0$ simply use $M(1+K)<e$.

At $d\ge3$ the final subtraction pays at least $M w_{q+d-1}z/(Bp_q)$ since $z+\gamma\mathbf1_{z>0}\ge Mz$. Thus the old bound in Section 2 of SharpLines, with the new $K$, need only be multiplied by $M$. After division by $e^{d-2}$ we have
$$
    M\left(\frac K{e-1}+\frac{1-K/(e-1)}e+K t\right)
       \le M(0.884+1.4t)\le e^t ,
$$
using $M\le1.002$ and $1.4e^{-1+0.884/1.4}<0.98$. This proves (2).

## 3. Room at the endpoint

The estimate (5) of SharpLines applies with the new $K$. In its first sum use $K^2/2<1$. In the second sum there is no contribution for $k\le3$ because $3D/B<\log(1.4)$. With $L>10$ and $D<L$,
$$
       B\epsilon\le \sum_{k\ge1} k^2/11^k+
                       \sum_{k\ge4} k^2/10^{k-1}<0.16 .
$$
Consequently $M(1-\epsilon)>1$. At $BP-1$ the potential is at least $M(1-\epsilon)L^h$, strictly exceeding the available cost $L^h$ with uniform relative slack. This excludes even a near hit from $o(P)$ by clock $P$ at all coefficients through $a_B$. The margin is effective as in [FiniteWeights](FiniteWeights.md). This proves (1). $\square$

The [arithmetic checks](verify_phase_charge.py) include the stationary construction, the modified potential on representative jumps and both tails of the estimate. For speed $b$ the stationary complement need not fit. The separate estimate [PhaseCharge](PhaseCharge.md) applies there.
