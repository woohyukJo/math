# A lower bound for fast motion in terms of the cycle moment

**Status.** Uniform hand argument. One inequality compares the coefficient needed at speed $b$ with the same average distance that bounds the cost at speed one. All estimates are simultaneous over the rotation orbits of a nonzero cycle.

Fix $b\ge128$, $D=b-1$, $R=\lceil\log_2 D\rceil$, $K=R-1$. On a nonzero stable doubling cycle of length $\ell$ modulo $D$, write $x_i=d_i/D$ for the successive fractions and
$$
         H=\frac1{2\ell}\sum_{i=0}^{\ell-1}\|x_i\|,\qquad
             H'=H+\frac{(1-16H)_+}{16K}.
$$
The norm is distance to the nearest integer. As in [BinaryWidth](BinaryWidth.md), $H\le1/6$. Let $g_i$ denote the first speed-$b$ coefficients of [FastLines](FastLines.md), now indexed by the minimal rotation orbits. For the probability measure of this cycle let $\Lambda$ be the limiting sign boundary of [RotationIteration](RotationIteration.md).

**Theorem.** On every orbit,
$$
 \boxed{\quad
   g_i>bH'-2\sqrt b\log b
       \ \ge\ -b\Lambda+\frac{b}{24R}-2\sqrt b\log b .\quad}         \tag{1}
$$
Here $\log$ without a base is natural. The proof gives a smaller error on short cycles. In particular (1) is useful even when $-\Lambda$ is positive. The simpler lower bound $g_i>b/\max(12,R)-26$ of [FastFloor](FastFloor.md) remains available.

To see the second inequality use $\Lambda\ge-H/(1+2H)$ from [BroadRows, Section 2](../rivers/BroadRows.md). If $H\ge1/16$, then $2H^2/(1+2H)\ge1/144$. Otherwise
$$
 H'-\frac H{1+2H}\ge
      \frac{16}9H^2+\frac{1/16-H}{K}
           \ge\frac1{16K}-\frac9{64K^2}\ge\frac1{24R}.
$$
The last comparison is $4K^2-15K-27\ge0$ for $K\ge6$.

## 1. A charge on three binary digits

Use any finite path in the graph of FastFloor. At phase $d_i$ and units digit $0\le w_i<b$, take an arbitrary jump $J_i\equiv1+d_i\bmod D$ and write
$$
 w_i+J_i=b l_i+w_{i+1},\quad 0\le w_{i+1}<b,\quad
 u_i=1-w_i/b,\quad z_i=x_i-w_i/D\bmod1 .
$$
Lift the translates to the real line by $z_{i+1}-z_i=(l_i-1)/D$. This is consistent by the doubling rule. Write $d_i^*=\|x_i\|$ and $a_i=|l_i-1|/D$. Since $u_i\ge\{z_i-x_i\}$ and $\|x_{i+1}-x_i\|=d_i^*$,
$$
                u_i+u_{i+1}-d_i^*\ge -a_i .                        \tag{2}
$$

A constant run of at least three bits in the periodic binary expansion gives a stronger estimate on its last three positions. With **one** translate $z$ replace $u_j$ by $\{z-x_j\}$ there. In a zero run the three fractions are $x/4,x/2,x$ with $1/4\le x<1/2$. In a one run they are $1-x/4,1-x/2,1-x$ for such an $x$. The sum of the two left sides of (2) is then at least $1/8$. Indeed as a function of $z$ it is increasing between the three jumps. At the three indicated representatives, in their listed order, the values are
$$
 \begin{array}{c|ccc}
      \text{zeros} &3-2x&1-x&x\\
      \text{ones}  &x/2&1-x/2&3-5x/2 .
 \end{array}
$$
The cycle contains no dyadic fraction. Taking $z$ equal to the largest of the three lifted translates loses at most $4(a_i+a_{i+1})$ on the two edges beginning at $i,i+1$. This uses that increasing an argument by $t\ge0$ increases its fractional part by at most $t$.

In $n$ successive inputs let $T$ count complete runs of length at least three. Each run has length at most $K$ because the fractions and their complements are at least $1/D$. At most $2K$ positions belong to incomplete ends. The complete runs of length one or two account for at most $8\sum_{i<n}d_i^*$ positions, since each last bit has $d_i^*\ge1/4$. Therefore
$$
                 KT\ge n-2K-8\sum_{i<n}d_i^* .
$$
Use disjoint terminal triples, and (2) on all unused edges. We obtain
$$
       \sum_{i<n}u_i\ge
         \frac12\sum_{i<n}d_i^*+\frac{T}{16}
                           -2\sum_{i<n}a_i-\frac12 .                \tag{3}
$$
The last half covers the two endpoints of the path.

## 2. A partial sum of distances

Uniformly in the starting rotation and $n$,
$$
 \left|\sum_{i<n}(d_i^*-2H)\right|\le B,\qquad
       B=\min\{\ell/8,\ (3/2)\sqrt D(1+\log\ell)\}.                 \tag{4}
$$
Delete full periods. A remainder of length $t$ has deviation at most $t(\ell-t)/(2\ell)$ by comparing the means of the two pieces, giving the first bound.

For the second write $x_i=\{u2^i/m\}$ in lowest terms. Use the elementary complete sum estimate (4) of [RotationMargins](RotationMargins.md) at this odd denominator. For the normalized finite Fourier coefficients of $\|j/m\|$ the second difference has sum of absolute values at most $4/m$. Thus the coefficient at $0<k<m$ has absolute value at most $1/(4k_*^2)$, where $k_*=\min(k,m-k)$, using $|1-\exp(2\pi\mathrm i k/m)|\ge4k_*/m$. In particular the sum of these bounds times $\sqrt{\gcd(k,m)}$ is at most $\frac12\sum_{k\ge1}k^{-3/2}<3/2$.

Expand the indicator of the time interval on the period of length $\ell$, deleting its mean. Its nonconstant normalized Fourier coefficients have sum of absolute values at most $1+\log\ell$ by the geometric sum bound $1/(2\min(v,\ell-v))$. The zero spatial frequency also disappears. The complete sum bound $\sqrt{m\gcd(k,m)}$ now proves (4) since $m\le D$.

Using $T\ge0$ or its lower bound above in (3) gives
$$
         \sum_{i<n}u_i\ge n H'-B/2-5/8-2\sum_{i<n}a_i .            \tag{5}
$$

## 3. A bounded potential

Put
$$
       \mu=\frac{H'}{1+10/D},\qquad
       G_i=J_i/b-\exp((J_i-w_i-b\mu)/b).
$$
Then $0<\mu\le1/6$, and for each edge
$$
 G_i\le\mu-u_i,\qquad
 G_i+\tfrac38(u_i-u_{i+1})\le\mu-|l_i-1|/5 .                        \tag{6}
$$
The first bound is the tangent inequality. For the second use the optimization of [FastFloor, Section 1](FastFloor.md) with the larger $\mu$. The two upper bounds for $l\le0$ and $l\ge2$ respectively are
$$
 \tfrac5{16}l+\tfrac{11}{16}(\mu+\log(11/16)),\qquad
 -\tfrac38 l+\tfrac{11}8(\mu+\log(11/8)).
$$
They suffice already at $l=0,2$ by $\log(16/11)>4/11$ and $\log(11/8)<0.32$, and their slopes give the remaining cases. At $l=1$ use $1-e^{-\mu}\le\mu$.

On a path with positive reward (6) implies $\sum_{i<n}|l_i-1|\le5(n\mu+3/8)$. Sum the first bound in (6) and apply (5). Then
$$
          \sum_{i<n}G_i\le n\big((1+10/D)\mu-H'\big)
                          +B/2+5/8+15/(4D)< B/2+1 .
$$
At each state let $\Phi$ be the supremum of the rewards of all finite paths starting there, including the empty path. Prepending an edge gives a potential $\mathcal H(d,w)=w/b+\Phi(d,w)$ valued in $[0,M]$, $M=\lceil B/2\rceil+2$, satisfying for every jump
$$
        l+\mathcal H(d',w')-\mathcal H(d,w)
                              \le\exp((J-w-b\mu)/b).               \tag{7}
$$

## 4. Weight loss with a larger range of the potential

Use [OrderedCharge, Sections 2–3](OrderedCharge.md) at $r=\exp(-1/b)$, $p=b\mu$, now taking
$$
 T_0=4+\lceil\log(M+1)\rceil,\quad A=M+T_0-1,\qquad
                  E=A/b+4(A+1)/b^2 .
$$
The integral there has slope $\min_{0\le i\le q}r^{s(q-i)}\exp((i-A)_+)$ on row $q$. Its mass through $P=b^n$ exceeds $(1-E)L^n$ for $L=\sum_{j=0}^{D}r^j$, by the same carry count, using $1-r<1/b$ and $L-1>b/2$. There is no restriction on $A$ in that count. For jumps of row length at most $T_0$, (7) applies directly whenever the potential increases. For $l\ge T_0+1$ the full-row estimate required there is
$$
          M+T_0+\sum_{i=1}^{l-T_0} e^i\le e^{l-5/2}.
$$
At the first value use $e^{T_0-3/2}\ge e^{5/2}(M+1)>M+T_0+e$. The left side then grows by at most the factor $e$ at each increment. This verifies the estimate even though the potential range may grow with the base.

Consequently a nonnegative portion of the ordinary exact rule at coefficient $a$ going from $o(P)$ to $bP-o(P)$ within $P$ consecutive clocks along unbounded powers requires $1-E<r^{p-a}$. Indeed each potential increase is at most $r^{p-a}r^{s(t)}$, and the starting and terminal losses are $o_b(L^n)$ at this fixed base. Such passages exist at $g_i$ by [SupportedRecords](SupportedRecords.md). Since $A\le b/16+7+\log(b/16+4)<b/7$, $E<0.15$. Hence
$$
             g_i>b\mu-\frac{bE}{1-E}> bH'-2-\tfrac54 A .
$$
This is the promised refinement on short cycles. Finally $A\le(3/4)\sqrt b(1+\log b)+7+\log(b/16+4)$ by (4), so $2+5A/4<2\sqrt b\log b$ from $b=128$ onwards. This proves (1). $\square$

The [checks](verify_fast_moment.py) test the triple calculation, the lower width, the Fourier bound by variation and the scalar estimates. The growth threshold $g_i$ is never evaluated by experiment.
