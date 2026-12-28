# Averaging along arcs with a fixed direction of the slope

**Status.** Uniform phase estimates for $2^{48}\le b<2^{56}$. We use the actual cycle distribution even on the longest cycles. The [rational checks](verify_slope_average.py) are scalar bounds independent of the choice of label.

Let $D=b-1$. Take a nonzero stable cycle of fractions $\alpha_i=\{u2^i/m\}$ in lowest terms and write $\epsilon_i=\lfloor2\alpha_i\rfloor$, $\ell$ for the period, $P=b/\ell$. Let
$$
 f_0(z)=\operatorname{avg}_i(\alpha_i-\lfloor z+\alpha_i\rfloor),\quad
 \lambda=\min_z\operatorname{avg}_i\{z-\alpha_i\},\qquad
                     \omega=\lambda+\Lambda .
$$
Here $\Lambda$ is the limiting sign threshold of [RotationIteration](RotationIteration.md).

## 1. The moving argument estimate

Use any subinterval of a time period and a Lipschitz reference $z$ with $|z'|\le H$. Suppose the derivative is monotone with fixed weak sign on each of at most $M$ pieces, up to null sets, and has total variation at most $4M$ including jumps. For any consecutive list of at most $b$ inputs $i$ with $i/b$ in the interval we have
$$
 \begin{split}
 \frac1b\sum_i f_0(z(i/b)+s)-\frac{C}{\sqrt b}
   &\le \frac1b\sum_i\big(\epsilon_i-\lfloor z(i/b)+\alpha_i\rfloor\big)\\
   &\le\frac1b\sum_i f_{0,-}(z(i/b)-s)+\frac{C}{\sqrt b},\qquad
                          s=1/2500,\\[2pt]
 \begin{array}{c|rrr}
 H&2&3.6&6\\
 M&1&9&7\\
 C&1020&2100&2600
 \end{array} &                                                        \tag{1}
 \end{split}
$$
Each column is an allowed choice. One can translate the argument by any constant and start at any phase.

We detail the changes to [MovingFrequency](MovingFrequency.md). Use its Sections 1–4, including $g=\gcd(k,m)$, $B_g=b/n_g$ at the reduced period $n_g$, and $p=|v|B_g$ at nonzero time frequency $v$. The combined weight of the two signs of the spatial frequency $k$ is at most
$$
       a_k=\frac1{\pi k}\min(1,K/k),\qquad K=800.
$$
Thus $\sum a_k<2.8$, $\sum\sqrt{k}a_k<36.1$ by the same integral bounds. We also have $\sum a_k(\log(k/K))_+<1$. Indeed $\log(k/K)\le\sqrt{k/K}$ for $k>K$ and the sum of $k^{-3/2}$ there is at most $2/\sqrt K$.

For $p>2Hk$ use the total variation $4M$ in the summation by parts of Section 2 there. The bound becomes $1/p+4Mk/p^2$ for the normalized sum. Multiplying by $B_g$ and summing over both signs gives at most
$$
                      2(1+\log b)+8M/H\le 80+8M/H .
$$
Also use the trivial bound one for $p\le9$ in the remaining range, at cost at most 18 after the same summation.

On $9<p\le2Hk$ put $L=1.5\sqrt p$. For each fixed positive $|v|$, on each of the $M$ pieces, one of the two signs has derivative of magnitude at least $p$ in the phase $kz(t)+vB_gt$. Its contribution is at most $1/(\pi p)+2/b$ by the monotone increment estimate of MovingFrequency. For the other sign there are at most two intervals off the set of derivatives in $[-L,L]$. They cost at most $2/(\pi L)+4/b$. We include the length of the remaining interval separately. These estimates only require $k\le b/80$, so the largest normalized increment in this part is at most $3H/80\le3/8$. The total in the normalization of (2) of MovingFrequency from these nonzero derivative bounds, apart from rounding and before the small-derivative lengths, is at most
$$
       \frac{4M\sqrt{2H}}{1.5\pi}\,36.1+
         \frac M\pi\big((1+2.5+6.7)\,2.8+1\big).
$$
We used the harmonic sum to $2Hk$, $\log(2H)<2.5$, $\log K<6.7$ and the logarithmic moment above. This improvement uses the direction on each piece, even when the different pieces have opposite signs.

For the small-derivative lengths sum first over $k$ at each time, just as in Section 4 there. Since $L/p<1/2$, only one time sign can occur. The logarithm of the endpoint ratio is at most $3.3/\sqrt p$ and $k\ge p/(2H)$. Consequently this contribution is at most
$$
        \frac{3.3}{\pi}\,4\sqrt{2HK}\,1.62+
        \frac{2H}{\pi}\sum_{g\mid m}g^{-1/2}\mathcal L(2HK/g),
 \qquad
 \mathcal L(y)=
    \begin{cases}2+\log y&y\ge1,\\2y&0<y<1.\end{cases}
$$
Here $\sum_{g\mid m}g^{-3/2}<1.62$. The divisor sum is bounded by the Euler product and finite calculation in MovingFrequency with $2HK$ in place of its cutoff. We use the same fifteen odd primes as an upper bound on the allowed factors. Rounding the frequency interval endpoints costs less than one, using $100/b$ per pair and $\sum_{k\le b/80}ka_k\le41K$. The omitted tail beyond $b/80$ also costs less than one. Adding four to cover these terms and telescoping gives upper bounds $921,2044,2473$ after rounding up in the three columns. This proves (1).

## 2. The first period comparison

Assume $P\le2^{14}$. The full-mean smoothing argument of [CentralComparison, (3)](../rivers/CentralComparison.md), with allowance $0.024$, gives
$$
        |f_0(z)-(1/2-z)|\le0.024,\qquad \omega\ge0.396 .             \tag{2}
$$
Indeed the absolute error in the first assertion is at most $0.012+2.8P/(0.024\pi^2\sqrt b)<0.024$. For the second, $\lambda\ge0.476$. At $a=0.05$ the reciprocal-time integral on $[a,a+1]$ is at least $\log(1.574/0.574)>1$, so $p_1\ge0.05$. By [UnitRotation](UnitRotation.md),
$$
            1-q_1\le\tfrac12-\log(1.574/1.024)<0.08 .
$$
Use $\Lambda\ge q_1-1$.

We claim (4) of [TransportCost](TransportCost.md) at $j=2$ for every $|A|\le4.23$ with
$$
                              \eta_2=0.00170 .                       \tag{3}
$$
For a reference $Y$ there put $z=A+\{t\}-Y+\mathrm{constant}$, $a=|A-1/2|$. As in [MovingArgument, Section 5](MovingArgument.md), within a period the path $Y$ is first nondecreasing and then nonincreasing. On an open strip the derivative of $z$ is monotone and has fixed weak sign. Indeed the allowable derivatives are ordered by $z$, so a strictly positive derivative at a point of the inclusion forces continued increase, and likewise for a strictly negative one. On a constant integer interval the slope is one. On one open strip the variation of $z'$ is at most $2.048$ by (2), since the argument has range of length at most two. At a strip boundary both limiting velocities are allowed by the closed inclusion, whose interval has length at most $1.048$ by (2). This proves the variation bound $4M$ including the waiting intervals. For all these estimates one can use the one-sided values in (2).

If $a\le1.5$, then $|Y'|,|1-Y'|\le3.6$ and the variation of $Y$ is at most $1.5+0.024+\int_0^1\max(t,1-t)\,dt<3$. In the last inequality bound $|Y'|$ by $a+0.024+\max(t,1-t)$ in local time. The two monotone parts meet at most four integer heights counted with multiplicity, since the sum of their lengths is below three. Hence there are at most five open visits and four waiting pieces. The middle column of (1) applies. Use Section 4 of TransportCost with $V=3.6$, $O=2.06$, $s$ increased by $6/b$ for sample variation, and $E=2100/\sqrt b+200/b$. Indeed $VE<0.00046$, so (2) gives the oscillation bound for this $\theta=VE$. The gap and tolerance inequalities there hold with (3).

For $a>1.5$ the path is monotone, with $|Y'|\le V_y=a+1.024$ and $|1-Y'|\le6$ by (2) and $|A|\le4.23$. Its variation is less than six and it has at most seven open visits without waiting. On a duration $T$ it moves by at least
$$
                           (a-0.524)T-1/8 .
$$
Indeed the lower bound in its direction is $a-0.024-\{t\}$ or $a-0.024-(1-\{t\})$. The centered fractional part has a primitive of oscillation $1/8$. Thus the last column of (1) applies, and the second choice in Section 4 of TransportCost with $c=a-0.524$, $d=1/8$, $E=2600/\sqrt b+200/b$ gives (3). Here $(V_y+1+d)/c$ is largest at $a=1.5$. For the two columns the hypotheses $r+W<0.001$ and the costs are included in the checks.

Finally the first column of (1) applies to the positive reference of [PeriodBarrier, Section 3](PeriodBarrier.md) with input $f_0$ at $p_1-r$ for $0<r\le0.01$. Its argument is constant or increases with monotone derivative of magnitude below two by (2). The same column applies to affine arguments with slope zero or one. In these cases (8) of TransportCost has error $1020/\sqrt b+200/b$ and argument allowance $1/2500+2/b$.

## 3. The fast coefficient at the same radices

Let $g_i$ be the least fast coefficient on any rotation orbit. Uniformly in $P$ we have
$$
          g_i/b>\lambda-0.020,\qquad
     g_i/b>\lambda-9/P\quad\text{if }2^{14}\le P\le b/80 .          \tag{4}
$$
For the first assertion when $P<2^{14}$ use a fixed translate in the graph proof of [TriangularClock, Section 3](TriangularClock.md). For any $z$ and any consecutive $T$ phases,
$$
                    \sum\{z-\alpha_i\}
                    \ge T(\lambda-1/2500)-112\sqrt b .
$$
Indeed increase the argument by a uniformly distributed amount in $[0,1/2500]$. This loses at most $1/2500$ per input, and each complete mean is at least $\lambda$. For the centered smoothed sum use the reduced denominator for every spatial frequency as above. An interval sum at nonzero frequency $v$ on its period $n$ has magnitude at most $n/(2|v|)$ by geometric summation. The normalized complete coefficients are at most $\sqrt b/n$, so summing the two signs costs at most $(1+\log b)\sqrt b$ per unit of spatial weight. Use the weight sum below $2.8$.

Take $T=\lfloor b/2000\rfloor$ at $\mu_0=\lambda-0.018>0$. The discrepancy per input plus the loss from moving the translate is at most
$$
                 1/2500+112\cdot2001/\sqrt b+6/2000<0.018 .
$$
As in TriangularClock the spatial weight costs less than $2T$ in coefficient units. This proves the first estimate for $P<2^{14}$.

For $P\ge2^{14}$ use $T=\ell$ at $\mu_0=\lambda-6/P$ if $\ell\ge80$. Then $(5T+4)/D<6/P$, and the spatial allowance $A$ of [FastMoment, Section 4](FastMoment.md) is at most $T/2+7+\log(T+2)<T$. Its coefficient loss is below $2T$. For shorter periods use $T$ the least multiple of $\ell$ at least 80, hence $T<160$, at $\mu_0=\lambda-6T/b$. The same argument gives total loss less than $8T/b<1280/b$. Both choices have $\mu_0>0$ by [BinaryWidth](BinaryWidth.md). This proves (4) and in particular the convenient form
$$
           P\ge2^{14}\quad\Longrightarrow\quad
                g_i/b>\lambda-9/P-1280/b .                         \tag{5}
$$
All estimates apply to arbitrary rotations of the chosen cycle. $\square$
