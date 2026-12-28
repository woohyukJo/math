# A finite error for a moving phase average

**Status.** Analytic bound with a scalar certificate. We use an arbitrary nonzero doubling cycle. No distribution assumption on that cycle or lower bound on the curvature of the reference is required.

Let $2^{56}\le b<2^{64}$, $D=b-1$. Use the phase fractions $\alpha_i=\{u2^i/m\}$ in lowest terms and $\epsilon_i=\lfloor2\alpha_i\rfloor$. Put $f_0(s)=\operatorname{avg}(\alpha_i-\lfloor s+\alpha_i\rfloor)$ using the actual cycle. Let $z$ be Lipschitz on an interval of length at most one with $|z'|\le10$ almost everywhere. Assume its derivative is monotone almost everywhere on each of at most twelve consecutive pieces. Take any consecutive list of integer inputs $i$ with $i/b$ in this interval, of size at most $b$.

**Theorem.** Put $s=1/5000$. Then
$$
 \begin{split}
 \frac1b\sum f_0(z(i/b)+s)-E
     &\le\frac1b\sum\big(\epsilon_i-\lfloor z(i/b)+\alpha_i\rfloor\big)\\
     &\le\frac1b\sum f_{0,-}(z(i/b)-s)+E,\qquad
                     E=9000/\sqrt b .                              \tag{1}
 \end{split}
$$
The estimate also holds on each occasion of starting a cycle at a different phase. By [MovingArgument, Section 5](MovingArgument.md), a reference $z(t)=a+t-Y(t)$ at parameter $|a|\le7.5$ in one time period of the rotation with input $f_0$ satisfies these hypotheses. Indeed at $a\ge2$ or $a\le-1$ the motion of $Y$ is monotone with strict sign almost everywhere in the interior and its total variation is at most $9.5$. Otherwise it is first nondecreasing and then nonincreasing with total variation at most three. The two monotone parts together then meet at most five integer levels counting multiplicity, with at most six intervening open-strip visits. Allowing intervals of constant integer height gives at most eleven pieces. The inverse-time references and constant or affine arguments of slopes zero or one are also allowed. Adding a constant to $z$ does not affect the hypotheses.

## 1. Expansion and reduction of the denominator

Use $e(x)=\exp(2\pi\mathrm i x)$. As in MovingArgument, average the floor after increasing its argument uniformly by an amount between zero and $s$ for the lower inequality, or decreasing it by this amount for the upper inequality. The terms $\epsilon_i-\alpha_i=\alpha_i-\alpha_{i+1}$ telescope at cost $1/b$. The other terms use the translated fractional part. For the two spatial frequencies $k,-k$ combined, the absolute coefficient sum of the smoothed fractional part is at most
$$
       a_k=\frac1{\pi k}\min(1,K/k),\qquad K=1700,\qquad k\ge1.
$$
This follows by integration as $1/(\pi s)<1700$. We have $\sum a_k\le10/3$ and $\sum \sqrt{k}a_k\le56$, using the two integral bounds $(2+\log K)/\pi$ and $4\sqrt K/\pi$.

For each positive $k$ put $g=\gcd(k,m)$ and take $n_g$ the period of doubling modulo $m/g$. If $m/g=1$ the centered exponential vanishes. Otherwise set $B_g=b/n_g\ge g$. In the expansion of $e(k\alpha_i)$ minus its mean on the time period $n_g$, every coefficient at $v\ne0$ is bounded by $\sqrt{m/g}/n_g$, by the complete sum estimate in [MovingArgument, (3)](MovingArgument.md) with its reduced denominator. Let
$$
    A_{k,v}=\frac1b\sum_i e\big(kz(i/b)+vi/n_g\big),\qquad
                          0<|v|\le n_g/2
$$
with a single representative at the even endpoint. Negative $k$ use conjugation and the opposite time frequencies. After multiplication by $\sqrt b$ we need to bound
$$
                  \sum_{1\le k\le b/80}
                    a_k\frac{B_g}{\sqrt g}\sum_{v\ne0}|A_{k,v}|.    \tag{2}
$$
For the tail use the trivial bound two on the difference from the mean before time expansion. It costs less than one after scaling since $2\sqrt b K/(\pi\lfloor b/80\rfloor)<1$. Replacing the remaining spatial exponential by its mean gives the one-sided averages in (1) by monotonicity.

## 2. Time frequencies outside the range of slopes

Write $p=|v| B_g$. The continuous phase derivative is $k z'(t)+vB_g$. The total variation of $z'$ on the interval is at most $480$, allowing the jumps between pieces. For $p>20k$, consecutive phase increments have the same sign and absolute values between $p/(2b)$ and $3p/(2b)\le3/4$. Their total variation is at most $480 k/b$, by integrating the shifted derivatives over the step.

The normalized sum has bound
$$
                       |A_{k,v}|\le1/p+480 k/p^2 .
$$
Indeed use the geometric summation-by-parts multiplier $1/(1-e(x))$. The two endpoints together cost at most $1/(\sqrt2 p)$ after normalization by $\sin(\pi p/(2b))\ge\sqrt2 p/b$ and the same sine bound on the full increment range. For the variation the derivative of the multiplier is bounded by $\pi b^2/(4p^2)$ there. This also covers a single term directly. Summing over both signs and using $\sum_{j>u} j^{-2}\le 2/u$ gives
$$
                B_g\sum_{p>20k}|A_{k,v}|
                         \le 2(1+\log b)+96\le188 .                \tag{3}
$$
For $p\le36$ still in the other range, use $|A_{k,v}|\le1$, with at most $72/B_g$ frequencies.

## 3. The part with nonzero derivative

It remains to treat $36<p\le20k$. Put $L=3\sqrt p<p/2$. In each monotonicity piece the derivative belongs to $[-L,L]$ on at most one interval, using a monotone version. Outside that interval there are at most two remaining intervals of fixed derivative sign. On each of them the normalized first derivative estimate is
$$
                          1/(\pi L)+2/b .
$$
To see the constant, consecutive increments of one sign have magnitude between $L/b$ and $3/8$, since $k\le b/80$. They are monotone. The real part of the summation-by-parts multiplier is $1/2$, and its imaginary part is $\cot(\pi x)/2$ up to sign. The endpoint and variation contributions together are at most $1+b/(\pi L)$ before division. The bound allows rounding an endpoint, and one-term intervals obey it too.

Bound the samples on the remaining intervals by their total length plus endpoint rounding. Thus for each $(k,v)$ the cost off the small-derivative lengths is at most $24/(3\pi\sqrt p)+100/b$. We use
$$
               \sum_{0<p\le20k}\frac1{\sqrt p}
                         \le4\sqrt{20k}/B_g .
$$
It follows that the first term costs at most $48\sum a_k\sqrt k$ in (2). The rounding term costs less than one since $B_g$ times the count is at most $40k$ and $\sum_{k\le b/80} k a_k\le K(2+\log b)$.

## 4. Summing the small-derivative lengths in the other order

We sum first over the spatial frequency $k$ at each fixed time. Put $u=|z'(t)|\le10$. If $u=0$ there is no contribution. For $u>0$ only one sign of $v$ can contribute. At fixed $g\mid m$ and $p=v B_g$ with $v$ now positive we need
$$
                     p-3\sqrt p\le ku\le p+3\sqrt p .
$$
Allow all multiples of $g$ in this range. Their combined weight is at most
$$
        \frac1\pi\min(1,20K/p)
                         \left(\frac{6.6}{g\sqrt p}+\frac{20}p\right).  \tag{4}
$$
Indeed $k\ge p/(2u)$ and the harmonic sum on a progression is bounded by the reciprocal of the lower endpoint plus the logarithm of the endpoint ratio divided by $g$. Here $\log((1+x)/(1-x))\le2.2x$ for $0\le x\le1/2$ by the power series and $\log 3<1.1$.

Let $M=20K$. For the first term of (4) use the decreasing integrand to get
$$
    B_g\sum_{v\ge1}\frac{\min(1,M/(vB_g))}{\sqrt{vB_g}}
                       \le4\sqrt M .
$$
For the second use $B_g\ge g$ and
$$
        \sum_{v\ge1} \frac{\min(1,M/(vB_g))}{v}
                  \le L(M/g),\qquad
     L(y)=\begin{cases}2+\log y&y\ge1,\\2y&0<y<1.\end{cases}
$$
The first bound in $L$ follows from the first summand and the integral of the decreasing function from one to infinity. Therefore the total contribution, including the factor $B_g/\sqrt g$ of (2), is at most
$$
             \frac{6.6}\pi\,4\sqrt M \sum_{g\mid m}g^{-3/2}
                       +\frac{20}\pi \sum_{g\mid m}g^{-1/2}L(M/g).    \tag{5}
$$
The bound is uniform in time, so integration over the time interval costs no further factor. This step avoids a pointwise bound on the time spent near a prescribed derivative.

The two sums in (5) are less than 2 and 260, respectively. For the first, even the sum over positive odd integers is below two by integral comparison. For the second, $m<2^{64}$ is odd, so it has at most fifteen distinct prime factors. Replacing them in increasing order by the first fifteen odd primes only increases the upper sum, since the summand is decreasing. Allow all nonnegative exponents of these primes. The [integer calculation](verify_moving_frequency.py) sums the terms through $M$ with $\log(M/g)$ rounded up to $0.70$ times the binary length of $\lfloor M/g\rfloor$. The remainder is $2M$ times a tail of the Euler product with exponent $3/2$, rounded upwards by subtracting lower bounds on its first terms.

## 5. Total

Use $\pi>3$, $\sqrt M<185$. The contributions (3), the small frequencies, the nonzero derivative estimate and (5) sum to less than
$$
            (188+72)\,10/3+48\cdot56
                      +(6.6/3)\,8\cdot185+(20/3)\,260=8544 .
$$
Even including the tail, interpolation of frequency endpoints and the telescoping term, the scaled error is below 9000. This proves (1). $\square$
