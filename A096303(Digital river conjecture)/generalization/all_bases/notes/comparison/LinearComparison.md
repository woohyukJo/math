# A linear bound for digit-sum comparisons

Fix a base $b\ge2$, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$ and a positive integer stride $q$. The clock consists of $n$ consecutive terms of a nonnegative arithmetic progression of step $q$, in either order. In fact we allow them in any order, with each term used once. At a clock $t$ use the upper inequality
$$
 x'\le F(x)+a-s(t). \tag{1}
$$
A negative output ends a run. Fresh nonnegative entries up to $H$ are allowed at any time. There is no residue restriction.

**Theorem.** Put $a_+=\max(0,a)$. The largest state $M$ satisfies
$$
 M\le C_{b,q}\big(H+(1+a_+)n\big). \tag{2}
$$
For $n\ge1$ a more precise version is
$$
 M\le H+n\left[a_++C_{b,q}\left(\log(2+a_+)+\log(2+H/n)\right)\right]. \tag{3}
$$
In particular the dependence on the starting clock disappears. For fixed coefficient the iterated logarithm in [RowSpeed](RowSpeed.md) can be omitted. See [BoundedRepetitions](BoundedRepetitions.md) for the application to actual rivers.

The idea is to assign a weight to each **level passed**, even if the path jumps over it. For a positive step the weight of almost all its levels can be charged to the clock. The remaining levels are close to a carry of high order, and together have small weight. We use the same digit weights on both axes.

## 1. A short proof of linear growth for fixed coefficient

Fix $\lambda>0$ and put
$$
 w(y)=e^{-\lambda s(y)},\qquad L=\sum_{j=0}^D e^{-\lambda j},\qquad
 \sigma=\log_b L\in(0,1).
$$
The weight of $[0,b^k)$ is $L^k$ and that of an aligned block of this size is at most $L^k$. Thus on any interval of length $T\ge1$ the mass of integer points is $O_{b,\lambda}(T^\sigma)$, by covering it with two aligned blocks. The total weight of the clocks is $O_{b,q,\lambda}(n^\sigma)$.

Call an integer $y\ge1$ good if
$$
 s(x)\le s(y)+DK+(y-x)/2\qquad(0\le x<y) . \tag{4}
$$
Here $K$ is a sufficiently large fixed integer. If (4) fails, let $k$ be the highest differing digit position of $x,y$. Then $s(x)-s(y)\le Dk-1$, since the digit of $x$ at $k$ is smaller. Consequently $k>K$ and
$$
 y\bmod b^k< y-x < 2Dk.
$$
Indeed a multiple of $b^k$ lies strictly after $x$ and at or before $y$. Among the integers in $[0,b^p)$ the fraction of the weight failing (4) is at most
$$
 \sum_{K<k<p}\frac{2Dk}{L^k}<1/4 \tag{5}
$$
for large enough $K$, since the weight factors over the last $k$ places.

Choose $p$ with $b^p\le M<b^{p+1}$. If $H+1$ is at least a sufficiently small fixed fraction of $M$ we have $M=O_{b,\lambda}(H+1)$. Otherwise $[0,H]$ has mass at most $L^p/4$. At least $L^p/2$ of the mass is then on good levels $y>H$ below $b^p$.

Each such level is passed on a step $x<y\le x'$ of a run reaching $M$. For $j=y-x\ge1$, (1) and (4) give
$$
 s(t)\le s(y)+DK+a-j/2,\qquad
 w(y)\le w(t)e^{\lambda(DK+a)}e^{-\lambda j/2}.
$$
Sum the geometric series at each step, then sum over the clocks. This proves
$$
 M\ll_{b,q,\lambda} H+1+e^{\lambda a/\sigma}n . \tag{6}
$$
We may take just the run reaching $M$ because it starts at most at $H$. The cases $M\le1$ or $n=0$ are immediate. This already proves the required linear estimate for any fixed coefficient. We next refine it when the coefficient or the ratio $H/n$ is large.

### Arbitrary coefficient loss

Here is a useful version of (6) for unit stride and $b\ge3$. For every positive integer $m$ one has
$$
      M\le C_{b,m}\, b^{\lfloor a_+/m\rfloor}(H+n).
$$
Choose the auxiliary weight $z=2m/(2m+1)$. The first three digit weights sum to at least two, and $z^{-m}\le2$ by Bernoulli's inequality applied to $(1-1/(2m+1))^m$. In the charging argument above, raising the coefficient by $m$ multiplies the estimate on the charged mass by at most two. This costs at most one more digit in the comparison power. Absorb the initial overhead and the last incomplete group into $C_{b,m}$. The [full integer proof](../../lean/Classification/General/CoefficientGrowth.lean) uses [the good-level estimate](../../lean/Classification/General/GoodLevels.lean), [the charge for one jump](../../lean/Classification/General/JumpMass.lean) and [the unit-stride bound](../../lean/Classification/General/LinearComparison.lean).

In particular, for any later weight $0<r<1$, choose $m$ with $2br^m\le1$. For nonnegative $a$ this gives $2^{\lfloor a/m\rfloor}r^a M\le C_{b,m}(H+n)$. This suffices for the high-coefficient tail of [BernoulliLines](BernoulliLines.md). The proof does not require the sharper dependence on $a$ of (2).

## 2. Weights of intervals at a small parameter

Now take $a$ large and positive, $\lambda=1/a$. Constants in the remaining proof may depend only on $b,q$. In particular $1-\sigma=O_b(1/a)$ and $\sigma\ge1/2$ for large $a$. For any integer interval of length $T\ge1$ we have
$$
 \sum_{y\in I}w(y)\le(1+O_b(1/a))T^\sigma,\qquad
 \sum_{0\le y<T}w(y)\ge(1-O_b(1/a))T^\sigma . \tag{7}
$$
To verify this, use the maximal aligned blocks in the interval, at most $2b$ of each length $b^r$. Write $k=\lfloor\log_b T\rfloor$ and let $\delta_j=b^{r_j}/T$ be their relative lengths. Then
$$
 \sum_j\delta_j=1,\qquad
 \sum_j\delta_j^\sigma=1+O_b(1-\sigma).
$$
For the second claim apply the mean value theorem to each exponent. The sum of $\delta_j^{1/2}|\log\delta_j|$ is bounded by a fixed multiple of $\sum_{r=0}^k b^{-(k-r)/2}(k-r+1)$. Each block has weight at most $T^\sigma\delta_j^\sigma$. On $[0,T)$ its prefix has at most $k-r_j+1$ digits, so the additional factor in its weight is at least $1-D(k-r_j+1)/a$. The same convergent sum proves the lower bound.

For the $n$ clocks we claim
$$
 \sum_t w(t)\le n^\sigma(1+O_{b,q}(\log a/a)). \tag{8}
$$
For $n\le a^4$ this follows from $\sum_t w(t)\le n$. Otherwise use the interval $[t_{\min},t_{\min}+qn)$, divided at multiples of $B=b^{\lceil\log_b(aq)\rceil}$. The two partial ends contribute $O_{b,q}(a)$. On any complete block the clock weight is at most the prefix weight times $B/q+1$, whereas the full weight is the same prefix weight times $B^\sigma$. Their ratio is at most $q^{-1}(1+O_{b,q}(\log a/a))$. Apply (7) to the containing interval, using $q^{\sigma-1}\le1$. The partial ends fit the error since $n>a^4$.

## 3. Charging whole jumps

Replace $(y-x)/2$ in (4) by $(y-x)/a$ and take $K=\lceil C_b\log a\rceil$. The exceptional fraction in a full power interval is now bounded by $\sum_{k>K}aDk/L^k$, which is $O_b(1/a^2)$ for sufficiently large fixed $C_b$. The weight of exceptional levels in $[0,M+1)$ is consequently $O_b((M+1)^\sigma/a^2)$ by rounding up to a power.

For a jump of positive length $g=x'-x$, every good $x<y\le x'$ satisfies
$$
 w(y)\le w(t)\exp\left(\frac{a+DK-(1-1/a)g}{a}\right).
$$
Here we used the full $g$ in (1). Multiplying by $g$ and maximizing over $g\ge0$ gives an upper bound on the total good weight passed on this step of
$$
 \frac{a}{1-1/a}\,e^{DK/a}w(t)
 = (a+O_b(\log a))w(t). \tag{9}
$$
Apply (7) to $[0,M+1)$ and $[0,H+1)$, and (8)–(9) to the intervening good levels. After absorbing the exceptional mass,
$$
 (M+1)^\sigma\le
 (1+O_b(1/a))(H+1)^\sigma+(a+O_{b,q}(\log a))n^\sigma .
$$
We use integer floors $H$, rounding down if needed. On taking the power $1/\sigma$ use $(x+y)^{1/\sigma}\le 2^{1/\sigma-1}(x^{1/\sigma}+y^{1/\sigma})$ and $a^{1/\sigma}=a+O_b(\log a)$. This yields
$$
 M\le(1+O_b(1/a))H+(a+O_{b,q}(\log a))n .
$$
Together with (6), this proves (2) and the following bound for every coefficient and $n\ge1$:
$$
 M\le C_{b,q}H+n\big(a_++C_{b,q}\log(2+a_+)\big). \tag{10}
$$

## 4. Localizing the initial height

To put coefficient one on $H$, take $B$ to be the least power of $b$ at least $n$ and $P$ the least multiple of $B$ at least $H$. Thus $P-H<bn$ and
$$
 s(P)\le C_b\log(2+H/n).
$$
On a nonnegative excess $z=x-P$, (1) implies $z'\le F(z)+a+s(P)-s(t)$. A crossing from below injects at most $a_++O_b(\log(2+P))$, which would cost an extra multiple of $a_+$ in (10). To avoid that, start the excess comparison at zero **on the crossing step itself** with a correction for the digit sum below $P$.

More precisely, on the first step from $x<P$ to $x'\ge P$ we have
$$
 x'-P\le a+s(P)+D\lceil\log_b(2+P)\rceil-s(t).
$$
Use artificial initial value $H'=D\lceil\log_b(2+P)\rceil$ just before the step, at coefficient $a+s(P)$. The first output may be taken equal to $x'-P$ since $F(H')\ge H'$. If the final nonnegative portion begins at $P$ directly use initial value zero. Apply (10) on the portion containing the peak, counting at most $n$ steps. For this argument on a sublist in an arbitrary order, the sum in (8) is bounded by the sum on the original list. Formula (10) therefore still holds with the original $n$.

Since $\log(2+P)=O_b(n+\log(2+H/n))$, the initial correction fits the error in (3). The new positive part of the coefficient is at most $a_++s(P)$ and $\log(2+a_++s(P))\le\log(2+a_+)+s(P)$. Adding back $P$ proves (3). $\square$
