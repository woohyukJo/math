# Joint frequency estimates up to the first interval without denominators

**Status.** Hand argument with fixed integer and rational checks for the last part of [BandScan](BandScan.md). In $2^{22}\le b<2^{23}$ this calculation treats the remaining 106,848 pairs of a radix and a reduced denominator. No ordered list of phases is generated. An arithmetic identifier of a doubling orbit suffices at each of the 119 positive spatial frequencies and their negatives.

For this calculation alone, including the initial denominator tests, run

```text
python -B verify_interval_band.py --upper --jobs 10
```

## 1. The comparison

Use the notation of [BandEntrance](../rivers/BandEntrance.md) with $B=2^{22}$, $b=fm+1$, $\ell=\operatorname{ord}_m(2)$, $P=b/\ell$, $p=\lfloor P\rfloor$, $E=\sqrt b$. A pair reaches this test only after the phase-independent comparisons of BandScan. The [first program](ordered_scan.c) verifies
$$
          5\le p\le35,\qquad 1\le f\le6 .
$$
Use the first velocity of [LongPeriods](LongPeriods.md), with the following changes.

* In Section 4 take $B_k=(A_k-tD_k)_+$ with $t=k/120$.
* In Section 3 use the simultaneous squared norm of [PhaseEnergy, (1)](PhaseEnergy.md) on this particular modulus, keeping the factor $1/\sqrt f$. Use the same four kernels, the two primitives and the same tails as in LongPeriods, at the scales listed in Section 2 below. The tail condition $680-4.65k>2.8\sqrt k$ holds through $k=119$. The gain $1/\sqrt f$ is needed only in the finite sums and the bounds for the mean.
* With the computed ceiling $K$, use the price $\eta_s$ of (2) in LongPeriods directly. Take $F=R\widetilde f$ and $x=0$. We do not use clock matching in this step.

In detail, for each signed spatial frequency $k$ in the list let $C$ denote its doubling orbit modulo $m$, and let $r_C=\ell/\operatorname{ord}_{m/(m,k)}(2)$. With the Fourier coefficients in LongPeriods, for each $v>0$ and nonnegative list $a$ we have
$$
 E\sum_k a_k|T_v(k)|
       \le\frac P{\sqrt f}\left(\sum_{C:r_C\mid v}
                  r_C\left(\sum_{k\in C}a_k\right)^2\right)^{1/2}.  \tag{1}
$$
Indeed use additive Parseval on all residues as in PhaseEnergy with $m<b/f$. Thus a single estimate includes all choices of initial numerator. Reflecting the signed indices does not change the bound.

For a list $v_k$ on positive spatial indices write
$$
 M(v)^2=\sum_C r_C\left(\sum_{k\in C}v_{|k|}\right)^2,\qquad
 M_2(v)^2=\max_C r_C\sum_{k\in C}v_{|k|}^2 ,
$$
with the sums over the signed list. Put $t_0=\varphi(m)/\ell$, $\sigma_0=\sqrt{1-1/t_0}$. In the first four inequalities of (9) of LongPeriods, the respective contributions after subtracting the uniform transform on units are bounded also by
$$
  \frac{P\sigma_0}{E\sqrt f}\,
   \left(M(B_k/(2\pi k)),\ M(B_k),\ M_2(B_k),\ E M(h_k/2)\right).
                                                                    \tag{2}
$$
Here $h_k$ is the paired weight for the error in the mean in that note. This is the zero-frequency estimate in PhaseEnergy, Section 2. The third entry uses Parseval in space with squared coefficients, which gives the maximum over the individual orbit weights. Take the smaller of the two bounds on each of the four contributions. Add the term on units as before. The bound for the primitive of the mean error is unchanged.

### A single test on several pairs

Take a collection with common $p$. Write $b_0,b_1$ for its extreme bases and use the largest $N$ from Section 1 of BandEntrance among its members. Take upper bounds throughout the collection using $P\le p+1$, $E\ge\lfloor\sqrt{b_0}\rfloor$. The maxima over the pairs in (1) are taken **after summing over the time frequencies** at a given slope cell and multiplier. In (2) maximize the four norms divided by $\sqrt f$ and $t_0$ separately. Denote the resulting uniform bounds of (9) of LongPeriods by $d,d_s,\epsilon,U,V$. The checks give
$$
              d<.018,\qquad d_s<1,\qquad
            7/(24\cdot680)+K/\sqrt{b_0}+260/b_0<.014 .              \tag{3}
$$
Thus all the geometry, motion and displacement checks in LongPeriods hold with the same constants. In particular the $1.031$ displacement allowance is sufficient. For spatial feedback the two rate inequalities are tested at $b_0$.

Use the speed argument of Section 2 of LongPeriods at $h=1/262$, $u=1/1024$, $t_0'=1/4096$, replacing $B,2896$ there by $b_0,\lfloor\sqrt{b_0}\rfloor$. Decrease the bound $M$ for the original field to the minimum of that value and
$$
                         d+1/240+U/\sqrt{b_0}.
$$
The latter follows from the two shifted one-sided polynomial estimates by comparison to the affine field. This gives $g_*/b>1/2-\beta$ with $\beta<.05$.

For $b=b_0,b_1$ use
$$
 \begin{aligned}
   \eta&=1/240+7/(24\cdot680)+(K+5.5)/\sqrt b+570/b,\\
   W&=2\eta+(1310+N+100)/b,\\
   G&=.5163-d-\beta-\eta-(163+737+1310+120)/b .
 \end{aligned}
$$
The launch counts $(163,737,1310)$ are (9) of BandEntrance for $k=3$ at exponent 22. This is the computation in Section 2 of LongPeriods with the sign error $d$, no location shift, and the stated launch counts. All size conditions there still apply. In particular $.0163-.018-(163+737+1310+52)/B>-.005$, $2.75\sqrt{B}>1400$ and the two shifts stay below $.003,.001$ respectively.

Use the third weight in (2) of BandEntrance, $q=139264$, $\sigma=.970$. With $n=\max(q,b(W+t)/\sigma)$ test
$$
        17n\le b,\quad \log(1+n)<12.92,\qquad
        (n/b)\log(1+n)<G+(52/3)t
                       \qquad(t=0,.0036).                           \tag{4}
$$
For the size tests $n/b$ decreases and $n$ increases with $b$. For the last test the same convexity in $t$ and $\log b$ as in [MiddleDepth, Section 3](../rivers/MiddleDepth.md) applies. Thus (4) suffices throughout each collection. This proves the required entrance criterion for all the pairs in it.

## 2. Calculation

The [driver](verify_joint_band.py) takes the triples $(m,b,\ell)$ emitted by the first program. The [joint calculation](joint_band.c) checks $b$, divisibility and the band by recomputing $\ell$ from the prime-power orders. It groups the signed frequencies by the [orbit identifier](phase_orbits.h) proved in [PhaseGrid](PhaseGrid.md) and checks $2\le t_0<40$ on this input. For $5\le p<8$ split the collection at the multiples of $2^{18}$ in $b$. For $8\le p\le35$ use the entire band. Within each collection compute the maxima separately by $f$ before applying the factors $1/\sqrt f$. Only the following resolutions and scales are used.

| $p$ | Period mesh denominator | Slope mesh denominator | Multiplier scales |
|---|---:|---:|---|
| $5,6,7$ | 64 | 128 | $1.75,2.20,2.50$ |
| $8$ through $13$ | 32 | 48 | $1.85,2.35$ |
| $14$ through $35$ | 16 | 16 | $1.85,2.20$ |

Use the [shared kernels](phase_kernels.h) with the endpoint subtraction of [TemporalPrimitive](TemporalPrimitive.md). The operation order and integer roundings for the spatial weights, slope enclosures and tails are those of LongPeriods, Section 6. In the finite time sum use the sum of squares and the integer square root from PhaseGrid, rounded up separately at each frequency, in (1). The same header forms the four static norms in units of $2^{-19}$ from upward rounded weights. The [shared motion tests](verify_long_periods.py) keep the slope mesh in the table, including the enlargement by $1+1/(Lp)$ at period mesh denominator $L$. They test all the cost cells of length $.05$ using the same [directed and mixed motion bounds](verify_phase_energy.py).

There are at most $\lceil680/5\rceil=136$ time columns. The raw detuning product is bounded by $1300\cdot128^2\cdot300000^2<2^{63}$. For the squared sums use at most 119 times the square of the entire column. That square is below $(2^{28})^2$ in the kernel calculation and $(238\cdot550000)^2$ for each static norm. The products fit below $2^{62}$. Summing the upward integer roots and restoring the period factor costs less than $136\cdot41\cdot2^{31}<2^{44}$ by the root bound alone. More precisely $n(a+1)/L<765$ for $n=\lceil680L/a\rceil$ at the lower mesh index $a$. Thus the result is below $2^{42}$ before multiplication by one million. The code checks this and the final conversion to 32 bits. The rational driver checks (3) and (4) separately from these integer bounds.

The 106,848 pairs give 45 nonempty comparisons. The maximum charge $K$ is $25.004797$, the largest $d$ is $.01698$ and the largest $d_s$ is $.9266$. The smallest margin in the last inequality of (4) exceeds $.005237$, on the collection at $p=5$ with $4\,200\,612\le b\le4\,328\,186$. Thus the upper interval needs no ordered phase comparison. $\square$
