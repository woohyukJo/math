# Integer bounds for moving blocks and full-period means

**Scope.** This calculation supplies two inputs to [AllPeriods22](../rivers/AllPeriods22.md). Put $B=2^{22}$. For $B\le b<2B$ and every odd $m\mid b-1$ with $4Bm>b^2$, let $\ell=\operatorname{ord}_m(2)$ and $P=b/\ell$. The phase list is $\alpha_i=\{a2^i/m\}$ with any unit $a$ modulo $m$.

* At $P<56$ the displacement estimate uses the rotation of $1/2-z$ or a velocity bounded between its translates. First use [OrbitAverages](OrbitAverages.md) with the joint energy of the signed frequencies. Next try [signed clock shifts](../rivers/SignedClockShifts.md). For the remaining denominators use [CyclicBlocks, (7)](CyclicBlocks.md) with $\eta_2=.01522$, displacement allowance $1.004$ and $g_*/b>.48$.
* At $56\le P<1200$ the full mean of $F_i(z)=\alpha_i-\lfloor z+\alpha_i\rfloor$ differs from $1/2-z$ by less than the last column of (3) below.

Run [the checker](verify_phase_blocks.py) from this directory with `python -B verify_phase_blocks.py --grid --jobs 12`.

The default long-period scan applies [the Poisson integral bound](poisson_bound.h) before generating any phase lists. Use `--counts` to count both subsets without evaluating the remaining paths, or `--grid --all-orbits` for the original full scan.
The C11 compiler builds temporary executables. Reducing the number of workers does not change the results. With only `--means` the checker runs the second scan. With only `--audit` it compares the first scan's arithmetic with sorted lists, recomputes eight path estimates in Python and tests the interval argument on small arrays. With no option it verifies the weights and scalar estimates.

## 1. Coverage

Write $b=fm+1$. The strict condition on $m$ implies $f\in\{1,2,3\}$. Split $[B,2B)$ into 128 equal intervals for Section 2, and 32 for Section 3. On a part $[u,v)$, for each $f$ take every odd integer in
$$
        \left[\left\lceil\frac{u-1}f\right\rceil,
                         \left\lfloor\frac{v-2}f\right\rfloor\right].
$$
Apply the strict test and the respective period tests. The order and the doubling orbit identifier in [phase_orbits.h](phase_orbits.h) are computed as in [PhaseGrid, Section 1](PhaseGrid.md), including the proof by projection to the odd prime powers. In particular the procedure uses factorization of the modulus and modular powering.

There are $t=\varphi(m)/\ell$ unit orbits. In Section 2 first use [OrbitAverages, (7)](OrbitAverages.md), with its cofactor $d=f$ here. When it does not suffice, try (7) of SignedClockShifts using the same spectral bounds. For every pair accepted by the integer test all orbits are covered. Otherwise take new representatives in increasing order of positive odd units until $t$ different identifiers are accounted for. Every orbit has an odd representative, by repeated division by two on even representatives. Its reflection is the same orbit exactly when $\ell$ is even and $2^{\ell/2}\equiv-1\bmod m$. Otherwise insert both identifiers and apply the estimate to the pair by reflection. The program checks distinctness before insertion. Here $t<56$.

## 2. Long periods

Use $H=4.57$ and the notation of CyclicBlocks. All bounds are for **any** initial rotation. A sufficient test is
$$
       \Delta\le .0152,\qquad U\le.003,\qquad
                   r+2.02 U_0\le .0199 .                           \tag{1}
$$
The first two tests give the claimed displacement by $53/B<.00002$ and $.003+21/B<.004$. The last is for the one-state estimate (8). There $U_0\le .0199/2.02$, $L\le16384$, $E_0\le U_0+36/b$ and
$$
 \frac{B}{B-1}+\frac1{1-E_0}<2.02,\qquad
   .0199+\frac{36/B}{1-E_0}+J(16384/(B-1))<.02 .
$$
Thus $g_*/b>.48$.

**First calculation.** In [phase_blocks.c](phase_blocks.c) choose $t'=\lfloor\ell/6200+1/2\rfloor$ blocks with lengths differing by at most one, the longer ones first. Here $\ell>B/56$, so $1\le t'\le4096$ and $L<16384$. Apply the one-state test. In each block use (6) of CyclicBlocks with $K=1024$, maximizing the two signs independently.

For speed the program extracts 16 successive bin indices from one integer product. At residue $x$ put $v=x\lfloor 2^{63}/m\rfloor$. Then $v/2^{63}$ is below $x/m$ by less than $m/2^{63}$. For $0\le i<16$ the error after multiplication by $2^i$ is below $2^{-25}$. The integer part after 16 doublings is exact: the error is less than $2^{-24}<1/m$ and a unit fraction with this denominator is at least $1/m$ from an integer. For the same reason all earlier integer parts and leading bits are exact. The 32-bit unsigned subtraction for the next residue is the correct residue since the exact result is in $[0,m)$. The remaining inputs in the block use one multiplication per phase.

Consequently a fraction placed in bin $j$ belongs to $[j/K,(j+1)/K+2^{-25}]$. The mean in (1) of CyclicBlocks uses the identity
$$
       \sum_{i\in I}\alpha_i=
             \#\{\alpha_i\ge1/2:i\in I\}+(x_{\rm end}-x_{\rm start})/m .
$$
For the positive supremum in that formula use the count through the representative's bin and the lower endpoint. For the negative supremum use the count before the bin and the enlarged upper endpoint. This gives the two maxima from the histogram, valid even if a point close to a boundary is placed in the preceding bin. In units $R=2^{20}$ the additive allowance for a block of length $s$ is $1+\lceil s/32\rceil$, covering truncation of the endpoint correction and $s2^{-25}$.

Round the total for each sign divided by $\ell$ upwards to units $1/R$ for its own rate. Compute the span in (4) of CyclicBlocks in the same units. Take $L$ equal to the largest block length and round $M=HL/(2b)$ upwards. Form $U,U_0$ by upward rounding and test (1) in millionths. For comparison the following counts include every eligible radix and denominator pair in the original run, before the analytic test.
$$
\begin{array}{r|r|r|r|r|r}
 f&\text{pairs}&\text{orbits}&\text{representatives}&
                 \text{phases visited}&\text{refinements}\\\hline
 1&1\,436\,555&15\,625\,117&9\,054\,251&4\,861\,814\,343\,036&1\,358\\
 2&619\,498&4\,277\,815&2\,565\,613&1\,088\,868\,311\,635&315\\
 3&125\,190&678\,109&412\,725&117\,054\,218\,214&102
\end{array}
$$

The joint estimate applies directly to 1,178,924 pairs. Signed clock shifts cover a further 762,730 pairs without reading their phase order. Together the two estimates handle 18,030,484 cycles or 10,376,215 representatives. The remaining 239,589 pairs give 1,656,374 representatives with 586,838,238,119 phase visits in the first pass. Thus 5,480,898,634,766 visits, or 90.33 percent of the original 6,067,736,872,885, are omitted. The auxiliary arithmetic uses signed spatial frequencies through 119 and at most 129 points on a circle per pair.

**Refinement.** For the 18 representatives still failing at least one test (17 for $f=1$ and one for $f=2$), [phase_paths.c](phase_paths.c) uses target length 1640 in place of 6200. With the same $K$, use the actual transitions between the cells of (6) of CyclicBlocks and its two separate recurrences. The phase bins are now exact. The common denominator of cell charges is $2Km$. Round the rate of each sign up in these units before taking the span. The code rounds the largest rate and $M$ upwards to units $1/R$. In the numerator of $U$ it rounds $E+d$ and $LM$ up to integers separately and uses $\lfloor L/2\rfloor+1$ for $L/2$. The largest resulting $\Delta$ and $U$ are bounded by $.010413$ and $.000562$, respectively.

The 18 remaining refinements all pass the fast test. In the original calculation with `--all-orbits`, the last test in (1) needs a replacement on 24 of the 1,775 refinements. The original maxima for the two previous bounds are $.011126$ and $.000562$. For each fixed cell sum its bounds over the blocks without changing the cell, then maximize over cells and signs. After division by $\ell$ the resulting full-mean errors are at most $.001090$. In all 24 cases $P\ge30$. Apply [RewardShift, (2)](RewardShift.md) with $\lambda\ge .5-.0011$, $X=\ell/4$ and $J(\ell/(b-1))\le J(b/(30(b-1)))$. The total loss below $1/2$ is less than $.02$.

## 3. A smaller sum for symmetric frequencies

For $56\le P<1200$ we can use all unit orbits together. Let $N=32$ and take the degree-31 polynomial with coefficients $c_k$ of [WeightedBand, Section 1](WeightedBand.md), whose interpolation argument works at this $N$. Put
$$
 T(k)=\ell^{-1}\sum_i\exp(2\pi\mathrm i k\alpha_i),\qquad
            W_j=\sum_{h\ge0:\ 2^hj<N}|c_{2^hj}|
                    \quad(1\le j<N,\ j\text{ odd}).
$$
Here $T(2k)=T(k)$. For $-j$ take the same weight. The lower and upper polynomials give a constant error $1/(2N)$ plus the absolute value of the corresponding oscillatory mean.

If $j,-j$ are in the same doubling orbit modulo $m$, then $T(j)$ is real. In that case the two signs together contribute at most $|T(j)|$ times
$$
   \sup_{x\in\mathbb R}\left|
          2\operatorname{Re}\sum_{h:\ 2^hj<N} c_{2^hj}
                                        \exp(2\pi\mathrm i\,2^h x)\right|.
$$
The upper bounds for this last expression at $j=1,3,5$ are $.422,.134,.086$. The checker uses a mesh of spacing $1/512$, adding the second derivative bound $\sum_h(2\pi 2^h)^2\,2|c_{2^hj}|$ divided by $8\cdot512^2$ for linear interpolation. Sines and cosines in the coefficients and mesh values use the Taylor series through orders 23 and 22 on the first quadrant with rational argument from $\pi\in(3.14159,3.14160)$. The bound $.0000051$ covers the error in each, including argument rounding and truncation. For these real pairs replace each of the two $W_j$ by half its displayed upper bound. Denote all resulting signed weights by $w_j$.

Group signed odd $j$ by doubling orbits $C$ as in [PhaseEnergy, (1)](PhaseEnergy.md). With $g=(j,m)$ and $r_C=\ell/\operatorname{ord}_{m/g}(2)$, the full-mean error is at most
$$
          \frac1{64}+\frac{\sqrt m}{\ell}
                \left(\sum_C r_C\left(\sum_{j\in C}w_j\right)^2
                \right)^{1/2}.                                      \tag{2}
$$
Indeed the unscaled Parseval norm in that proof is $m/\ell$, and the orbit lengths are $\ell/r_C$. No subtraction of a uniform transform is used here. The same error works for the minimum of the reflected fractional part. The real-pair test is taken at the projected modulus $m/g$.

The [integer calculation](phase_means.c) rounds the weights up in units $2^{-16}$. It multiplies the integer squared norm by $m$ before taking the upper square root by bisection. After division by $2^{16}\ell$ the reported bounds include $1/64$, rounded upwards in millionths.
$$
\begin{array}{r|r|r|r}
 P&\text{pairs}&10^6\text{ times largest bound}&
                      \text{ceiling used}\\\hline
 [56,80)&180193&42185&.043\\
 [80,160)&304104&63999&.065\\
 [160,240)&141496&81785&.083\\
 [240,320)&92500&106530&.108\\
 [320,400)&63729&128216&.130\\
 [400,600)&95649&168705&.180\\
 [600,900)&79145&241528&.245\\
 [900,1200)&47683&325368&.327
\end{array}                                                         \tag{3}
$$

**Integer ranges.** The maximum modulus is below $2^{23}$. Mixed-radix orbit identifiers are below the modulus and the orders in the least common multiples divide the group orders. The unsigned product $v$ is below $2^{63}$. Histogram counts multiplied by $K$ are below $2^{25}$ in Section 2. With scale $R$ the absolute block bounds are at most $2Rn_j$, hence totals are below $2^{45}$. The first calculation takes its rate and fixed term before multiplying by a million. In the refinement each signed cell charge has magnitude at most $2n_j$ in real units, so all cumulative values in scale $2Km$ have magnitude below $2^{58}$. Rates before multiplication by $R$ are at most $4Km+1$. The span and peak are divided by $2Km$ before multiplication by $R$. All these quantities fit signed 64-bit arithmetic. In Section 3 the sum of integer weights is below $2\cdot2^{16}$ and $r_C\le31$, so the number under the radical is below $31(2\cdot2^{16})^2\,2^{23}<2^{63}$. The squares in the bisection fit unsigned 64 bits. $\square$
