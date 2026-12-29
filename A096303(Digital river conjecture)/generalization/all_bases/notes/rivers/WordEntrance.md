# From two finite words to a meeting test

**Status.** Fixed-base criterion and reproducible finite split for $257\le b<65536$. The argument over arbitrary orders uses [RowBarriers](RowBarriers.md). A case left by the split requires a further certificate. The program does not search for common values along the physical rivers.

Take a nonzero doubling cycle of length $\ell$ on the negative stable lift modulo $D=b-1$. Write $d_i$ for its representatives in doubling order, $\alpha_i=d_i/D$, and $L$ for the largest representative below $D/2$. Put $G$ equal to the part of $\ell$ supported on the primes of $b$. The rotation orbits are the classes of indices modulo $G$. Use $c_i$ and $g_i$ for the first coefficient with a nonlinearly bounded peak and the first coefficient of speed $b$ on a rotation orbit, respectively, in the terminology of [ExactFloor](../comparison/ExactFloor.md) and [FastLines](../comparison/FastLines.md).

## 1. The speed estimate

The common upper bound is $g_i\le L+3$ by [AdjacentFast, Section 1](../comparison/AdjacentFast.md) and FastLines. We take the maximum of the lower bound six in [RadixBand, Section 4](RadixBand.md) and the successful bounds below. They apply separately on every rotation orbit. Denote the resulting integer by $g$.

For $X\ge0$ and $z\le1/2$ form
$$
 \mu=z-X/D,\quad m=\lceil X\rceil+1,\quad A=m+3+\lceil\log_2(m+1)\rceil,
 \qquad E=A/b+4(A+1)/b^2.
$$
Use a bound only if $0<\mu$, $E<1/2$ and the right side is positive in
$$
                          g_i/b>\mu-E/(1-E).                        \tag{1}
$$
The base-two logarithm gives an upper bound for the natural logarithm in [FastMoment, Section 4](../comparison/FastMoment.md). The comparison there applies to the larger values of $\mu$ by [DriftPenalty](../comparison/DriftPenalty.md).

**Whole period.** When $3\ell\le D$ we may use
$$
 X\ge\ell/4,\qquad z\le\lambda-\ell^2/(6D(D-\ell)),\qquad
                 \lambda=\min_y\operatorname{avg}_i\{y-\alpha_i\}.
$$
Indeed the complementary-interval bound of [RewardShift, Section 1](../comparison/RewardShift.md) gives the required incomplete-period inequality, and its bound on $J(\ell/D)$ gives (1). For the sorted phases $\beta_1<\cdots<\beta_\ell$, if $w$ representatives exceed $D/2$, then
$$
             \lambda=\min_j(\beta_j+1-j/\ell)-w/\ell .
$$
This follows by testing the jumps, using $\sum\alpha_i=w$ from the doubling recurrence.

**Moving estimate.** A second choice uses the upper signed estimate in [DirectionalGrid, Section 1](../comparison/DirectionalGrid.md), with the affine field $1/2-z$. Evaluate its integer formula at the auxiliary scale $v=\lfloor18b/7\rfloor$, leaving the phase fractions unchanged. The relevant inequality is the discrete one in [PathBounds, (1)](../comparison/PathBounds.md). Since $1.39/D<1.4/b\le3.6/v$, it holds for the translates needed there. More explicitly, for the positive score use the first component of the affine result of [directed_paths.h](../comparison/directed_paths.h). Let $F,U$ be its fee and fixed term in real units. Set
$$
                         z=1/2-(F-U),\qquad X\ge vU .
$$
Indeed the fee is the sum of the rate and the already rounded fixed term, so $F-U$ bounds the rate. Only the additive error is rescaled from time to steps. No divisibility of $v-1$ by a phase denominator is needed. The sample fractions have odd reduced denominator $>1$ and no binary bin boundary meets one of them.

For clarity, the small error cutoffs in PathBounds for passage between digit levels are unnecessary here. Suppose a shortest graph path has reward above $X$ in its Section 2 with our $\mu$. The two elementary edge bounds there use only $0<\mu\le1/2$. Hence the majorant of the lifted translates has increments at most $1.39/D$ and differs from the translates by at most $X/D$. The discrete upper estimate gives $\sum(1-w_i/b)\ge n\mu-X$ for its $n$ inputs with units digits $w_i$, contradicting the excess reward. This yields exactly the potential bound in RewardShift with $\lceil X\rceil+1$. Applying the mass estimate with $E$ gives (1).

The program uses integer millionths, rounding $z$ down, $X/b$, $X/D$, $E$ and $E/(1-E)$ up. The last step in (1) gives $1+\lfloor b(\mu-E/(1-E))\rfloor$ by strictness. Both tests allow common lower bounds on all the rotation orbits.

## 2. Shortening the run and choosing the weight

On each rotation orbit $i$ start with the integer interval $[g,L+2]$. For each representative $x$ on it, intersect with
$$
 \begin{cases}
       [x,\infty)&2x\le D+3,\\
       (-\infty,2x-D+1]&2x>D+3 .
 \end{cases}
$$
These are necessary for the failed tests in [CircularReturns, (1)](CircularReturns.md), since the number $\gamma_i$ assigned to that orbit is its speed coefficient. In the first case $2x-D+1\le4<g$. In the other case $x>L+2$ by $L\le(D-1)/2$ and integrality. For a proposed string, start at the least allowed value and take at each successive orbit the greater of its lower endpoint and the last choice minus one. Stop at a violation of the upper endpoint. This gives the least possible values and therefore tests a necessary condition on every string.

Take $N$ to be the minimum of $G$, 49 and one more than the longest surviving string, checking up to $\min(49,G)$ from each orbit. A run of $N$ failed tests is impossible. If a full circle is needed use CircularReturns, including the additional requirements on the preceding phases and at the closing edge. At the cutoff 49 use [CompactEntrance, Section 1](CompactEntrance.md). Both results also apply if every interval survives the shorter tests.

Suppose the two words of RowBarriers pass with the parameters of its (2). Put
$$
          c_-=2-d_+,\qquad C=1-d_-,\qquad \Delta=C-c_- .
$$
Its theorem supplies the common early exit and $c_-\le c_i\le C$. Require $C\le\lceil b/3\rceil$ and $c_-+D-1=b-d_+\ge\lceil b/2\rceil+8$. For a positive integer $n$, require
$$
                       n\log(1+n)\le g-C .                           \tag{2}
$$

**Criterion.** Either of the following rows suffices for meeting on the given label at every fixed nonnegative drift.
$$
\begin{array}{c|c|c|c}
 &\text{size of }n&\text{speed gap}&\text{width}\\\hline
 1&5\le n\le b/7& L+3-c_-\le .60b&
                     \Delta+N+1\le .692n-1\\
 2&q\le n\le b/15& L+3-c_-\le \beta b&
                     \Delta+N+3\le \sigma n
\end{array}                                                         \tag{3}
$$
Here $\beta=.60$ below 10000 and $.68$ otherwise, and $(q,\sigma)$ may be any one row of CompactEntrance.

For row 1 use $r=e^{-1/n}$ and $U=\Delta+N+1$. The digit mass $L_r$ is at most $1+n$ by the integral test, so (2) gives $L_r r^{g-C}\le1$. Also $U+\Delta+4\le b$, and
$$
 r^{-U}+r^{b-\Delta}\le e^{.692-1/n}(1+e^{-7})
              <2e^{-1/n}\le 1+r^2 .
$$
The strict inequality uses $\log 2>.6931$ and $e^7>1000$. This proves (3) of RadixBand, which would force the excluded run of $N$ tests. For row 2 use CompactEntrance with $\lambda_0=1/n$. Its argument uses only $N\le49$ and exclusion of the run. All upper bounds on widths remain valid with $c_-$ replaced by the actual minimum of $c_i$. This proves the criterion.

In the code, (2) uses an upper bound for the integral of $1/x$ from 1 to $1+n$. Divide each unit interval starting at $1,\ldots,31$ into 100 equal subintervals, and take single intervals thereafter. Use the trapezoidal rule, rounding each half contribution up to units of $10^{-10}$. Convexity gives the required direction. The resulting upper bound multiplied by $n$ is rounded up to an integer. It is nondecreasing in $n$. For each choice of $d_-$ the function that computes the largest allowed $d_+$ first takes the largest $n\le b/7$ passing this stronger inequality, then tries row 1 and all applicable instances of row 2, clamping $n$ to $\lfloor b/15\rfloor$ for the latter. Each width inequality is easier at larger $n$ with the same row indices. The routine returns at most $d_-$ if it finds no admissible price difference.

## 3. Computation

[The C program](row_scan.c) and [driver](verify_row_scan.py) use [row_tests.h](row_tests.h). Run the driver with no arguments for the scalar checks and inventory. With `--grid --jobs 14` it compiles the program and performs the split. One may use `--band 8 11 12 13 14 15` or a subset thereof. Band 8 groups $257\le b<2048$, and band $i\ge11$ takes $2^i\le b<2^{i+1}$. An optional output directory after `--out` saves the individual parts.

1. For each radix let $k$ be the largest power of two dividing $D$. Starting at the first unmarked positive multiple of $k$ below $D$, follow doubling until it returns. These are precisely the nonzero stable cycles. The driver also counts the cycles by adding $\varphi(m)/\operatorname{ord}_m(2)$ for each odd divisor $m>1$ of $D$. It checks the totals by subdivision of each band. The zero label is covered by [AlignedZero](../../../zero_cycle/notes/AlignedZero.md) and for $b\ge2048$ the cycles of length at most ten by [ShortPeriodBand](ShortPeriodBand.md).
2. Compute $g,N$ as above. For the binary bins in the speed test the default number of bits is 5 below 1024, then 6, 7 and 8 from 1024, 4096 and 16384, respectively. A successful whole-period test giving $10g\ge4b$ suffices without the moving estimate.
3. The proposed costs use numerical approximations of the first sign endpoint and width in [RotationIteration](../comparison/RotationIteration.md). These estimates only choose inputs for integer tests. For each candidate the program requires (2)–(3) of this note in the form of the allowed upper cost. It checks (2) of RowBarriers and the two finite words. The same sample budget is used on the two sides of this first pass. The recorded trial numbers identify which proposal passed. If none pass, the radix, least phase and period are reported for separate treatment.
4. The first six counts for each part give the number left, the three successful trial counts, the number of radices and the number omitted by ShortPeriodBand. The remaining five record map lookups, attempted upper and lower samples, and upper and lower samples in successful trials. Only the first six are needed for the inventory. No rounding of a trajectory by floating point occurs.

All primary inputs have $b<2^{16}$. Products involving heights and the scale $10^6$ are evaluated in 64 bits. In particular $\ell D\cdot10^6<2^{52}$, and the largest logarithm numerator is below $10^{15}$. The score bounds use only affine scores on at most 1024 bins and at most $65535$ phases, with auxiliary scale below $2^{18}$, as in [DirectionalGrid](../comparison/DirectionalGrid.md). The auxiliary scale is always large enough for at least one step in a block at the selected bit counts. The word arithmetic is described in RowBarriers, Section 6.
