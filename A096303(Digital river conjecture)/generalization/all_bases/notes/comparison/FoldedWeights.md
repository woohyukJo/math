# Removing the divisor factor from the time average

**Status.** Analytic bounds with rational checks. Frequencies that share a divisor with the denominator have shorter periods. Computing the time average on those shorter periods saves a factor in the error.

Let $2^{64}\le b<2^{80}$ and use a nonzero stable doubling cycle with phase fractions $\alpha_i=\{a2^i/m\}$ in lowest terms and period $\ell$. Here $m$ is the reduced denominator. Put $P=b/\ell$ and
$$
     f_0(z)=\operatorname{avg}_i(\alpha_i-\lfloor z+\alpha_i\rfloor),
          \quad \lambda=1-\sup_z\operatorname{avg}_i\{z+\alpha_i\},
          \qquad \omega=\lambda+\Lambda
$$
for the actual distribution of the cycle, including in the case of a long period.

## 1. A time kernel of arbitrary length

For $L\ge1$ an integer let $w_j=(L-|j|)_+/L^2$ as in [TriangularClock](TriangularClock.md). Its Fourier multipliers on any period $n$ are nonnegative. The sum over **nonzero** frequencies is at most $n/L$, also for $n<L$. Indeed the sum including the zero frequency is $n$ times the probability that two independent uniform integers in $[0,L)$ have the same residue modulo $n$. Subtracting one gives
$$
                       v(n-v)/L^2,\qquad v=L\bmod n .
$$

For $s=2^{-15}$ smooth the fractional part by averaging over an argument interval of length $s$ to either side. The sum of absolute values of its nonconstant Fourier coefficients is below four. Use the bound
$$
      \frac1{\pi}\sum_{k\ge1}\frac1k\min\left(1,\frac1{\pi k s}\right)
                       \le\frac{1+\log(1/s)+1/\pi}{\pi}<4 .
$$
At positive or negative integer frequency $k$ use the period $n$ modulo $m'=m/\gcd(k,m)$ of the exponential $\exp(2\pi\mathrm i k\alpha_i)$. A constant exponential costs nothing after centering. For each other one, the normalized time coefficients are bounded by $\sqrt{m'}/n$, by [MovingArgument, (3)](MovingArgument.md) at the reduced denominator with a coprime multiplier. The weighted difference from its full mean therefore has magnitude at most $\sqrt{m'}/L\le\sqrt b/L$. The full mean at period $n$ equals the full mean at period $\ell$.

For $F_i(z)=\sum_j w_j(\alpha_{i+j}-\lfloor z+\alpha_{i+j}\rfloor)$, one-sided smoothing and monotonicity now give
$$
            f_0(z+s)-A\le F_i(z)\le f_0(z-s)+A,\qquad
                             A=4\sqrt b/L .                         \tag{1}
$$
Here $\alpha-\lfloor z+\alpha\rfloor=\{z+\alpha\}-z$. The integral of the linear term is the same in the smoothed finite and complete averages.

## 2. Cost of replacing the average

An open interval on the circle of length $2w$, $0<w<1/2$, has full-cycle mass at least
$$
                         w-\Delta,\qquad
           \Delta=10 b^{1/2+1/40}/\ell .                            \tag{2}
$$
Use the tent function $(1-\|x-x_0\|/w)_+$ centered in the interval. Its Fourier coefficients have absolute values $w(\sin(\pi k w)/(\pi k w))^2$, with value $w$ at zero, by convolving two shorter intervals. For any $d\ge1$ the sum of these weights over **nonzero** multiples of $d$ is
$$
          \frac{\{dw\}(1-\{dw\})}{d^2 w}\le\frac1d .
$$
This follows by averaging the centered-at-zero tent over the grid of denominator $d$, subtracting its mean and summing the finite arithmetic progression. Expand $\sqrt{\gcd(k,m)}$ over divisors as in [FrequencyWeights, (4)](FrequencyWeights.md). By the complete sum bound, the loss of tent mass is at most $\sqrt m/\ell$ times the divisor sum in that formula, proving (2). Using an open interval permits either convention at an endpoint of a floor.

When $w=A+\Delta<1/2$, (1)–(2) give
$$
                f_0(z+s+2w)\le F_i(z)\le f_0(z-s-2w) .             \tag{3}
$$
Indeed the difference of $f_0$ across an interval dominates its open mass in the direction of decrease. We have thus paid for the time discrepancy by a horizontal shift. No vertical error proportional to the number of time periods remains.

## 3. The unwrapped first digit

Use the domain and notation of [TriangularClock, Section 2](TriangularClock.md), with $N=5\cdot2^{34}$. In particular $Z(v)=v+a-X(v)$ uses unwrapped time, $X$ has speed bounded by 11, and $|a|\le15$. For $P\ge20000$ use the complete-cycle calculation there with the following allowances, for argument shift and displacement respectively:
$$
       e=12/P+(32N+12)/b,\qquad E=1/(4P)+(24N+110)/b.              \tag{4}
$$
This simply retains the actual normalized period length $1/P$ in that calculation.

For $P<20000$ use $L=\lfloor b/2^{16}\rfloor$ and (3). In this case the allowances are
$$
 \begin{split}
      e&=(32N+12)/b+12L/b+s+2(A+\Delta),\\
      E&=(24N+110)/b+L/(3b)+12(L/b)^2 .                            \tag{5}
 \end{split}
$$
We give details of the last error to account for shifts crossing the endpoints of the requested time interval. As in TriangularClock, take $z_i=Z(i/b)\pm32N/b$ on the consecutive list of whole steps, and extend constantly at both ends. The signs handle the rounding in the count formula there. For the lower side,
$$
 \sum_j w_j\{z_{i+j}+\alpha_{i+j}\}
        \ge F_i(z_i^+)+\sum_j w_j z_{i+j},
              \qquad z_i^+=\max_{|j|<L} z_{i+j}.
$$
This is the monotonicity of the floor. The other side uses the minimum. Now $|z_i^\pm-z_i|\le12L/b$, and (3) applies. On summing over the list and undoing the weights on the left, the error is at most $L/3$ in count units. On the right, replacing the weighted $z$ sum by the unweighted sum costs at most $12L^2/b$ in count units. Indeed pair each shift $j>0$ with $-j$. The difference of the two interval sums from twice the original is a sum of $2j$ endpoint differences of arguments at distance $j$ or less, each at most $12j/b$. Thus the loss is bounded by $24\sum_{j>0}j^2 w_j/b\le12L^2/b$. This identity holds even if the list length is below $j$, by cancellation of overlapping sums. Restore the telescoping phase term and the original floors exactly as in TriangularClock.

Consequently (3) of TriangularClock holds on the entire interval through $N$ periods with the actual $f_0$ and the applicable allowances (4) or (5). The period assertion there holds with $\eta_2=e+4E$ and displacement error $1+3E$. Compare on a gap from $E$ to $3E$, since $E>20/b$ and the total error is only $E$. In (4) we use $\eta_2\le13/P+132N/b$. In (5), the [checks](verify_folded_weights.py) give
$$
                              \eta_2<0.00066 .
$$
For detail $10\cdot(2^{64})^{1/40}<30.32$ and $\Delta<30.32\cdot20000/2^{32}$. All decreasing products of powers and logarithms used here and below are bounded at $2^{64}$.

## 4. Lower bounds on the available fast range

Write $g_i$ for the first fast coefficients on the minimal rotation orbits. We have
$$
    g_i/b>\lambda-\eta,\qquad
    \eta=\begin{cases}2^{-17}&P\ge2^{21},\\0.012&P<2^{21}.\end{cases} \tag{6}
$$
For the first case use a full cycle as in [TriangularClock, (7)](TriangularClock.md), at $\mu_0=\lambda-6/2^{21}$. The drift of the translates is below $6/2^{21}$, and the spatial loss is below $2/2^{21}$. For the second case use $T=\lfloor b/2048\rfloor$ and $\mu_0=\lambda-0.011$. The normalized discrepancy from FrequencyWeights, Section 2, is at most
$$
                  H_b=(20/9)(2+\log b)^2 b^{-19/40}.
$$
Thus the discrepancy per input plus the translate drift is below $2049H_b+6/2048<0.011$. The spatial loss is below $2/2048$. The chosen parameters are positive by [BinaryWidth, (2)](BinaryWidth.md) since $R=\lceil\log_2(b-1)\rceil\le80$.

The following lower bounds are simultaneous, using a stronger one when several apply:
$$
 \begin{array}{c|rrrr}
  P\text{ at most}&3\cdot 2^{20}&2^{21}&2^{18}&50000\\\hline
     \omega\text{ at least}&1/32&0.14&0.345&0.43 .
 \end{array}                                                       \tag{7}
$$
Indeed the complete-cycle deviation from $1/2$ is at most
$$
          P\left(1/b+\tfrac{10}3(2+\log b)b^{-19/40}\right).
$$
At the four endpoints this is below $11/32,0.235,0.03,0.006$ respectively. For the first three use $\Lambda\ge-1/8$. For the last use Section 3 of [RelativeWidth](RelativeWidth.md) with $0.006$ as the error, still giving $\theta\ge0.07$ and $g<0.06$ in its notation. This proves (6)–(7). $\square$
