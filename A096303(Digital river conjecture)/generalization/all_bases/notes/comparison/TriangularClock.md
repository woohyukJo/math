# Averaging the first digit without restarting at a clock seam

**Status.** Uniform hand estimates with arithmetic checks. This version uses a centered argument across many clock periods. The error from an incomplete phase cycle is paid once. For long cycles a triangular time average removes the cost of a sharp cutoff in the frequency sum.

Take $b\ge2^{80}$, $D=b-1$ and any nonzero stable doubling cycle $\alpha_i=d_i/D$ of period $\ell$. Write $\epsilon_i=\lfloor2\alpha_i\rfloor$. Use the actual cycle measure $\mu$ when $\ell\le b/2^{17}$ and uniform measure on the circle otherwise. Thus the velocity $f_0$ in [RotationIteration](RotationIteration.md) uses this chosen measure, with $f_0(z)=1/2-z$ in the latter case.

## 1. A triangular average

For any integer $1\le L\le\ell$, let
$$
          w_\nu=(L-|\nu|)_+/L^2,\qquad
                C_b=\frac{10}{3}(2+\log b)b^{1/2+1/40}.
$$
Then for every shift $i$ and every real $z$,
$$
      \left|\sum_\nu w_\nu\{z+\alpha_{i+\nu}\}-1/2\right|
                          \le\frac1\ell+\frac{C_b}L .               \tag{1}
$$
Indeed the weights are the distribution of a difference of two uniform integers in $[0,L)$. Their multipliers at time frequencies modulo $\ell$ are nonnegative squares of absolute values. The sum of the multipliers is $\ell/L$ by orthogonality, since $\nu=0$ is the only multiple of $\ell$ in their support. Expand the translated fractional part on the residue grid of the reduced odd denominator $m$. Its zero term differs from $1/2$ by at most $1/m$. Every other spatial frequency $k$ has normalized time coefficients at most $\sqrt{m\gcd(k,m)}/\ell$ by [MovingArgument, (3)](MovingArgument.md), including the time frequency zero. The divisor estimate and the spatial coefficient bound (4)–(5) of [FrequencyWeights](FrequencyWeights.md) hold independently of that note's starting base. Inserting them gives (1).

Let $z_i$ be real numbers on a consecutive interval $I$ with successive differences of magnitude at most $12/b$. Extend them constantly past both ends. For $z_i^+=\max_{|\nu|<L}z_{i+\nu}$, the inequality $\{x\}\ge\{y\}-(y-x)$ at $x\le y$ gives
$$
  \sum_\nu w_\nu\{z_{i+\nu}+\alpha_{i+\nu}\}
          \ge \frac12-\frac1\ell-\frac{C_b}L
                      -\sum_\nu w_\nu (z_i^+-z_{i+\nu}) .
$$
The last sum is at most $12L/b$. In fact the expected distance from $\nu$ to any fixed maximizer in the window is at most $L-1$, by convexity and symmetry. Use the minimum for the reverse inequality. Summing over $I$, the change on removing the weights costs at most $\sum |\nu|w_\nu\le L/3$ because fractional parts have range one. Consequently
$$
      \left|\sum_{i\in I}(\{z_i+\alpha_i\}-1/2)\right|
      \le |I|(12L/b+1/\ell+C_b/L)+L/3 .                            \tag{2}
$$

## 2. Unwrapping the clock

Put $N=2^{51}$ and take the signed comparison at scale two of [EightScales, Section 2](../rivers/EightScales.md), with normalized cost $a=\delta/b$, $|a|\le15$, $X(v)=x_i/b^2$ at $v=i/b$, $|X|\le12(N+1)$ and step sizes at most $11b$. Use integer part $m_i=\lfloor x_i/b^2\rfloor$ on each step. Take an accuracy $\varepsilon$ satisfying
$$
 2^{-16}\le\varepsilon\le2^{-10},\qquad
       \ell\le b\varepsilon/128
          \ \text{if }\ell\le b/2^{17},\qquad
        \varepsilon=2^{-10}\ \text{otherwise}.
$$
Take $e=\varepsilon/8$ on the actual cycle measure and $e=\varepsilon/4$ when using uniform measure.

**Theorem.** For every subinterval $[s,t]$ of $[0,N]$ on which the comparison is given, the lower and upper rules have the respective bounds
$$
  \begin{split}
     X(t)-X(s)&\ge \int_s^t\big(f_0(\{v\}+a-X(v)+e)-m_i\big)\,dv-E,\\
     X(t)-X(s)&\le \int_s^t\big(f_{0,-}(\{v\}+a-X(v)-e)-m_i\big)\,dv+E,
                \qquad E=\varepsilon/128 .                          \tag{3}
  \end{split}
$$
Here $i$ is the step containing $v$. In particular there is no factor $t-s$ in the last error.

Use the count $x_i=i+\delta+d_i+Dn_i$ throughout, without changing coordinates at multiples of $b$. On the lower side the count increment is at least
$$
         \epsilon_i-\left\lfloor (i+\delta-n_i+d_i)/b\right\rfloor
                                      -m_i+\lfloor i/b\rfloor .      \tag{4}
$$
For the upper side it is at most this expression. This follows from $S_1(i)=i-D\lfloor i/b\rfloor$ and monotonicity of $x+S_2(x)$ on each progression of step $D$. Write $Z(v)=v+a-X(v)$ using the full time. The argument of the floor is $Z(i/b)+\alpha_i+\theta_i$ with $|\theta_i|\le32N/b$ by solving for $n_i$. The variation of $Z$ is at most 12 per unit time. The integer terms in (4) can be summed separately. In particular $\lfloor i/b\rfloor$ restores the fractional time argument in (3) by the unit translation of $f_0$.

For the actual cycle measure take groups of exactly $\ell$ consecutive steps and at most one remainder, allowing the groups to pass through clock seams. Round the argument apart from $\alpha_i$ up or down within the group. Its oscillation allowance $12\ell/b+32N/b$ is less than $e$. Thus the desired main term follows on complete groups. The last group costs at most $\ell/4+1$ additionally in count units. Indeed the $\epsilon_i-\alpha_i$ terms telescope, and the deviation of a partial sum of length $k$ of fractional parts from $k$ times the full mean is at most $k(\ell-k)/\ell$ by comparing the two complementary means.

For the uniform measure put $L=\lfloor b\varepsilon/160\rfloor$. Then $b/164000<L\le\ell$ and
$$
       12L/b+1/\ell+C_b/L+32N/b+12/b<\varepsilon/4 .                \tag{5}
$$
This uses $1/\ell\le 2^{17}/b$ and the upper bound for $C_b/b$ at $b=2^{80}$. Apply (2) with $z_i=Z(i/b)\pm32N/b$, choosing the sign by monotonicity of the floor. The identity
$$
        \epsilon_i-\lfloor z_i+\alpha_i\rfloor
                    =\alpha_i-\alpha_{i+1}-z_i+\{z_i+\alpha_i\}
$$
gives the integral in (3) by (5), including interpolation on a single step. Only $L/3+1$ additional count units are needed for the full requested interval.

For either case, (4) including the integer terms has magnitude at most 20 by $|a|\le15$. The actual multiplier for the count increment is $D/b^2$ rather than $1/b$. Its replacement on the bounded right side costs at most $20N/b$. Converting the two endpoints costs at most $(N+1)/b$ from the unwrapped time and the residues. The two partial steps cost at most $100/b$ including the integrals. The total after division by $b$ is at most
$$
        24N/b+110/b+\max\{\ell/(4b)\text{ in the short case},
                                 L/(3b)\text{ in the long case}\}
                                    <\varepsilon/128 ,
$$
using the applicable term in each case. This proves (3). $\square$

## 3. The period assertion and the fast bound

The period assertion at this level holds with $\eta_2=e+\varepsilon/16$ and displacement error $1+\varepsilon/16$. Compare with the rotation rule at $a+\eta_2$ for the lower path and $a-\eta_2$ for the upper path. A first adverse gap passing from $\varepsilon/64$ to $3\varepsilon/64$ has the favorable floor ordering throughout each whole step. The argument gap is strict by the choice of $\eta_2$. The entire interval costs only $E$ by (3), proving the assertion as in [PowerMargin, Section 3](PowerMargin.md). This use of a single interval also works for the two possibly incomplete end steps by the allowances above.

For later use assume $2^{80}\le b<2^{96}$ and write $\lambda=1-\sup_z\operatorname{avg}\{z+\alpha_i\}$. At $\ell>b/2^{23}$ we have
$$
                  \lambda>0.49,\qquad g_i/b>\lambda-0.002           \tag{6}
$$
on every minimal rotation orbit. The first bound follows from the full mean estimate $1/\ell+C_b/\ell<0.01$ in the proof of (1). For the second repeat [FrequencyWeights, Section 3](FrequencyWeights.md) with $T=\lfloor b/2^{14}\rfloor$ and $\mu_0=\lambda-1/1024$. Its interval discrepancy divided by $b$ is at most
$$
                      (20/9)(2+\log b)^2 b^{-19/40}<2^{-25}.
$$
Since $T>b/16400$, the discrepancy per input plus the translate variation is below $16400\cdot2^{-25}+6/2^{14}<1/1024$. The final mass loss costs less than $2T$ in the coefficient. This proves (6).

At $\ell\le b/2^{23}$ take instead $T=\ell$ and $\mu_0=\lambda-2^{-20}$. Now there is no discrepancy and the variation is at most $(5T+4)/D<2^{-20}$. The potential range is at most $\lceil T/2\rceil+1$. The carry allowance $A$ of [FastMoment, Section 4](FastMoment.md) is at most $T/2+7+\log b<b/2^{23}$. Its loss is below $2A$ in coefficient units. Thus
$$
                             g_i/b>\lambda-2^{-19}.                 \tag{7}
$$
Here $\mu_0>0$ by [BinaryWidth](BinaryWidth.md). The [checks](verify_triangular_clock.py) cover the smoothing weights, the unwrapped count and the constants.
