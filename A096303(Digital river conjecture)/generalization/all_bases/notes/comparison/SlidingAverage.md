# Averaging a centered interval over an entire comparison

**Status.** Hand estimates for $2^{38}\le b<2^{42}$. One estimate applies when the phase period is short relative to the radix. The other is a lower bound on the first fast coefficient for an arbitrary phase period. Their common feature is that the cost of the two incomplete ends is paid only once.

Use $D=b-1$, the fractions $\alpha_i$ of a nonzero stable cycle and $P=b/\ell$ for the inverse relative period. Put $\lambda=\min_z\operatorname{avg}_i\{z-\alpha_i\}$.

## 1. Centering the phase period

Take any list $I$ of consecutive integers and numbers $z_i$ with $|z_{i+1}-z_i|\le H/b$. Extend $z_i$ constantly at both ends. Let $j$ be uniform on a centered list of $\ell$ consecutive integers. For even $\ell$ use the equal mixture of the two such lists. Its distribution is symmetric, $|j|\le\ell/2$ and $\mathbb E|j|\le\ell/4$.

For $f_0(z)=\operatorname{avg}(\alpha_i-\lfloor z+\alpha_i\rfloor)$ and $s=H/(2P)$ we have
$$
  \sum_{i\in I}\big(\alpha_i-\lfloor z_i+\alpha_i\rfloor\big)
               \ \ge\ \sum_{i\in I} f_0(z_i+s)-\ell/4-H\ell^2/(4b). \tag{1}
$$
There is the reverse upper bound at $z_i-s$ using the left limit and the positive error.

Indeed write the summand as $\{z_i+\alpha_i\}-z_i$. Replacing the fractional part by the average at $i+j$ costs at most $\mathbb E|j|$ on the whole sum by cancellation. For each $i$,
$$
    \mathbb E\{z_{i+j}+\alpha_{i+j}\}
                    \ge f_0(z_i+s)+\mathbb E z_{i+j}
$$
by the floor inequality and the uniform coverage of residues of $i+j$ modulo $\ell$. For the real terms pair opposite shifts. The sum for a shift $j>0$ plus its opposite minus twice the original sum consists of $2j$ endpoint differences of magnitude at most $Hj/b$. This identity also holds for intervals shorter than $j$, by cancellation. Averaging costs at most $H\mathbb E j^2/b\le H\ell^2/(4b)$. This proves (1).

## 2. The whole profile

For $P\ge2^{11}$ use the rules and reference of [ProfileTransfer](ProfileTransfer.md) at $J=5$ or $6$. In repeated largest periods require the phase sequence to continue in its usual order across their boundaries. The conclusion (4) there now holds with
$$
 \begin{split}
          \eta&=5/P+600/b,\qquad
          E_0=1/(4P)+3/P^2+100/b,\\
          \theta&=108/b,\qquad r_*=\theta+20/b,\qquad
          W_*=E_0+205/b,\qquad g=r_*+W_* .                          \tag{2}
 \end{split}
$$
These vertical errors are in height units $b^2$ as in that note. Its notation $\gamma,R,N,M$ for the linear coefficient, period length and two staircases is unchanged.

First convert the count to the height increment at each individual step. In the notation of (1) of ProfileTransfer the term $d_{i+1}-d_i=D(\alpha_i-\epsilon_i)$ cancels $\epsilon_i-\alpha_i$ exactly. Thus a lower displacement on a whole step is at least
$$
       \frac1{b^2}+\frac D{b^2}
         \left(\alpha_i-\lfloor\gamma(t-X)+H(t)-N(t)+\alpha_i\rfloor-m_i\right).
$$
Use the same conversion on the upper side. This calculation is local, including the final step of a largest period.

Now use unwrapped time on the whole comparison. This changes neither $\gamma t-N(t)$ nor the rule because $\gamma R$ is an integer and $N(t+R)-N(t)=\gamma R$. Move $N(t)$ outside the floor. The reference argument without this staircase is $\gamma(t-Y)+A$ plus a constant, with Lipschitz bound $9\gamma$. Apply (1) to this reference over any one excursion of the adverse gap, restoring the clock staircase by integer translation of $f_0$ after summing. This use of (1) is why we need the prescribed continuation of the cycle. The spatial staircase replacement still works on individual inputs as in Section 3 of ProfileTransfer. In particular the final integrand is bounded by eleven. The comparison on any such excursion of duration $T$ now has
$$
 \text{argument allowance } 9\gamma/(2P)+10/b,\qquad
 \text{displacement error } E_0+12T/b .
$$
The linear part in the error includes the count multiplier and the $1/b^2$ per step. The two partial ends fit in $100/b$.

Use (5) of ProfileTransfer and its potentials with the new $\theta$. The cost $\eta$ covers the allowance plus $\gamma(g+\theta)$, as in the [scalar checks](../rivers/verify_variation_comparison.py). With $n\ge T-1$ interior integer times the possible adverse increase is at most
$$
                  E_0+12T/b-n\theta/9+16\theta/9
                       \le E_0+204/b<W_* .
$$
This proves the claimed comparison.

For the applications of [ShortProfiles](../rivers/ShortProfiles.md), the required continuation holds. In each ordinary block subtracting a clock prefix rotates the phase by the actual number of elapsed inputs, since $M=b^J\equiv1\bmod D$ in the notation of that note and digit sum agrees with value modulo $D$. Further changes of cost by multiples of $D$ do not affect the phase. In the reverse comparison write $u$ for the decreasing clock and $c$ for its coefficient. At the complemented clock $j=M-1-(u\bmod M)$ and cost $b+c''$ of that note we have
$$
                B-1-w-j-(b+c'')\equiv u-w-1-c\pmod D .
$$
Indeed $c''\equiv c-\lfloor u/M\rfloor\bmod D$. This is the same continuing phase at every block. A fresh start needs only a new comparison beginning at its actual rotation.

## 3. A weighted graph estimate without a cutoff in the path length

For every $P$ and on every rotation orbit the first fast coefficient satisfies
$$
                            g_i/b>\lambda-0.012 .                   \tag{3}
$$
Use the graph and edge reward $G_i$ of [FastMoment](FastMoment.md) at $\mu=\lambda-0.011$. This is positive by [BinaryWidth, (2)](BinaryWidth.md) and at most $1/2$ by averaging. On any path of $n$ edges with positive total reward, use the version of (6) of FastMoment with $1/10$ in place of $1/5$ as in [RelativeWidth, Section 2](RelativeWidth.md). In its notation,
$$
   G_i\le\mu-u_i,\quad u_i\ge\{z_i-\alpha_i\},\qquad
    \sum_{i<n}|l_i-1|\le5n+4,\qquad z_{i+1}-z_i=(l_i-1)/D .
$$

Put $L=\lfloor b/1000\rfloor$ and use the triangular probabilities $w_j=(L-|j|)_+/L^2$. Uniformly at any real translate $z$ and any phase,
$$
                   \sum_j w_j\{z-\alpha_{i+j}\}
                     \ge \lambda-0.001-2.5\sqrt b/L .              \tag{4}
$$
Indeed increase the translate by a uniform displacement in $[0,0.001]$, losing at most $0.001$. Every full mean is at least $\lambda$. The combined nonconstant Fourier weight is at most $2.5$ by Section 1 of [VariationAverage](VariationAverage.md). The difference from the complete mean at each spatial frequency is at most $\sqrt b/L$ by the reduced-period calculation of [FoldedWeights, Section 1](FoldedWeights.md).

Extend the translates constantly beyond the path, and take $z_i^+$ equal to the largest translate within distance $L-1$ of $i$. Applying (4) to $z_i^+$ allows the actual translates at a loss of at most
$$
           \sum_{i<n}\sum_j w_j(z_i^+-z_{i+j})
                         \le (L-1)\sum_{i<n}|z_{i+1}-z_i| .
$$
To check the inequality expand each difference of translates along the intervening edges. A positive increment can occur only to the right of $i+j$ through $i+L-1$, and a negative one, taken in absolute value, only to the left through $i-L+1$. For fixed $j$ each edge is thus charged at most $L-1-j$ or $L-1+j$ times according to its sign. Both average to $L-1$.

Removing the weights from the sum of fractional parts costs at most $\sum |j|w_j\le L/3$. Therefore
$$
            \sum_{i<n}G_i\le
       n\left(-0.011+0.001+\frac{2.5\sqrt b}{L}+\frac{5L}{D}\right)
                                    +L/3+4L/D < L/3+1 .
$$
There is no upper limit on $n$. Use the potential of FastMoment, Sections 3–4, with range bound $\lceil L/3\rceil+2$. Its carry allowance is at most $L/3+40$ and its coefficient loss divided by $b$ is less than $0.001$. This proves (3). $\square$

The [checks](../rivers/verify_variation_comparison.py) cover the two estimates and their application. All constants are independent of the label.
