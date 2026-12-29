# A single moving-argument estimate for two velocity tests

**Status.** Hand comparison. In [ThreeLevels](../rivers/ThreeLevels.md) the same path estimate controls both the error in an integer comparison and the first coefficient of speed $b$. This saves one application of the rotation operator before the higher digit levels. The second application of the estimate uses the reward on a shortest path to control the motion of a translate, even for arbitrary signed jumps.

Let $D=b-1$ and $\alpha_i$ be a periodic list of fractions modulo one. Write
$$
     F_i(z)=\alpha_i-\lfloor z+\alpha_i\rfloor,\qquad
     f_0=\operatorname{avg}_i F_i,\qquad f_{\rm u}(z)=1/2-z .
$$
Use the interval $2^{18}\le b<2^{22}$ for numerical constants. The field $f$ is either $f_0$ or $f_{\rm u}$. Subscript $-$ denotes the limit from the left. All three functions decrease by one on increasing the argument by one.

## 1. The path estimate

For $H\ge1.4$ use the following bounds on every interval $I$ of duration $T$, every $H$-Lipschitz real $z$ there, and every initial phase $l$. In the integrals use $i=\lfloor bt\rfloor+l$.
$$
 \begin{split}
 \int_I F_i(z(t)-s)\,dt
        &\ge\int_I f_-(z(t))\,dt-rT-U,\\
 \int_I F_{i,-}(z(t)+s)\,dt
        &\le\int_I f(z(t))\,dt+rT+U.                                \tag{1}
 \end{split}
$$
Allow $s\ge0$, $0\le r,U\le.003$ and put
$$
                         \omega=s+2r+U .
$$
When using the fast comparison we require also the discrete version. On $n$ consecutive inputs, $|z_{i+1}-z_i|\le H/b$, use sums in place of the integrals and $rn+bU$ as error.

For $f=f_{\rm u}$, (5) of [CyclicBlocks](CyclicBlocks.md) gives (1) by taking $s$ equal to its full time rate, $r=0$, and its fixed charge $U$. This uses the exact unit slope of $f_{\rm u}$. That proof includes the one-sided limits at jumps. It also gives the discrete assertion since on $h$ samples the sum of distances to an extreme index is at most $h(h-1)/2$. In particular the same upper bound $Hh^2/(2b)$ works in step units.

### With the empirical field

Here take $f=f_0$, and suppose no phase is on the grid $K^{-1}\mathbb Z$. Cut one period, or several copies of it, into successive blocks as in CyclicBlocks. Write $l_0$ for the length of this whole list and $L$ for the largest block length. Take integers $a\ge1$, $p\ge0$ with
$$
                   KHL/b\le a,\qquad s=(1+a+p)/K .
$$
For each block $J$ use $n_J$ for its length and set
$$
      C_J(k)=\sum_{i\in J}F_i(-k/K),\qquad
      C(k)=\sum_J C_J(k)=l_0 f_0(-k/K).
$$
These functions extend to integer $k$ by $C_J(k+K)=C_J(k)+n_J$. For the upper comparison in (1) and the negative of the lower one use respectively
$$
 \begin{split}
      d_J^+(k)&=C_J(k)-n_J C(k+p)/l_0 ,\\
      d_J^-(k)&=-C_J(k)+n_J C(k-p)/l_0 .                             \tag{2}
 \end{split}
$$
Both scores have period $K$. Restrict the transitions between successive indices to cyclic distance at most $a$.

Indeed let $u=-z$. On the upper side choose $k=\lceil K\max_J(u-s)\rceil$. Throughout the block,
$$
                    u-s\le k/K,\qquad u\ge(k+p)/K .
$$
Hence the upper error in step units is at most $d_J^+(k)$ by monotonicity, including both endpoint conventions. On the lower side take $k=\lfloor K\min_J(u+s)\rfloor$. Then $u+s\ge k/K$ and $u\le(k-p)/K$. The same argument proves the second bound. The extrema in successive blocks differ by at most $HL/b$ by comparing points at corresponding relative positions. For discrete inputs one can also compare the nearest endpoint in the other block. These comparisons prove the transition condition. The grid never meets a phase, so all bounds include the indicated one-sided limits.

Apply the recurrence and span (4) of CyclicBlocks separately to the two scores. The rates for the complete blocks may be negative. Let $E$ be the larger span and take $r$ to be the maximum of zero and the two rates. On either partial end the upper error per step is at most one since $-z\le F_i(z)\le F_{i,-}(z)\le1-z$ and the same bounds hold for $f$. This proves both versions of (1) with
$$
                            U=(E+2L)/b .                            \tag{3}
$$
The proof frees the start at the chosen period boundary. Any initial rotation is therefore admissible. In particular one may change the initial phase used to construct the partition, or use a multiple of the least period. Both signs occur in (2), so the reflected phase list is covered as well, by $k\mapsto-k$ and interchange of the signs.

### A bound using only the period

For $P=b/\ell\ge320$ with $\ell$ the phase period, $H=4.20$ and $f=f_0$ we may take
$$
                  s>H/(2P),\qquad r=0,\qquad
                       U=1/(4P)+H/(4P^2).
$$
Use the symmetric average of [SlidingAverage, Section 1](SlidingAverage.md) with shifts $j/b$ and extend $z$ constantly outside $I$. For the lower inequality, $F_i(z(t)-s)\ge F_{i,-}(z(t+j/b))$ by the strict separation. Change variable to $t+j/b$. The phase now has index shifted by $-j$, so averaging over the shifts on $I$ gives the full mean. Changing the integration interval back to $I$ costs at most $\mathbb E|j|/b\le1/(4P)$ for the fractional part. The integrals of the real term at opposite shifts differ from twice the original by at most $2H(j/b)^2$, by pairing at the two endpoints. The upper inequality follows with the reversed separation. Thus one can choose $\omega\le2.36/P$.

## 2. A Lipschitz majorant of a reward path

Suppose now that $\alpha_i$ is the normalized negative stable lift of a nonzero label, and put
$$
 \lambda_f=\begin{cases}
      1/2& f=f_{\rm u},\\
      \min_y\operatorname{avg}_i\{y-\alpha_i\}& f=f_0 .
 \end{cases}
$$
For both fields $f(-y)\le1+y-\lambda_f$. We claim that if $\lambda_f>\omega+.0033$, then on every rotation orbit the first coefficient $g$ of a line of speed $b$ satisfies
$$
                 \boxed{\qquad g/b>\lambda_f-\omega-.0033 .\qquad} \tag{4}
$$

Use [FastMoment](FastMoment.md) and [DriftPenalty](DriftPenalty.md). On an arbitrary graph path write $w_i$ for the units digit and $J_i\equiv1+D\alpha_i\bmod D$ for its signed jump, with $w_{i+1}\equiv w_i+J_i\bmod b$. Lift the translates $z_i=\alpha_i-w_i/b\bmod1$ by
$$
                 D(z_{i+1}-z_i)=J_i/b-1 .
$$
Put $X=bU$, $\mu=\lambda_f-s-r-X/D$, $u_i=1-w_i/b$, $h_i=(J_i-w_i)/b-\mu$ and
$$
                 G_i=J_i/b-\exp(h_i)\le\mu-u_i .
$$
Here $0<\mu\le1/2$. Suppose a shortest path with reward exceeding $X$ has length $n$. Every partial sum on fewer than $n$ inputs lies in $[0,X]$ by cutting off a prefix or a suffix.

The two elementary edge bounds are
$$
 \begin{split}
        D(z_{i+1}-z_i)-G_i&=e^{h_i}-1\ge-1,\\
        D(z_{i+1}-z_i)+G_i&=2J_i/b-1-e^{h_i}
                         \le2\log 2<1.39 .
 \end{split}
$$
The second uses $\max_h(2h-e^h)=2\log2-2$, $w_i/b\le1$ and $\mu\le1/2$. Sum on the edges between any two **inputs**. It follows that
$$
       |z_i-z_j|\le(1.39|i-j|+X)/D \qquad(0\le i,j<n).
$$
Consequently
$$
   y_i=\max_{0\le j<n}(z_j-1.39|i-j|/D)
$$
has $z_i\le y_i\le z_i+X/D$ and increments of magnitude at most $1.39/D<H/b$. This argument does not require a bound on the individual jumps $J_i$.

Since $u_i\ge\{z_i-\alpha_i\}\ge\{y_i-\alpha_i\}-X/D$, apply the upper discrete estimate (1) with input $-y_i-s$. In detail,
$$
 \begin{split}
     \sum_{i<n}(1+y_i-\{y_i-\alpha_i\})
             &=\sum_{i<n} F_{i,-}(-y_i)\\
             &\le\sum_{i<n} f(-y_i-s)+rn+X\\
             &\le\sum_{i<n}(1+y_i+s-\lambda_f)+rn+X .
 \end{split}
$$
This includes $y_i=\alpha_i$ modulo one. It gives $\sum u_i\ge n\mu-X$, contrary to the choice of the path. Thus the potential construction of [RewardShift, Section 1](RewardShift.md) gives $g/b>\mu-E_0/(1-E_0)$ with $E_0\le U+36/b$. Since
$$
          U/D+E_0/(1-E_0)<.0033,
$$
this proves (4).

## 3. Direct comparison with all three fractional parts

Use [ProfileTransfer, Section 1](ProfileTransfer.md) with $J=3$, $R=b^2$, $\gamma=1+b^{-1}+b^{-2}$ and its staircases $N,M$. The units are $b$ clocks and $b^2$ in height. Use $X$ for the interpolated integer height. Its moving cost is denoted by $H_{\rm in}$ to distinguish it from the path speed bound $H$. Keep the assumptions on the adjusted input, step size and spatial chart there. In repeated periods allow the phases to continue, as in SlidingAverage, Section 2. The algebra in ProfileTransfer, (1), is independent of the large radix hypothesis there.

Compare with a reference at constant cost $A$, $|A|\le1.2$. Use its time $t'=t-\rho$ for the lower rule or $t'=t+\rho$ for the upper, with
$$
        \rho=r+12/b,\quad g=U+\rho+22/b,\quad
                          \eta=\omega+60/b .
$$
Write $Y=Y(t')$ for this reference and assume $\xi=A+\gamma(t'-Y)$ is $H$-Lipschitz. In the periodic case the reference can be repeated with the shifted clock. In the unwrapped case stay on one period with the shifted time in its domain. On the lower side we require
$$
 Y'\le f_-(\xi-N(t')+M_-(Y)),\qquad H_{\rm in}\le A-\eta ,
$$
and on the upper side we require $Y'\ge f(\xi-N(t')+M(Y))$, $H_{\rm in}\ge A+\eta$. As in ProfileTransfer assume the unwrapped reference stays between zero and $2R$. Then an initial adverse difference at most $21/b$ remains below $g$ throughout the comparison.

To prove this, consider any interval on which $21/b\le Y-X\le g$ in the lower case. For a sample at $t_i=i/b$ on a step containing $t$, the spatial floors $m_i$ of ProfileTransfer satisfy $m_i\le M_-(Y)$. Indeed the interpolation and input adjustment cost at most $11/b+9/b$, with a strictly positive margin. In the unwrapped case the omitted top floor in $m_i$ is nonpositive. Also
$$
      \gamma(t_i-X_i)+H_{\rm in}\le\xi-s
$$
since $\eta\ge s+\gamma(g+\rho+12/b)$. For repeated periods use unwrapped clock time on both sides, with $\gamma R$ integral and $N(t+R)=N(t)+\gamma R$.

Restoring the residue increment as in SlidingAverage, the interpolated derivative is bounded below by
$$
         1/b+(D/b)\big(F_{i+l}(\xi-s)+N(t)-M_-(Y)\big).
$$
The term after replacing $N(t)$ by $N(t')$ inside parentheses has magnitude at most eleven. Indeed the time sum and the periodic spatial sum lie between zero and three, and the unwrapped spatial sum lies between zero and four. The shift $s$ is below $.02$ in the applications. The difference $N(t)-N(t')$ gives a gain of at least $\mathbf1_{\{\{t\}<\rho\}}$ before multiplication. We may replace the multiplier by one on the bounded term and on this one indicator with a loss covered, including the constant term, by $12/b$ per unit time. Apply (1), restoring the staircases by integer translation. The adverse increase in duration $T$ is at most
$$
              (r+12/b)T+U-\int_I\mathbf1_{\{\{t\}<\rho\}}\,dt
                             \le U+\rho .
$$
The floor comparisons used the actual values on partial end steps, so no extra end charge is needed. The upper proof uses $21/b\le X-Y\le g$, $m_i\ge M(Y)$, the opposite argument separation and the indicator of $\{t\}\ge1-\rho$. The last bound follows by the primitive of the centered periodic indicator. Neither interval can take the gap from $21/b$ to $g$. This proves the comparison. $\square$
