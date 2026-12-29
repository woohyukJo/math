# Removing the accumulated reward from a moving phase

**Status.** Hand inequality at a fixed radix, with [rational checks](verify_reward_shift.py). The estimate applies on every rotation orbit of a nonzero stable label. It separates an error on incomplete intervals from a **quadratic** cost for the ratio of the period to the base.

Use $b\ge128$, $D=b-1$, a stable nonzero doubling cycle of fractions $\alpha_i$ of period $\ell$, and
$$
 \lambda=\min_z\operatorname{avg}_i\{z-\alpha_i\},\qquad P=b/\ell .
$$
Let $g_*$ be the least first coefficient of a line of speed $b$ on these orbits, in the terminology of [FastLines](FastLines.md). All phase bounds are uniform in the initial rotation. The parameter $\lambda$ is at most $1/2$ by averaging over $z$.

## 1. Full periods

Choose $X\ge0$ such that
$$
            \sum_{j=i}^{i+n-1}\{z-\alpha_j\}\ge n\lambda-X
                  \quad(1\le n<\ell,\ z\in\mathbb R).              \tag{1}
$$
One can always take $X=\ell/4$ by comparing the means of the two complementary intervals in a period. At a fixed small period one may minimize each sum just at the phase fractions where a jump occurs.

Put
$$
 \begin{split}
    \psi(t)&=-t-\log(1-t),\qquad
    J(r)=\int_0^1\psi(rx)\,dx=\sum_{j=2}^\infty\frac{r^j}{j(j+1)},\\
    M&=\lceil X\rceil+1,\quad A=M+3+\lceil\log(M+1)\rceil,\quad
                       E=A/b+4(A+1)/b^2 .
 \end{split}
$$
Here $r=\ell/D<1$. In particular $J(r)\le r^2/(6(1-r))$.

**Theorem.** If $\mu=\lambda-X/D-J(\ell/D)>0$ and $E<1$, then
$$
                      \boxed{\quad g_*/b>\mu-E/(1-E).\quad}        \tag{2}
$$

Use the graph of [DriftPenalty](DriftPenalty.md) with initial digits $w_i$, jumps $p_i$, $u_i=1-w_i/b$ and a real lift $z_i$ of $\alpha_i-w_i/b$. Put
$$
  a_i=(p_i-w_i)/b-\mu,\qquad
  G_i=p_i/b-e^{a_i}=\mu-u_i-(e^{a_i}-1-a_i).
$$
In particular $D(z_{i+1}-z_i)=p_i/b-1$. We prove that the total reward on any finite path is at most $X$.

Suppose otherwise and take a shortest path of reward greater than $X$, of length $n$. Write $S_i=\sum_{j<i}G_j$ starting at zero. For $0\le i<n$ we have $0\le S_i\le X$. A negative partial sum gives a shorter counterexample by deleting the prefix, and one above $X$ gives a shorter counterexample by truncation. Define
$$
          Z_i=z_i-S_i/D,\qquad D(Z_{i+1}-Z_i)=e^{a_i}-1.           \tag{3}
$$
Only the exponential term remains. In particular the fluctuations of the units digits do not have to be estimated by their absolute values.

Split the path from its beginning into consecutive blocks of $\ell$ inputs and one possible shorter block. In a block of length $m$ let $j$ be an input where $Z$ is largest and put $y=Z_j+X/D$. At every input $i$ in that block, $z_i\le y$ and hence
$$
          u_i\ge\{y-\alpha_i\}-(y-z_i)
                 \ge\{y-\alpha_i\}-X/D-(Z_j-Z_i).
$$
For a full block the sum of the fractional parts is at least $m\lambda$. Only the shorter block needs the extra error $X$ in (1).

In $\sum_i(Z_j-Z_i)$ the successive edge coefficients in absolute value, multiplied by $D$, are the two lists $1,\ldots,j'$ and $1,\ldots,m-1-j'$ where $j'$ is the zero-based index of the maximum inside the block. This follows by summing (3) up to and back to that index. Their ordered union is bounded termwise by $1,\ldots,m-1$. For $0\le t<1$,
$$
        t|e^a-1|-(e^a-1-a)\le\psi(t).
$$
Indeed maximize in $e^a$ on the two sides of one. The maxima are $-t-\log(1-t)$ and $t-\log(1+t)$, of which the former is larger. Thus the total remaining charge on the block is at most
$$
       \sum_{j=1}^{m-1}\psi(j/D)\le m J(m/D)\le m J(\ell/D)
$$
by a left sum. The total reward on the path is at most $n(\mu-\lambda+X/D+J(\ell/D))+X=X$, a contradiction.

As in [FastMoment, Sections 3–4](FastMoment.md), the supremum of the total reward starting at each state, plus $w_i/b$, is now a potential between zero and $M$. The integral on the rows in that proof uses $A$ as above. The large-jump bound uses only $\mu\le1/2$ as in DriftPenalty. It gives $1-E<\exp(g_*/b-\mu)$, hence (2).

## 2. Smoothed windows of arbitrary length

Let $K\ge1$ be integral, $a=1/(\pi K)$, and write
$$
       W\ge\sum_{k\ge1}\frac1{\pi k}
                        \left(\frac{\sin(k/K)}{k/K}\right)^2.
$$
Write $V$ for the sum of two independent uniforms on $[-a/2,a/2]$ and $F_i(y)=\mathbb E\{y+a+V-\alpha_i\}$. Its phase mean is at least $\lambda$, and $\{y-\alpha_i\}\ge F_i(y)-a$. Suppose on every interval of length $m$ at every fixed $y$,
$$
                        \sum_i F_i(y)\ge m\lambda-X_0 .             \tag{4}
$$
By deleting complete periods it suffices to bound a single remainder. Section 3 gives such an $X_0$. For the first theorem one may take $X=a\ell+X_0$.

**Second theorem.** Take any $1\le L\le D$, $X=3X_0$, and
$$
              \mu=\lambda-a-\frac{W\sqrt b}{L}
                              -\frac XD-\psi((L-1)/D).
$$
With this $\mu$ and $X$, conclusion (2) holds under the same positivity and size conditions.

Use the same shortest counterexample and lift (3). For every integer center $i$ give the input $i+j$ weight $w_j=(L-|j|)_+/L^2$ if it is in the path. Use $y=\max Z+X/D$ on the inputs of this window, omitting empty windows. In a full window the weighted sum of $F_{i+j}(y)$ is at least $\lambda-W\sqrt b/L$ by [FoldedWeights, Section 1](FoldedWeights.md). Indeed at frequency $k$ the reduced-period Fourier coefficient is at most $\sqrt{m_0/g}/n_g$, where $m_0$ is the odd phase denominator and $g=(k,m_0)$, and the sum of the nonconstant time multipliers is at most $n_g/L$.

On a truncated window the weighted sum is at least $\lambda$ times its remaining mass minus $X_0$ times the largest retained weight. Integrate (4) over the superlevel sets of these weights, which are consecutive intervals. Over all truncated windows the sum of the largest weights is at most three. At each end, at most $L-1$ centers inside the path contribute at most $1/L$ each, and those outside contribute at most $\sum_{j=1}^{L-1}(L-j)/L^2<1/2$. This count also covers a path shorter than $L$.

Sum the comparisons on all centers. Each input has total weight one. An edge with positive increment of $Z$ contributes to the displacement of an input at offset $j$ from its window center only if the edge lies between that input and the last position of its window. For fixed $j$ at most $L-1-j$ such inputs can use the edge. A negative increment has the bound $L-1+j$ in the other direction. Averaging over offsets gives the coefficient at most $(L-1)/D$ for $|e^{a_i}-1|$ in (3). Thus $\psi((L-1)/D)$ per step covers the motion after using the exponential penalty. The total is at most $3X_0=X$, again a contradiction. The same potential proves the assertion.

## 3. A bound on incomplete intervals

For a positive integer $H$ put $N=\lceil\ell/(2H)\rceil$, $H_N=\sum_{j=1}^N1/j$. One may use
$$
    X_0=\frac H3+W\sqrt b\left[
        \frac2\pi\left(\frac{H_N+1/2}{\sqrt2}+\frac12\right)
                                                       +\frac\pi6\right].   \tag{5}
$$
Indeed first center the inputs of a fixed interval by time weights $(H-|j|)_+/H^2$. The change of the sum is bounded by $H/3$ by cancellation at the two ends, since all values lie in $[0,1]$. As in Section 2 take one reduced period $n=n_g$, with $n=1$ contributing nothing. For an interval of length $m$ use
$$
 \frac{|\sin(\pi vm/n)|}{n\sin(\pi v/n)}
 \le |\sin(\pi vm/n)|\frac1{\pi v}+\frac{\pi v}{3n^2},
                           \qquad 1\le v\le n/2 .
$$
This follows from $\sin x\ge x-x^3/6$ on $[0,\pi/2]$. The second terms for both signs sum to at most $\pi/6$. The time multiplier at $v$ is bounded by $\min(1,N^2/v^2)$, and $\sum_{v>N} N^2/v^3\le1/2$. For the first $N$ terms use
$$
                      \sum_{v=1}^N\frac{|\sin(vx)|}{v}
                              \le (H_N+1/2)/\sqrt2 .
$$
By Cauchy–Schwarz it suffices that $\sum_{v=1}^N \cos(2vx)/v\ge-1$. This is immediate at $N=1,2$ by the double angle identity. At $N\ge3$ write $s=|\sin x|$. For $s\le1/N$ use $\cos(2vx)\ge1-2v^2s^2$. Otherwise the infinite sum is $-\log(2s)$ by the logarithm series and the tail is at most $1/((N+1)s)$ by summation by parts. The lower bound $-\log(2s)-1/((N+1)s)$ has its minimum on $[1/N,1]$ at an endpoint, giving the result. Multiplication by the reduced-period coefficient bound and the sum of the spatial weights now proves (5).

Choosing $K=\lceil\sqrt b\rceil$, $H=\lceil2\sqrt b\rceil$ and $L=\lceil b^{5/6}(\log b)^{1/3}\rceil$ for large $b$ gives uniformly
$$
                  g_*/b\ge\lambda-O\big(b^{-1/3}(\log b)^{2/3}\big) .
$$
Indeed $W=O(\log b)$ directly, $X_0=O(\sqrt b\,(\log b)^2)$, and $\psi(x)=O(x^2)$ at zero. Positivity holds eventually by [BinaryWidth, (2)](BinaryWidth.md).

## 4. Numerical consequences

At $b<2^{26}$ the following upper bounds on $\lambda-g_*/b$ hold. The first column of numbers in each row applies throughout the given radix range. Further columns may be used when $P$ is at least the displayed header.
$$
 \begin{array}{c|r|rrrrrrrr}
 &\text{all}&4&5&6&8&12&16&24&48\\\hline
 2^{24}\le b&.025&.0175&.0125&.0099&.0072&.0052&.0044&.0038&.0032\\
 2^{25}\le b&.0195&.0163&.0114&.0088&.0061&.0042&.0035&.0028&.0023
 \end{array}
$$
Use $K=104$, $W=1.74$ by [ClippedFrequencies](ClippedFrequencies.md), $H=\lceil2\sqrt b\rceil$ and $N\le\lceil2048/P\rceil$. In the unrestricted column take $L=\lfloor b/13\rfloor,\lfloor b/15\rfloor$ respectively in Section 2. For the other columns take Section 1 with (5). The [checks](verify_reward_shift.py) include the two weight counts, the endpoint losses and the potential range. $\square$
