# Combining all incomplete windows at each end of a reward path

**Status.** A hand estimate in the graph of [RewardShift](RewardShift.md) with [rational checks](verify_joined_windows.py). The bound below is uniform in the phase period. Only the numerical application uses a range of radices.

Keep the notation of RewardShift, Sections 1–2. Thus $\lambda$ is the least mean of a translated fractional part, $g_*$ is the least first speed-$b$ coefficient, $D=b-1$, $\psi(t)=-t-\log(1-t)$, and
$$
      a=1/(\pi K),\qquad
      W\ge\sum_{k\ge1}\frac1{\pi k}
                    \left(\frac{\sin(k/K)}{k/K}\right)^2 .
$$
Suppose (4) there holds with incomplete interval loss $X_0\ge2W\sqrt b$. For an integer $1\le L<D/2$ put
$$
 \begin{gathered}
   s=L/D,\quad \delta=W\sqrt b/L,\qquad
   X=2X_0-2(L-1)\delta+\frac{4Ls^2}{3(1-2s)},\\
   \mu=\lambda-a-\delta-X/D-\psi(s),\\
   M=\lceil X\rceil+1,\quad A=M+3+\lceil\log(M+1)\rceil,\quad
                        E=A/b+4(A+1)/b^2 .
 \end{gathered}
$$
**Lemma.** If $\mu>0$ and $E<1$, then
$$
                         g_*/b>\mu-E/(1-E).                         \tag{1}
$$

## 1. The weighted intervals

As in RewardShift assume a shortest counterexample of $n$ steps with total reward greater than $X$. For the lifted translates $Z_i$ there we have $D(Z_{i+1}-Z_i)=e^{a_i}-1$. On each group of inputs use the maximum $Z_i$ of that group plus $X/D$ as comparison translate. The cost per step before the group discrepancies and motion of $Z$ is at most $\mu-\lambda+a+X/D$. We keep the penalty $e^{a_i}-1-a_i$ for the motion estimate.

For $n\ge2L-1$, cover the inputs $0,\ldots,n-1$ by all translates of the weights $w_j=(L-|j|)_+/L^2$. Keep the full translates with centers $L-1,\ldots,n-L$ and combine all earlier translates into one group and all later ones into another. Each input still has total weight one. A full group has mass one and discrepancy cost $\delta$ by RewardShift, Section 2. The combined weights on the left are nonincreasing, at most one and supported in the first $2L-2$ positions. They are sums of $w_j$ over a tail of indices. Use the opposite monotonicity on the right. Integrating over superlevel sets at the single comparison translate for each end costs at most $X_0$ per end. Hence the total discrepancy is at most
$$
                           (n-2L+2)\delta+2X_0 .
$$

For the edge between inputs $j-1$ and $j$, $1\le j<n$, bound the charge on $|e^{a_{j-1}}-1|/D$ as follows. For positive sign we count weights of inputs to the left of the edge from groups reaching to its right. The charge is at most $j$. When $j\ge2L$, it is at most $L-1$ by the count in RewardShift. Indeed the combined left group no longer reaches the edge, and every nonempty original translate in the right group reaches the final position. With negative sign use the same bounds at $n-j$. Therefore the penalty leaves at most $n\psi(s)$ and in addition at most
$$
  2\sum_{j=L}^{2L-1}\big(\psi(j/D)-\psi(s)\big)
     \le2L\int_1^2\big(\psi(sx)-\psi(s)\big)\,dx
     \le \frac{4Ls^2}{3(1-2s)} .                                   \tag{2}
$$
The last inequality integrates $\psi'(t)=t/(1-t)$ with the denominator bounded below by $1-2s$.

For $n<2L-1$ use one group with all weights one. Its discrepancy is at most $X_0$ and the trivial edge counts $j,n-j$ still give (2). The unused fixed discrepancy allowance is nonnegative since $X_0\ge2W\sqrt b$.

Substitution gives total reward at most $X$ in both cases. The potential and mass argument of RewardShift proves (1). $\square$

## 2. Numerical bound

On a nonzero stable cycle take
$$
       2^{23}\le b<3\cdot2^{22}.
$$
We have
$$
                             g_*/b>\lambda-.0244 .                 \tag{3}
$$
Use $K=104$, $W=1.74$, $L=\lfloor b/14\rfloor$ and $H=\lceil2\sqrt b\rceil$ in the incomplete-interval estimate (5) of RewardShift. Since $\ell\le b$, its harmonic sum has at most 887 terms. Use $X_0=C\sqrt b$ with
$$
       C=.667+1.74\left[\frac2\pi
               \left(\frac{H_{887}+1/2}{\sqrt2}+\frac12\right)
                          +\frac\pi6\right].
$$
Here $H_n$ denotes the harmonic number. The checks use $\sqrt b\ge2896$, $L>500000$ and the upper bound on $s$ at the lower radix endpoint. Positivity follows by [BinaryWidth, (2)](BinaryWidth.md). The total loss in (1) is below $.024368$.
