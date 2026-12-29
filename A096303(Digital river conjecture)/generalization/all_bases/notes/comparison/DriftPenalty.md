# Paying for the motion of the translate in the fast comparison

**Status.** Fixed-base hand estimate with [arithmetic checks](verify_drift_penalty.py). The estimate keeps the error term from the tangent inequality for the exponential. It pays for the part of a translation caused by a jump of nonoptimal size.

Let $2^{28}\le b<2^{34}$, $D=b-1$, and let $\alpha_i=d_i/D$ run through a stable nonzero doubling cycle of length $\ell$. Put $P=b/\ell$ and $\lambda=\min_z\operatorname{avg}_i\{z-\alpha_i\}$. On every rotation orbit write $g$ for the first coefficient of a line of speed $b$ as in [FastLines](FastLines.md). Then
$$
 \boxed{\quad g/b>\lambda-
 \begin{cases}
    0.026 & \lambda\ge0.45,\\
    0.60/P+64/b & \lambda\ge0.40,\ P\ge32,\\
    0.80/P+64/b & P\ge128 .
 \end{cases}\quad}                                                \tag{1}
$$
Each applicable row gives a bound.

## 1. The translate

Use the graph of [FastMoment](FastMoment.md). Write $0\le w_i<b$ for the units digit, $J_i\equiv1+d_i\bmod D$ for the jump, $w_{i+1}\equiv w_i+J_i\bmod b$ and $u_i=1-w_i/b$. Take the translate
$$
          z_i=\alpha_i-w_i/b\bmod1,\qquad
          z_{i+1}-z_i=(J_i/b-1)/D
$$
on a real lift. Indeed $D\alpha_i=d_i$ and the residues double. Then $u_i\ge\{z_i-\alpha_i\}$. At trial parameter $0<\mu\le1/2$ put
$$
       a_i=(J_i-w_i)/b-\mu,\qquad
       G_i=J_i/b-\exp(a_i)=\mu-u_i-(e^{a_i}-1-a_i).
$$
Thus the translate varies according to $D(z_{i+1}-z_i)=a_i+\mu-u_i$.

Take a symmetric probability distribution on integer shifts $j$ of absolute value at most $R$, with $\mathbb E|j|\le B_0$. Assume for all $i,z$ that
$$
                    \mathbb E_j\{z-\alpha_{i+j}\}
                             \ge\lambda-\epsilon .
$$
For a path of length $n$ extend the translates constantly past the endpoints of the list of inputs. Use the largest translate in the window at each $i$, as in [SlidingAverage, Section 3](SlidingAverage.md). The loss in removing the probability weights is at most $B_0$ on the whole list. Along the edges, positive translate increments are charged at most $R-j$ times and absolute negative increments at most $R+j$ times for each $j$. Averaging gives
$$
       \sum_{i<n}u_i\ge n(\lambda-\epsilon)-B_0-
                          \frac R D\sum_{i<n}(|a_i|+1-\mu).
$$
For $0\le t=R/D\le1/2$ we have $t|a|-(e^a-1-a)\le t^2$. Maximize over the two signs, obtaining $(1\pm t)\log(1\pm t)\mp t$ with second derivative at most two. Hence
$$
          \sum_{i<n}G_i\le
              n\big(\mu-\lambda+\epsilon+t(1-\mu)+t^2\big)+B_0.    \tag{2}
$$
The estimate is uniform in $n$, including paths starting and ending inside a phase period.

## 2. Two distributions of shifts

For the last two rows of (1), use a centered full period as in SlidingAverage, Section 1. This gives $\epsilon=0$, $R\le\ell/2$, $B_0=\ell/4$ and $t\le0.501/P$. Take $\mu=\lambda-0.34/P$ and $\lambda-0.54/P$, respectively. The last choice is positive by [BinaryWidth, (2)](BinaryWidth.md). Both make the linear term of (2) negative.

In the first row use triangular probabilities with $L=\lfloor b/80\rfloor$, $R=L-1$, $B_0=L/3$. By the fixed-translate proof of (4) of SlidingAverage we may take $\epsilon=0.001+2.5\sqrt b/L$. The weight estimate there uses only the smoothing length and the bound on the nonconstant Fourier coefficients. It is valid in the present range. At $\mu=\lambda-0.021$ the bracket in (2) is negative since
$$
       0.001+2.5\cdot81/\sqrt b+(1.002/80)\cdot0.571+(1.002/80)^2<0.021 .
$$

In both cases the supremum of the reward over finite paths gives the potential in [FastMoment, Sections 3–4](FastMoment.md) with $M=\lceil B_0\rceil+1$. The passage calculation there only needs $\mu\le1/2$ for the estimate on large jumps, as in [RelativeWidth, Section 2](RelativeWidth.md). It yields
$$
  g/b>\mu-\frac E{1-E},\qquad
  E=\frac{A}{b}+\frac{4(A+1)}{b^2},\qquad
  A=M+3+\lceil\log(M+1)\rceil .
$$
Since $E\le(B_0+36)/b$, its cost is below $0.005$ in the first row and below $0.26/P+64/b$ on complete periods. This proves (1). $\square$
