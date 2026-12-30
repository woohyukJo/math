# Paying for a moving translate with the jump penalty

**Status.** Uniform hand bound for the fast comparison. No interval of bases or phase list needs to be checked numerically. It applies to arbitrary signed jumps on the reward graph. In particular it allows us to omit the fast test on a whole family of long cycles.

Let $b\ge2^{22}$, $D=b-1$, and let $\alpha_i$ be the fractions of any nonzero stable doubling cycle, taken in doubling order. Put $\ell$ equal to its period, $P=b/\ell$ and
$$
          \lambda=\min_{y\in\mathbb R}\operatorname{avg}_i\{y-\alpha_i\}.
$$
Write $g_*$ for the least first coefficient of speed $b$ on the minimal rotation orbits, as in [FastLines](FastLines.md).

**Theorem.** One has
$$
                           g_*/b>\lambda-.0161 .                     \tag{1}
$$
The estimates below also give a variable bound. The point of the proof is that the derivative of a phase primitive multiplies the change of translate. The graph charges a convex penalty for that change. Their combination only costs the **square** of the derivative, up to a bounded factor.

## 1. A primitive and its derivative

Let $K_h$ be the triangular density of radius $0<h\le1/16$ of [PrimitiveAverage](PrimitiveAverage.md), and set
$$
       p(x)=\int K_h(s)\{x+h+s\}\,ds-h\le\{x\}.
$$
Indeed a wrap only lowers the value. Thus the mean $\bar p(y)=\operatorname{avg}_j p(y-\alpha_j)$ satisfies $\bar p(y)\ge\lambda-h$. Define $B(t,y)$ to be the mean-zero periodic primitive in $t$ of
$$
        p(y-\alpha_{\lfloor bt\rfloor})-\bar p(y).
$$
Its period is $1/P$. Write $B_i(y)=B(i/b,y)$, so the displayed difference on input $i$ is $b(B_{i+1}(y)-B_i(y))$.

For any $a>0$ set
$$
    L(a)=1.5+\max(0,\log(1/(\pi a))),\qquad
                   W=L(h)/\pi .
$$
For arbitrary $u,t_0>0$ the following bounds hold, with $r_i=(b/D)\sup_y|\partial_y B_i(y)|$:
$$
 \begin{aligned}
 |B(t,y)|&\le U=u/3+W L(Pu)/(\pi\sqrt b),\\
 r_i&\le V=\frac bD(1/h-1)
          \left(2t_0/3+L(Pt_0)/(\pi\sqrt b)\right),\\
 \operatorname{avg}_i r_i^2&\le V_2=
                      \left(\frac bD\right)^2\frac{(1/h-1)^2}{12b}.
 \end{aligned}                                                       \tag{2}
$$

To prove these bounds use the mean-zero time primitives $W_k$ in (4) of PrimitiveAverage with the phase sign reversed. Put $w_k=(\sin(\pi kh)/(\pi kh))^2$. The paired spatial weights for the primitive and its derivative are respectively $w_k/(\pi k)$ and $2w_k$. They sum to at most $W$ and exactly $1/h-1$, respectively. For the first sum use
$$
          \sum_{j\ge1}\min(1,(\pi aj)^{-2})/j\le L(a),
$$
by bounding the first term by one and integrating from one to infinity. The derivative series is absolutely and uniformly convergent. Smoothing $W_k$ in time by a triangular density of radius $t_0$ costs at most $2t_0/3$ by the bound two on its derivative. Its Fourier coefficients at nonzero multiples $v$ of its fundamental frequency $p_k\ge P$ are at most $1/(2\pi |v|\sqrt b)$ in magnitude by the reduced-period argument in PrimitiveAverage. Time smoothing multiplies them by at most $\min(1,(\pi v p_k t_0)^{-2})$. This proves the middle line of (2). For the first line smooth $B$ itself with radius $u$. Its time derivative is bounded by one since the range of $p$ has length at most one. This pays $u/3$ just once for all spatial frequencies.

For the last line of (2) use the discrete mean square on a period. If the reduced period at $k$ is $n>1$ and the reduced modulus is $m_k$, the mean square of the mesh values of $W_k$ is at most
$$
   \frac{m_k}{n^2b^2}\sum_{v=1}^{n-1}\frac1{|1-\mathrm e(v/n)|^2}
       =\frac{m_k(n^2-1)}{12n^2 b^2}\le \frac1{12b}.
$$
Indeed differencing on the mesh multiplies the coefficient by $\mathrm e(v/n)-1$, and the normalized complete sum is at most $\sqrt{m_k}/n$. The mean on the mesh agrees with the continuous mean by piecewise linearity. The sum identity follows by applying discrete Parseval to $j-(n-1)/2$, $0\le j<n$. At period one the primitive is zero. Take the pointwise absolute majorant of the spatial derivative and use the triangle inequality for the discrete quadratic norm. This proves (2).

## 2. Summation along the path

Suppose $V<1$, and put
$$
       Z=\left(\frac12+\frac V{3(1-V)}\right)V_2,\qquad
           X\ge 2bU+\ell Z,\qquad \mu=\lambda-h-Z-X/D .
$$
For $0<\mu\le1/2$ the total reward on any finite path in the graph of [RewardShift, Section 1](RewardShift.md) is at most $X$.

Indeed let a shortest counterexample have $n$ inputs, units digits $w_i'$ and signed jumps $J_i$. Write
$$
 a_i=(J_i-w_i')/b-\mu,\quad u_i=1-w_i'/b,\quad
 G_i=J_i/b-\exp(a_i)=\mu-u_i-(\exp(a_i)-1-a_i).
$$
The reward sums $S_i=\sum_{j<i}G_j$ before those inputs lie in $[0,X]$ by minimality. For the lifted translates $z_i\equiv\alpha_i-w_i'/b\bmod1$ of RewardShift, put
$$
           y_i=z_i+(X-S_i)/D,\qquad
              D(y_{i+1}-y_i)=\exp(a_i)-1 .
$$
Then $u_i\ge\{y_i-\alpha_i\}-X/D\ge p(y_i-\alpha_i)-X/D$. Sum the identity defining $B_i$ along this path. Only two boundary terms and the changes of the translate remain, giving
$$
 \sum_{i<n} u_i\ge n(\lambda-h-X/D)-2bU
                         -\sum_{i=0}^{n-2}r_{i+1}|\exp(a_i)-1|.
$$
For $0\le r\le V$,
$$
 r|\exp(a)-1|-(\exp(a)-1-a)
       \le-r-\log(1-r)
       \le r^2\left(\tfrac12+\frac V{3(1-V)}\right).
$$
The first inequality maximizes on the two sides of $a=0$, and the second follows by the logarithm series. The sum over $n-1$ indices is bounded by $(n+\ell)Z$ by padding to whole periods in (2). Discarding the last nonnegative penalty gives
$$
      \sum_{i<n}G_i\le n(\mu-\lambda+h+X/D+Z)+2bU+\ell Z\le X.
$$
This contradiction proves the reward bound. Thus $g_*/b>\mu-E/(1-E)$ with $E$ from RewardShift whenever $E<1$.

## 3. Explicit parameters

Take $h=1/200$, $u=1/1200$, $t_0=1/4000$. At $P\ge1$ and $\sqrt b\ge2048$ the bounds (2) give
$$
 U<.002361,\quad V<.301,\quad V_2<.000787,\quad Z<.000507 .
$$
For example use $\pi>3.14159$ and the upper bounds $4.1536,5.9454,7.1494$ on the logarithms of $200/\pi,1200/\pi,4000/\pi$ respectively. Thus $X=.00524b$ works. In the potential of RewardShift one has $E\le X/b+(10+\log b)/b<.00525$. Also $X/D<.005241$. If $\mu>0$ these estimates give (1). Otherwise $\lambda\le h+Z+X/D<.0161$, and $g_*\ge2$ by [FastLines](FastLines.md). $\square$
