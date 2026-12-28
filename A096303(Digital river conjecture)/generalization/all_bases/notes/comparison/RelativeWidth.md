# Relating the first width to the fast coefficient

**Status.** Uniform inequalities at fixed radices. They allow the order of the comparison and the desired accuracy to be chosen together. The proof does not search over phase cycles.

Fix a nonzero stable doubling cycle of length $\ell$ modulo $D=b-1$. Write $x_i$ for the fractions of its representatives divided by $D$, $\mu$ for their uniform measure and $R=\lceil\log_2 D\rceil$. Use the notation
$$
  H=\tfrac12\operatorname{avg}\|x_i\|,\qquad
  \lambda=\min_z\operatorname{avg}\{z-x_i\}=1-\sup_z\operatorname{avg}\{z+x_i\},
                \qquad \omega=\lambda+\Lambda(\mu).
$$
Here $\Lambda$ denotes the limiting sign threshold of [RotationIteration](RotationIteration.md). Let $d_j=1+p_j-q_j$ be the widths in [EightRotations](EightRotations.md). The indices of the first fast coefficients $g_i$ below refer to minimal rotation orbits.

**Theorem.** For $2^{128}\le b<2^{256}$,
$$
 \begin{gathered}
        \omega\ge\max\{1/(2R),d_1/3\},\qquad
                d_6\le\min(2^{-13},3\omega/2048),\\
        g_i/b>\lambda-2^{-14}\quad\text{on every orbit},\\
        \ell>b\,2^{-38}\quad\Longrightarrow\quad \omega>0.43 .      \tag{1}
 \end{gathered}
$$
The upper restriction on $b$ is for convenience, as [EffectiveTail](../rivers/EffectiveTail.md) already covers larger bases.

## 1. The first width

First, on any cycle,
$$
                         \lambda\ge\min(3H/2,1/6).                  \tag{2}
$$
Take a minimizing $z$ from the cycle. If $z\le1/2$, [BinaryWidth, Section 1](BinaryWidth.md) gives $\lambda=z+\Pr(z<x_i<1/2)$. Only $z\le1/4$ needs attention. Write $p=\Pr(z<x_i<1/2)$. We have $H=\operatorname{avg} x_i\mathbf1_{x_i<1/2}$ since $\operatorname{avg}x_i=\Pr(x_i>1/2)$. In a run of zeros the low fractions at most $z$ sum to at most $2z$ by doubling. Each such run ends with a fraction greater than $1/4$, since no fraction here is dyadic. Hence $H\le(1/2+2z)p$. Thus
$$
         \lambda\ge z+2H/(1+4z)\ge\min(2H,1/4).
$$
For $H\le1/8$ the last inequality follows by monotonicity in $z$ and otherwise by using $H=1/8$.

If $z>1/2$, write $\eta=1-z$, and use the gaps between positive steps of [BinaryWidth, Section 2](BinaryWidth.md). There $u=\lambda+\eta\ge2H$ and $u\ge1/k$ with $k=\lceil\log_2(1+1/\eta)\rceil$. For $\eta\ge1/15$ we already have $\lambda\ge1/6$. For $k\ge6$ use $\eta<1/(2^{k-1}-1)\le1/(4k)\le u/4$. For $k=5$ the same bound $\eta\le u/4$ holds at $\eta\le1/20$. Otherwise a gap of length five ending in a step of size one leaves value at least $31\eta-1>1/2$ in the recurrence of that note. The next step is positive. Pairing these gaps with their successors gives $u\ge1/4$, since shorter gaps cost at least one and a five ending in two costs two. Now $\lambda\ge1/4-1/15>1/6$. This proves (2).

Set $g=1-q_1$, $\theta=p_1$, $J=H/(1+2H)$. By Section 1 of EightRotations, $g\le J-\theta/2$ and $d_1\le J+\theta/2$. Hence
$$
               \omega\ge\lambda-g\ge\lambda-J+\theta/2.
$$
For $H\le1/9$ we have $\lambda-J\ge H/2$. For larger $H$, use $J\le1/8$ and $\lambda-J\ge1/24\ge J/3$. Thus $\omega\ge d_1/3$. The lower bound $1/(2R)$ follows from BinaryWidth, (1), since $R\ge128$.

For completeness the width enclosure of EightRotations scales **proportionally** to $d_1$. Let $w_j$ be its successive upper bounds from $w_1=\lceil13S/72\rceil/S$ at $S=2^{112}$. The true function $G_j$ there is concave with $G_j(0)=0$, since the integrand is nonincreasing. At $d_j\le w_j$ the loss ratio $1-G_j(d_j)/d_j$ is at most $1-G_j(w_j)/w_j$. For $d_j=0$ the claim is immediate. Therefore by (4) of that note, using the lower integral at $w_j$ and rounding up,
$$
                     d_{j+1}\le d_j w_{j+1}/w_j .
$$
The [integer check](verify_relative_width.py) gives $2048 w_6<w_1$ and $w_6<2^{-13}$. This proves the first line of (1).

## 2. Short blocks in the potential for the fast comparison

Write $P=2^{128}$. On any consecutive interval of phases, the deviation of the sum of $\{z-x_i\}$ from its length times the full-cycle mean is bounded by
$$
          E=\sqrt b(1+\log b)^2\,2^7 b^{1/64}
                   \le 2^{-42} b .                                 \tag{3}
$$
This is the fractional-part argument in [EffectiveScales, Section 3](EffectiveScales.md), without the additional telescoping term. The divisor product there holds at every denominator. For the last inequality use $(1+\log P)^2<2^{13}$, and $(1+\log b)^2 b^{-31/64}$ is decreasing from $P$ onwards.

Apply the graph of [FastMoment, Section 1](FastMoment.md) with
$$
                  \mu_0=\lambda-2^{-15},\qquad T=\lfloor b/2^{18}\rfloor.
$$
Here $0<\mu_0\le1/2$ by BinaryWidth, (2), and averaging in $z$. In (6) of FastMoment use $\mu_0$ in place of $\mu$ and $1/10$ in place of $1/5$. The two optimized bounds there suffice at $l=0,2$ even for the enlarged upper endpoint $1/2$, and their slopes still suffice. Thus if a path of length $T$ has positive total reward, its row jumps satisfy
$$
                       \sum_{i<T}|l_i-1|\le5T+4.
$$
The lifts of the translates $z_i$ have span at most $(5T+4)/D$. At their maximum $z$ we have $u_i\ge\{z-x_i\}-(5T+4)/D$. The average reward is at most
$$
          \mu_0-\lambda+E/T+(5T+4)/D<0 ,
$$
using $T\ge b/2^{19}$ and $(5T+4)/D<6/2^{18}$. This is a contradiction. Splitting any path into whole blocks and a remainder gives total reward at most $T/2$.

Use the same potential and mass calculation as FastMoment, Sections 3–4, with range $M=\lceil T/2\rceil+1$ and $A=M+3+\lceil\log(M+1)\rceil\le T$. The large-jump bound there needs only $\mu_0\le1/2$. With mass loss $E'=A/b+4(A+1)/b^2$, we have $bE'/(1-E')<2T$. Thus
$$
              g_i>b\mu_0-2T>b(\lambda-2^{-14}) .
$$

## 3. If the period exceeds $b/2^{38}$

In the full-cycle average only the spatial Fourier expansion is needed. With $m$ the reduced denominator, the grid error is at most $1/m$ and the centered part has magnitude at most
$$
          \sqrt b(1+\log b)\,2^7 b^{1/64}/\ell .
$$
The total is less than $1/512$, by $m\ge\ell>b/2^{38}$, $1+\log P<2^7$ and the same monotonicity as in (3). In particular $\lambda\ge1/2-1/512$, and the initial velocity satisfies $|f_0(s)-(1/2-s)|\le1/512$ everywhere, including one-sided limits.

Let $\delta=1/512$. The reciprocal-speed integral starting at $0.07$ is at least
$$
       \int_{0.07}^{1.07}\frac{ds}{1/2+s+\delta}>1 .
$$
Thus $\theta\ge0.07$. By [UnitRotation](UnitRotation.md),
$$
        g=\tfrac12-\int_{1/2}^{1+\theta}\frac{ds}{1-f_0(s)}
             \le\tfrac12-\log\frac{1.57+\delta}{1+\delta}<0.06 .
$$
Now $\Lambda\ge-g$ proves the last line of (1). $\square$

The [checks](verify_relative_width.py) include the scalar width, the gap alternatives and the estimates at the first binary order. They use no list of nonzero phases.
