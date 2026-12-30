# A bound for the phase mean from reflection

**Status.** Hand proof for every finite nonzero doubling orbit. This estimate does not require a factorization of its denominator or an ordering of its phases.

Let $m>1$ be odd, let $a$ be a unit modulo $m$, let $H=\langle 2\rangle$ in the units modulo $m$ and put $\ell=|H|$. Write $\alpha$ for the random fraction obtained from a uniform element of $aH$ in $[0,m)$ by dividing by $m$. Define
$$
 f(z)=\mathbb E\big(\alpha-\lfloor z+\alpha\rfloor\big),\qquad
 e(z)=f(z)-(1/2-z)=\mathbb E\{z+\alpha\}-1/2,\qquad
 d=\sup_z|e(z)|.
$$

**Theorem.** We have
$$
            \boxed{\qquad 8d^3\le m/\ell^2.\qquad}                  \tag{1}
$$
In particular, with $m\mid b-1$ and $P=b/\ell$, one can use $d\le(P^2/b)^{1/3}/2$ at every radix. The two estimates needed in [ReturnMoments](ReturnMoments.md) are
$$
 \|e\|_2^2\le \frac m{12\ell^2},\qquad
      \min_x\mathbb E\{x-\alpha\}\ge\frac12-d ,
$$
where the norm is over one period. The second follows by reflection of the argument and use of the one-sided limits at jumps.

## 1. The sign of a frequency

Write $T(k)=\mathbb E\exp(2\pi\mathrm i k\alpha)$. On each orbit $C$ of multiplication by two among **all** residues modulo $m$ the value of $T$ is constant, say $T_C$. Let $r_C=\ell/|C|$. By orthogonality on the residue group,
$$
   \sum_C\frac{|T_C|^2}{r_C}=\frac m{\ell^2},\qquad
   \int_0^1 e(z)^2\,dz
       =\frac1{4\pi^2}\sum_{k\in\mathbb Z\setminus\{0\}}
                         \frac{|T(k)|^2}{k^2}.                      \tag{2}
$$
The latter identity is Parseval applied to the mean of the translates of the centered fractional part. Its nonconstant coefficients before translation have modulus $1/(2\pi|k|)$.

Put $g=\gcd(k,m)$ for any representative of $C$. Multiplication by $k$ on $H$ has image $C$ and each fiber has size at most $g$, so $r_C\le g$. In particular
$$
 r_C\sum_{k\ne0,\ k\bmod m\in C}\frac1{k^2}
          \le \frac{2}{g}\sum_{k\ge1}\frac1{k^2}.
$$
This includes the zero residue with $g=m$. Equation (2) gives the general mean square bound above.

If $-1\notin H$, every unit orbit $C$ is disjoint from $-C$. For every positive integer $k$ at most one of $k,-k$ can lie in this orbit. Hence the displayed bound for $g=1$ improves to $\sum_{k\ge1}k^{-2}$. At nonunits $g\ge3$ and the original bound already suffices. Thus
$$
                -1\notin H\quad\Longrightarrow\quad
                        \|e\|_2^2\le\frac{m}{24\ell^2}.             \tag{3}
$$
The estimate holds uniformly over numerators and includes frequencies having a shorter projected period.

## 2. The sign of a deviation

We have $e(z)-e(z-u)\le u$ for $u\ge0$. If $e(z)\ge h>0$ the positive part of $e$ has squared integral at least $\int_0^h(h-u)^2du=h^3/3$, using the interval to the left. For a value at most $-h$ use the negative part and the interval to the right. Pass to a supremum in either case. The intervals have length at most $1/2$.

When $-1\notin H$, one such bound and (3) give (1). When $-1\in H$, the distribution of $\alpha$ is invariant under reflection. The function $e$ is then odd almost everywhere. Its positive and negative parts have equal squared integral, so $\|e\|_2^2\ge2d^3/3$. The general bound in (2) gives (1) again. $\square$

In the nonsymmetric case the argument of [ReturnMoments, Section 1](ReturnMoments.md) may also be applied to (3) to exploit the zero integral of $e$. Inequality (1) has the advantage of one formula in both cases.
