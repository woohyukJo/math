# Time required to descend through a strip

For a doubling-invariant probability distribution $\mu$ on the circle use the decreasing functions $f_j$, the sign thresholds $p_j,q_j$ and the common limit $\Lambda$ of [RotationIteration](RotationIteration.md). Put
$$
 d_j=1+p_j-q_j,\qquad M_j(r)=-f_j(q_j+r)\quad(r>0).
$$
The number $d_j$ is the width of the known interval for $\Lambda$. The quantity $M_j(r)$ is nonnegative and nondecreasing in $r$. We prove, uniformly in the distribution,
$$
 \boxed{\quad d_j\le \exp\big(-(1/2-o(1))j^2\log j\big).\quad} \tag{1}
$$
The bound is one-sided. It is not an asymptotic equivalence. We use [GeometricThreshold](GeometricThreshold.md) to start the estimate.

## 1. The cost of crossing one integer level

For $0<R\le1$ put $m=M_j(R)$ and suppose
$$
 0<d_j+r<R,\qquad
 L=\log\frac R{d_j+r}>2\log(1+m).
$$
Then
$$
 M_{j+1}(r)\le\frac{\log(1+m)}{L-2\log(1+m)} . \tag{2}
$$

**Proof.** Consider a solution of the rotation rule for $f_j$ at parameter $a$ just above $q_{j+1}+r$. Write $\delta=a-q_j$. It is positive and at most $d_j+r+o(1)$ as $a$ decreases to that value. Indeed $q_j\le q_{j+1}\le1+p_j$. To lose an entire strip the path must first descend from an integer $k$ to $k-(R-\delta)$. Take the final departure from $k$ before the first such attainment. On this segment set
$$
 z=k-y+\delta,\qquad \delta\le z\le R .
$$
In the open strip the velocity argument is $q_j+\{t\}-1+z$. Thus $\dot z\le m$ and $\dot z\le0$ if $\{t\}<1-z$. On the integer level the derivative is zero almost everywhere on its level set, which is sufficient for the same estimates. The possible discontinuity at $q_j$ is why we use the strict inequality in the second estimate.

On any part of a unit period entered with $z=z_0$, the final value is at most $(1+m)z_0$. Indeed until local time $1-z_0$ the path cannot rise above $z_0$. To verify this strictly before that time use the derivative bound on a small interval just above $z_0$, and then use continuity. At most $z_0$ time units remain to gain at speed at most $m$. If the part starts later the same conclusion is immediate.

A segment of length $T$ intersects at most $T+2$ unit periods of positive length. Therefore
$$
 R\le\delta(1+m)^{T+2}.
$$
For $m=0$ this rules out the descent. Otherwise a full integer crossing takes at least $\log(R/\delta)/\log(1+m)-2$ time. A net decrease of $n$ units requires at least $\lfloor n\rfloor-1$ disjoint full crossings. Divide by the duration, take a long-time limit, then let $a$ decrease to $q_{j+1}+r$. The right-continuous convention proves (2). $\square$

## 2. Iterating the bound

From the area formula of RotationIteration,
$$
 d_{j+1}\le d_j M_j(d_j) \tag{3}
$$
when $d_j>0$, since the integral uses only arguments between $q_j$ and $q_j+d_j$ and $x/(1+x)\le x$ for $x\ge0$. If $d_j=0$ all later widths vanish, so assume throughout the following products that the widths are positive. By GeometricThreshold,
$$
 d_j\le2^{-j},\qquad M_j(1)\le3
$$
directly from $f_j(s)\ge-(s-L_0)_+$ with $L_0\ge0$ and $q_j\le3/2$.

**First improvement.** Use (2) with $R=1$ and $r=d_{j+1}$. Then $L\ge(j-1)\log2$ and $M_{j+1}(d_{j+1})=O(1/j)$. Consequently (3) yields
$$
 \log d_j\le-j\log j+O(j). \tag{4}
$$

**Second improvement.** Put $r_j=e^{-8j}$. By (4) we have $d_j\le r_j e^{-8}$ for all sufficiently large $j$. For $R=r_j$ and $r=r_{j+1}$ the denominator in (2) is at least
$$
 8-\log2-2\log4>4
$$
so $M_{j+1}(r_{j+1})\le M_j(r_j)/4$. Inserting the geometric decay in (3) gives $d_j\le e^{-c j^2}$ eventually, with an absolute $c>0$, for example $c=1/4$.

**Final improvement.** Use $r_j=\exp(-j^2/8)$ instead. Again $d_j\le r_{j+1}$ for all sufficiently large $j$. At $R=r_j$ and $r=r_{j+1}$ the denominator in (2) is at least $(2j+1)/8-\log2-2\log4$. Thus
$$
 M_{j+1}(r_{j+1})\le (C/j) M_j(r_j)
$$
for a fixed constant $C$ and all sufficiently large $j$. This gives $\log M_j(r_j)\le-j\log j+O(j)$ whenever the logarithm is finite. The same estimate from above holds with $d_j$ in place of $r_j$. Summing (3) now proves
$$
 \log d_j\le-\tfrac12 j^2\log j+O(j^2),
$$
which implies (1). Each threshold on $j$ was independent of $\mu$. $\square$

## 3. Finite bounds by integer recursion

For a uniform finite statement one can use the following two integer bounds:
$$
 d_j\le2^{-m},\qquad
 \frac{1}{\log(1+M_j(2^{-k}))}\ge z_k/100\quad(0\le k\le m).
$$
An infinite reciprocal is allowed. Initially $m=0$, $z_0=70$ since $\log 4<1.4$ and $M_j(1)\le3$ at every level. The area formula improves (3) to
$$
 d_{j+1}\le d_j\,\frac{M_j(d_j)}{1+M_j(d_j)}
          \le d_j\log(1+M_j(d_j)).
$$
Thus we may add $\max(1,\lfloor\log_2(z_m/100)\rfloor)$ to $m$, where the one uses GeometricThreshold.

For the new $z_k$ put $v=\min(k,m)$ using the **old** $m$. For every $0\le l<v-1$ take $r=2^{-k}$ and $R=2^{-l}$. The logarithm of the length ratio in (2) is at least $(v-l-1)\log 2$. Since $\log(1+x)\le x$, the reciprocal of (2) gives the valid new lower integer
$$
 \left\lfloor \frac{69}{100}(v-l-1) z_l \right\rfloor-200 .
$$
If this value is positive, the denominator condition of (2) holds. Otherwise it is discarded. Take the largest result or 70, whichever is greater. Only $0.69<\log2<0.70$ is needed.

The [integer calculation](verify_rotation_contraction.py) yields the following cycle-independent guarantees.

| Number of iterations $j$ | 8 | 12 | 16 | 20 | 24 | 32 | 40 | 48 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Certified $m$ in $d_j\le 2^{-m}$ | 8 | 12 | 17 | 28 | 54 | 225 | 665 | 1458 |

The table bounds the **width** for the limiting comparison operator. It does not evaluate either endpoint for a particular measure or supply a finite bound on the starting radix. No numerical extrapolation is used for (1).

The [shrinking-margin consequence](FasterMargin.md) uses (1) to reduce the number of scales in transferring the rotation estimate to integer comparisons.
