# A phase average at the speed-$b$ boundary

Let $D=b-1$, $s=s_b$ and $F(x)=x+s(x)$. Use a doubling cycle $(d_i)$ modulo $D$, represented in $[0,D)$ and started at any rotation. Let $\mu$ be the uniform measure on its fractions $d_i/D$ and put
$$
                    U=\sup_z\int\{z+x\}\,d\mu(x).
$$
Here braces mean fractional part. We have $1/2\le U\le1$, the lower bound by averaging in $z$. Consider the ordered upper comparison
$$
 x_{i+1}\le F(x_i)+a-s(i),\qquad
 x_i-i+a-1\equiv d_i\pmod D, \qquad |a|\le2b . \tag{1}
$$
Clocks are consecutive nonnegative integers and all states under consideration are nonnegative. The phase order is required even at an inequality step.

**Theorem.** Fix $0<\epsilon<1/4$. There is a constant $C_\epsilon$ such that for every sufficiently large $b$, uniformly over the cycles, if
$$
             a/b\le1-U-C_\epsilon b^{-1/4+\epsilon}, \tag{2}
$$
then no path of (1) from $o(P)$ reaches $bP-o(P)$ in at most $P$ steps along any sequence $P=b^h\to\infty$. The starting clock is arbitrary. At a fixed base all little-oh terms refer to the limit in $h$.

For a cycle of length at least $b^{3/4}$ this excludes such a passage for
$$
                           a\le b/2-O_\epsilon(b^{3/4+\epsilon}). \tag{3}
$$
The notation in (3) means that a sufficiently large constant times the indicated power is subtracted. At $a=\lceil b/2\rceil+8$ every exact start of fixed height at clock zero reaches $bP$ by clock $P+1$ by [SpeedB](SpeedB.md). In particular from a permitted fixed height the level $bP-o(P)$ is reached by clock $P$ (use the single-step gain at the end if needed). Thus in these long cycles the least integer coefficient allowing the stated near crossing is $b/2+O_\epsilon(b^{3/4+\epsilon})$. For coefficients below $-2b$ the invariant floor argument of [SpeedB, Section 1](SpeedB.md) excludes such growth even without phase conditions.

We use the weight argument of [PhaseSpeed](PhaseSpeed.md), but sum the changes on groups of clocks. In a group contributing a positive net increase the low state digits have a nearly constant translation relative to the phases. This lets us charge **one average of the units digit** to the whole group, including any decreases.

## 1. Weights and erased intervals

Put $r=\exp(-1/b)$, $L=\sum_{i=0}^D r^i$, $T=\lfloor b^{3/4}\rfloor$, $W=1000T$. Assume $W<b$ by taking $b$ sufficiently large. Erase the rows in
$$
                       [m b^k,m b^k+Wk),\qquad m,k\ge1 .
$$
A row $q$ represents $[bq,bq+b)$. Define $V(x)$ on the nonnegative real line by $V(0)=0$ and constant slope $r^{s(q)}/b$ on each retained row, zero on each erased row. In particular $V$ is nondecreasing.

Since $Wk<b^k$ for all $k\ge1$, the erased mass in $[0,bP)$ is at most
$$
          \sum_{k=1}^{h-1} Wk L^{h-k}= O(b^{-1/4})L^h .
$$
For each remainder below $Wk$ sum over the high prefix and bound its low weight by one. Thus $V(bP)\ge(1-O(b^{-1/4}))L^h$. An interval of $o(P)$ in either axis has unmodified weight $o_h(L^h)$ at fixed $b$, by covering it with at most two aligned blocks of a suitable power length. On the state axis this is applied to the row indices.

## 2. Controlling a group from its two ends

Take $1\le N\le T$ consecutive updates with clocks $i_0,\ldots,i_0+N-1$ in a single block of $b$ consecutive clocks aligned at a multiple of $b$. Use local indices $j=0,\ldots,N$ and set
$$
     Y_j=x_{i_0+j}/b,\quad q_j=\lfloor Y_j\rfloor,\quad
     w_j=x_{i_0+j}-bq_j .
$$
We need only consider $V(x_{i_0+N})>V(x_{i_0})$. Choose a retained row $q_*$ of least digit sum among those with positive length between the two endpoint positions. Set
$$
 z_j=Y_j-q_*,\qquad
 \gamma=\frac{s(q_*)-s(i_0)}b,\qquad
 A=a/b,\quad M=\max_{0\le j\le N}|z_j|.
$$
Thus $z_0\le1$, $z_N\ge0$ and
$$
          V(x_{i_0+N})-V(x_{i_0})
                \le r^{s(q_*)}(Y_N-Y_0). \tag{4}
$$

If $q_j<q_*$ and their highest differing place is $k\ge1$, there is a positive multiple of $b^k$ strictly above $q_j$ and at most $q_*$. Since $q_*$ is retained, $q_*-q_j\ge Wk$. In this case $s(q_j)-s(q_*)\le Dk$. If the highest difference is in the units digit, this digit sum difference is negative. For $q_j\ge q_*$ use $s(q_j)-s(q_*)\le q_j-q_*$. As the clock digit sum increases by one at each input of this group, (1) gives
$$
 z_{j+1}-z_j\le A+\gamma+w_j/b+(M+1)/W
                 \le 3+\max(0,\gamma)+(M+1)/W .
$$
The upper bound for a single increment controls both signs of $z_j$. Sum from $0$ to $j$ for the positive side, and from $j$ to $N$ for the negative side, using $z_N\ge0$. Consequently
$$
       M\le1+N(3+\max(0,\gamma))+(N/W)(M+1)
        \le 2N(5+\max(0,\gamma)). \tag{5}
$$
This argument does not assume that the intermediate values stay between the endpoints.

For $\gamma>12$ the ratio of (4) to $N r^{s(i_0)}$ is at most
$e^{-\gamma}(3+\gamma+(M+1)/W)$, which is less than $e^{-3}$ by (5), hence below $e^{A+U-1}$. For $\gamma<-12$ a positive net change is impossible by (5) and the first increment bound. Otherwise $M+1<W$. The differing-place case $k\ge1$ below $q_*$ is now impossible. We may consequently use
$$
                 Y_{j+1}-Y_j\le A+\gamma+w_j/b+O(T/b). \tag{6}
$$
For any group of size at most $T$, the estimates so far give a net increase at most $O(N r^{s(i_0)})$.

## 3. The low digits in a full group

Take $N=T$ and $|\gamma|\le12$. Let $\alpha_i=d_i/D$. By (1),
$$
           w_j\equiv d_{i_0+j}+i_0+1-a-q_*+j-(q_j-q_*)\pmod D .
$$
By (5) the last two terms have size $O(T)$. Thus, for a common shift $\theta=(i_0+1-a-q_*)/D$ and some $|\varepsilon_j|\le C T/b$,
$$
              w_j/D\equiv \alpha_{i_0+j}+\theta+\varepsilon_j\pmod1 .
$$
For a bound from above take $s_0=2CT/b>0$. Even at the endpoint $w_j=D$ one has
$$
                  w_j/D\le\{\alpha_{i_0+j}+\theta-s_0\}+2s_0 .
$$
Indeed the displacement from the shifted fraction to the input residue is strictly positive and at most $2s_0$. In the endpoint case wrapping occurs precisely at one.

The finite Fourier estimate in [RotationMargins, Section 2](RotationMargins.md) for a translated sawtooth gives
$$
           \frac1T\sum_{j<T}w_j/b\le U+O_\epsilon(b^{-1/4+\epsilon}).
$$
The cited sum has error $O_\epsilon(b^{1/2+\epsilon})$ before division, uniformly in the shift. Apply (6), (4) and
$$
                (A+U+\gamma)e^{-\gamma}\le e^{A+U-1}.
$$
The latter inequality follows by maximizing in $\gamma$. On any full group we have proved
$$
  V(x_{i_0+T})-V(x_{i_0})
  \le\big(e^{A+U-1}+O_\epsilon(b^{-1/4+\epsilon})\big)
                         \sum_{j<T}r^{s(i_0+j)} . \tag{7}
$$
Here $T r^{s(i_0)}$ and the weight sum differ by a relative $O(T/b)$. The large-$\gamma$ and nonpositive cases of Section 2 satisfy (7) as well.

## 4. Summation and the long-cycle case

Divide any string of at most $P$ clocks at the multiples of $b$ and within each part into groups of size $T$ and a remainder. Full groups use (7). In a clock block with prefix $q$ the remainder contributes at most $O(T r^{s(q)})$. The prefixes range over at most $P/b+1$ consecutive integers, of unmodified weight at most $L^{h-1}+1$ by reduction modulo $P/b$. Similarly all the clocks together have weight at most $L^h$. We obtain
$$
 V(x_{\rm end})-V(x_{\rm start})
      \le \big(e^{a/b+U-1}+O_\epsilon(b^{-1/4+\epsilon})\big)L^h .
$$
Comparison with Section 1 proves (2).

For a cycle of length $\ell$ the same finite Fourier calculation gives
$$
                         U\le \tfrac12+O_\epsilon(b^{1/2+\epsilon}/\ell).
$$
Indeed on the reduced odd denominator $m'$ of the phases, the average of a shifted fractional part over the full residue grid differs from $1/2$ by at most $1/m'$. Expand the sawtooth on that grid and use the complete-orbit bound (4) of RotationMargins at frequency zero in time and nonzero spatial frequencies. The coefficient sum with the square-root common divisor factor is $O_\epsilon(b^\epsilon)$. Since $\ell\le m'$, the grid error fits. This proves (3). $\square$

This bounds one crossing duration. It does not say that every limiting speed below $b$ is at most one at a noncritical coefficient, or that the first row repetition must avoid the interval of [RaisedCoefficient](../rivers/RaisedCoefficient.md). The [integer checks](verify_group_speed.py) verify the endpoint estimates, carry erasures and the shifted fractional-part inequality on finite data.
