# Short failure runs and orbit-dependent weights below $2^{18}$

**Status.** Conditional entrance theorem. The finite part of the run bound is in [orbit_streaks.c](orbit_streaks.c). Run [the checker](verify_compact_entrance.py) with `python -B verify_compact_entrance.py --grid --jobs 15` here. Its default operation tests only the weight inequalities.

For $128\le b<2^{18}$ use the notation and hypotheses before Section 1 of [HarmonicEntrance](HarmonicEntrance.md), including its size bounds and the common early exit at $C$. Thus $c_i,g_i$ are the finite-peak and first speed-$b$ coefficients, $c=\min c_i$ and $g_*=\min g_i$. Use $G$ for the number of rotation orbits and put
$$
                 N=\min(G,49),\qquad U=C-c+N+3 .
$$
For any row of the following table take $\sigma$ equal to the third entry divided by 1000. If
$$
  \boxed{\quad 15\le b\lambda_0,\quad 0<\lambda_0\le1/q,\quad
       \log(1+1/\lambda_0)\le\lambda_0(g_*-C),\quad
                       \lambda_0 U\le\sigma,\quad}                  \tag{1}
$$
all starts on the given label meet for every nonnegative fixed drift. The proof uses $j$ and the point $u$ in the same row.
$$
\begin{array}{rrrr|rrrr}
 q&j&1000\sigma&1000u&q&j&1000\sigma&1000u\\\hline
 160&7&710&248&2000&32&909&460\\
 256&9&773&316&2500&37&916&468\\
 400&13&819&361&3000&43&921&473\\
 512&14&840&385&4000&53&929&480\\
 768&17&867&415&5000&61&934&485\\
 1000&20&880&430&6000&72&938&489\\
 1250&23&891&442&8000&89&943&494\\
 1600&27&900&452&10000&107&947&497
\end{array}
$$

## 1. Testing the length of a failure run

Use the necessary conditions of [CircularReturns, (1)](CircularReturns.md) and [BinaryReturns, Section 2](BinaryReturns.md). A failure of meeting under the entrance hypotheses below would require a run of $N$ failed tests on successive rotation orbits. When $N=G$ the circular theorem in CircularReturns rules this out, including the requirements at the closing edge and on the preceding phases. We now rule out even the following necessary conditions if $G>49$.
$$
       6\le\gamma_i\le L+2,\qquad
       \gamma_{i+1}\ge\gamma_i-1,\qquad
       x\le\gamma_i\quad\text{or}\quad 2x-D+1\ge\gamma_i
                                                        \quad(x\in\mathcal P_i).
                                                                    \tag{2}
$$
Here $D=b-1$, $L$ is the largest low representative in the cycle, and $\mathcal P_i$ is the whole $i$th orbit. The transition is imposed only inside the proposed string of 49 terms.

Each of 32 independent parts uses one residue of $b$ modulo 32. Let $m$ be the odd part of $D$. If $m=1$ there is no nonzero label. For any integer $l>0$ let $S(l)$ be its largest divisor supported on the primes of $b$. The program computes this by repeatedly dividing out the gcd with $b$ and taking the quotient of the original integer by the result. Since every possible period $\ell$ divides $\operatorname{ord}_m(2)$ and $G=S(\ell)$, discard radices with $S(\operatorname{ord}_m(2))\le49$.

At each remaining radix partition the multiples of $D/m$ strictly between zero and $D$ into doubling cycles. On a cycle with $G>49$ collect the representatives by index modulo $G$. For each group start with $[6,L+2]$. A representative $x$ with $2x\le D+3$ imposes the lower bound $x$, since $2x-D+1\le4$. One with $2x>D+3$ imposes the upper bound $2x-D+1$, since $L\le(D-1)/2$. Take the intersection for the entire group. Any initial upper bound $\lfloor(D+3)/2\rfloor$ in the calculation is reduced to $L+2$ in the final test.

Start at each group with its smallest possible value. At every subsequent group take the greater of its own lower bound and the preceding value minus one. This gives the smallest value compatible with all previous conditions by induction. Stop if it exceeds the upper bound. No 49-step string survived. The maximum length was 48, attained at $b=114690$ from representative 107524. The calculation after the first filter used 12,174 radices, 1,459,478,316 stable nonzero residues, and 774,321 cycles with $G>49$, testing 141,568,106 starting indices. Array indices are bounded by $b$, the order calculations use [the same sieve and modular powers](../comparison/phase_orbits.h) as PhaseGrid, and total counts use unsigned 64-bit integers.

## 2. The weight adjustment

Apply [OrbitWeights](OrbitWeights.md) with the following changes. The preliminary weight $\exp(-2\lambda_0)$ still has digit sum $L_{\exp(-2\lambda_0)}>(1-e^{-30})/(2\lambda_0)>e^2$ in its notation. This supplies the first unit coefficient $a_i$ and its record properties. Set
$$
 z_0=\lambda_0(C-a_i),\quad m'=a_i-c_i,\quad
 \lambda=\lambda_0/(1+z_0/11),\quad r=e^{-\lambda},\quad
                    \mu=\lambda m' .
$$
The adjustment is valid since $\log(1+1/\lambda_0)+1+z_0/11<11$ by $b<2^{18}$. The same argument as in Section 1 there gives $p_r\le g_i-a_i$ and $b\lambda\ge 15\cdot11/12>\log q+4$.

Put $H=\sum_{i=1}^j1/i$ and use
$$
        t=\frac{m'+2j}{1+H},\quad y=e^{-1/t},\qquad
              k=\lceil .694 t\rceil+2,\quad W=2k+4 .
$$
Then $t>3$, $\lambda t\le(\sigma+2j/q)/(1+H)<1$ and $\log(2j)-H>.01$, so $m'<p_y\le p_r$ as in HarmonicEntrance. The two extra cells in $k$ give
$$
  \frac1{L_y}+2y^k\le \frac1{t(1-e^{-13})}+\frac1{1+2/t}<1 .
$$
Also $\lambda W<.38$ and $\lambda(m'+2)<1$, hence $r^W+r^{m'+2}>1+r^b$. Thus the delayed bound of OrbitWeights, Section 2, holds. The proof there uses only its increment bound, these inequalities and compactness at the fixed radix.

## 3. The crossing calculation

Suppose the forbidden early crossing of OrbitWeights, Section 3, occurs. The two bounds (5) and (6) there apply with our $q,j$. Indeed $q\ge160$, $5\le j\le q/20$, $\lambda U\le1$ and $b\lambda-\lambda U-2\lambda>\log q+1$, as required for the shifted terminal argument. Write
$$
  A=1+\log j+.98/q-(j/q)(4+\log(q/j)),\qquad
           D(\mu)=.6615+5\mu/8-2.02/q .
$$
Since $N+3\le52$ and $W\le1.388t+10$, the affine comparison in Section 4 there would give
$$
 \max\left\{\frac{A+\mu}{1+H},\
             \frac{A+\mu+(H-1)D(\mu)}{2H}\right\}
 \le\frac{\sigma(11+\mu+52/q)}{11+\sigma}
             +\frac{.694(\mu+2j/q)}{1+H}+\frac{4.5}{q}.
$$
The first lower bound exceeds the right side on $[0,u]$ and the second does so on $[u,1]$. The rational checks at the four endpoints give slack greater than $.0015$. This excludes the crossing.

The remaining passage to the physical orbits is [HarmonicEntrance, Section 4](HarmonicEntrance.md), as in OrbitWeights. Its bounds $W+U+2<b$, $U<.139b$ and $g_*-C>2U$ follow from the estimates above. It supplies precisely the run ruled out in Section 1. $\square$
