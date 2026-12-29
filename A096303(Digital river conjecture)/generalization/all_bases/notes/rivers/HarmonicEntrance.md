# An entrance criterion with a harmonic sum

**Status.** Conditional hand proof. The time estimate is given by one expression for all its parameters. It is useful when the lower bound on a radix is being reduced, since the restrictions $b\lambda\ge18$ and $\lambda\le10^{-4}$ in [DelayedWidth](DelayedWidth.md) together required $b\ge180000$ even before checking the comparison data.

Use $b\ge128$, $D=b-1$, and fix a nonzero label of doubling modulo the odd part of $D$. Use its negative stable cycle and the minimal rotation orbits of [VariableHeights](VariableHeights.md). For each orbit $i$ use the exact finite-peak threshold $c_i$ of [ExactFloor](../comparison/ExactFloor.md) and the first speed-$b$ coefficient $g_i$ of [FastLines](../comparison/FastLines.md). Put
$$
  c=\min_i c_i,\qquad g_*=\min_i g_i,\qquad
  \Delta=C-c,\qquad U=\Delta+N+3,\qquad L_r=\sum_{k=0}^{b-1}r^k ,
$$
where $N$ is the run length of [CircularReturns, (2)](CircularReturns.md), including the minimum with the number of rotation orbits. Assume
$$
 \max_i c_i\le C\le\lceil b/3\rceil,\qquad
 c+D-1\ge\lceil b/2\rceil+8,\qquad
 \max_i(g_i-c)\le
 \begin{cases}
   0.60 b & b<10000,\\
   0.68 b & b\ge10000 ,
 \end{cases}
$$
and the common early exit condition at $C$ of [WeightedBridge, Section 1](WeightedBridge.md).

## 1. Statement

Let $q,j$ be integers with $q\ge160$ and $5\le j\le q/20$. Define
$$
 H_j=\sum_{i=1}^{j}1/i,\qquad
 \sigma(q,j)=\frac{1+\log j+0.98/q-(j/q)(5.92+\log(q/j))}{1+H_j}
                        -\frac{2.5}{q} .                           \tag{1}
$$

**Theorem.** Suppose $r=e^{-\lambda}$ with
$$
 L_r r^{g_*-C}\le1,\qquad 0<\lambda\le1/q,\qquad
        b\lambda\ge\log q+4,\qquad \lambda U<\sigma(q,j) .           \tag{2}
$$
Then all starts of this label meet under $x\mapsto x+s_b(x)+e$ for every integer $e\ge0$, with different iteration counts allowed.

Some lower roundings of (1) are given here and in the [rational checks](verify_harmonic_entrance.py).
$$
\begin{array}{r|r|c@{\qquad}r|r|c}
 q&j&\sigma>&q&j&\sigma>\\\hline
 160&7&.695&5000&71&.874\\
 256&9&.741&10000&123&.888\\
 400&12&.774&100000&833&.919\\
 512&14&.790&1000000&6275&.937\\
 1000&22&.824&2000000&11666&.941\\
 2000&36&.850&4000000&21782&.944
\end{array}
$$
For example, with formal data $b=10000$, $g_*-C=4500$, $U=520$, choose $b\lambda=15$, $q=512$, $j=14$. Since $L_r\le 1+1/\lambda$, (2) holds and $\lambda U=0.78$. This illustrates the scalar criterion. It makes no assertion that these data occur or that the common early exit condition has been proved throughout any new interval.

With $j=\lfloor q/(\log q)^2\rfloor$ and $q\to\infty$, the allowed product in (1) tends to one. More precisely, using $H_j=\log j+\gamma+O(1/j)$ with Euler's constant $\gamma$ gives
$$
     \sigma(q,j)=1-\frac{\gamma}{\log q}
                   +O\left(\frac{\log\log q}{(\log q)^2}\right).
$$

## 2. Two weights with different purposes

We have $\sigma<1$ by $H_j\ge\log j$ and $b\lambda>9$. For a weight $y$ put $p_y=\log L_y/(-\log y)$. Since $L_r>L_{r^2}\ge (1-e^{-18})/(2\lambda)>79>e^2$,
$$
         U<p_{r^2},\qquad 2p_{r^2}<p_r\le g_*-C,\qquad U<b/9 .
$$
By the support argument of [UnitWeights, Section 2](../comparison/UnitWeights.md) there is a first unit line coefficient $a_i\in[c_i,C]$ on every orbit. In fact at $C$ all nonunit slopes contract strictly in the $r^2$ coordinate, since $r^{-2\Delta}<L_{r^2}$ and $2p_{r^2}<g_*-c$. The common exit forces the unit term. There is strict support on an open interval at $a_i$. The consequences used in DelayedWidth, Section 1, follow, including the stabilized lists, their launches and the exclusion of zero lead. With $m=a_i-c_i$ on this orbit, the increment estimate at any coefficient $a$ is
$$
       \Delta V_y(f)\le y^{a_i-a}\Delta V_y(t)
                        \qquad(m\le p_y\le g_i-a_i) .              \tag{3}
$$
This follows from [BernoulliLines, (4)](../comparison/BernoulliLines.md) using $c_i$ at negative exponents and the line bounds of FastLines at positive ones. In particular (3) holds at $y=r$.

For this orbit choose
$$
 t=\frac{m+2j}{1+H_j},\quad y=e^{-1/t},\quad
 k=\lceil0.41t\rceil+1,\quad w=\lceil1.10t\rceil+1,\quad W=w+2k .
$$
Here $t$ denotes a scalar parameter. We have $t\ge3$ and $\lambda t\le1.1/(1+H_5)<0.34$. The minimum of $\log t-1-H_j+2j/t$ over all positive $t$ is $\log(2j)-H_j>0.01$, using $j=5$ and monotonicity in $j$. Therefore
$$
       L_y\ge (1-e^{-9})t>\exp(m/t),\qquad m<p_y\le p_r .
$$
This verifies (3) at the second weight. Also
$$
  \lambda W\le1.92\lambda t+6/q<0.70,\qquad
                      1/L_y+y^k+y^w<1 .                            \tag{4}
$$
Indeed $1/L_y=(1-y)/(1-y^b)$, $y\ge1/2$, $y^b<e^{-9}$ and $e^{-0.41}+e^{-1.10}<0.997$.

## 3. Time exclusion before the delayed estimate

By construction
$$
          \frac{\lambda(W-1)}2
   \le \frac{0.96\lambda m+1.92j/q}{1+H_j}+\frac{2.5}{q}.
$$
Thus (1)–(2) contradict (2) of [CrossingPotential](../comparison/CrossingPotential.md) on this orbit, using $c_i$ for its lower threshold and $a_i$ for its unit coefficient. The threshold $c_i$ has the required property by ExactFloor. Consequently at every fixed coefficient $a\le c_i+U-1$, from any entry clock and height at most $WS/b+o(S)$, a power $S$ cannot be hit by $US/b+o(S)$ at large orders.

In particular the first-cell estimate of DelayedWidth, Section 2, follows at every $a\le a_i$ used there. Indeed $m+2\le U$. Above a later hit remove $S$ in position and $(m+2)S/b$ in time. Until reaching a second unit of height the coefficient is at most $a+1-m-2\le c_i-1$. A crossing enters with $O_b(\log S)$ and the linear estimate confines the excess to that order through time $S$. This avoids an additional small-width inequality for the first cell.

The two-cell induction of DelayedWidth, (4), now gives the delayed estimate there at $a_i$, with this $W$. For clarity, at $a_i-k$ use (3)–(4) with $y$ for the peak through $bS$ from $WS/b$. The initial mass in units $bS$ is at most $1/L_y$, the gain at most $y^k$, and $V_y(w/b)\ge1-y^w$. For $a_i-l$, $1\le l<k$, the first cell ends below $S+O_b(\log S)$. On the next cell subtract $S$ in both coordinates and use the strict factor $y^l<1$ on the excess. Thus any later crossing of $2S$ comes after a delay of order at least $S/(1+\log S)$ from its clock and enters with $O_b(\log S)$. On each subsequent power interval $[T,bT)$ of the translated clock remove another $T$ in time, reducing the coefficient by one. The bound $(w+2(k-l-1))T$ at $l+1$ fits below $WT$ at the next power. This yields $(w+2(k-l))S$ at $l$, counting the two units removed. Removing $S$ in time on $[S,bS)$ at $a_i$ therefore gives peak at most $(W-2)S$ from the same input allowance. As in DelayedWidth, iteration over powers gives the same terminal estimate for a sufficiently delayed small entry.

## 4. Applying the physical argument

Use the width $W$ just proved on the individual orbit. We list the bounds needed for the application of DelayedWidth, Section 3.

* The first-cell and delayed estimates yield the two alternatives at the first unit coefficient on each orbit. The low alternative gives at most $WQ+O_b(h)$ at a simple clock $dQ$ with $Q=b^{h-1}$, and the high one at least $dQ-h^4$. This is the application to a miss at $Q$ in that section. A polynomial floor fits the initial allowance.
* All the coefficient tests through $C+N+2$ are within $c_i+U-1$. Hence the time exclusion of Section 3 gives the finite early list at $C$ and excludes each early hold from the right entrance in [OrbitWidth, Sections 3–4](OrbitWidth.md). The orbit after an unheld end is the same as at the next entrance. After a reset one uses the new orbit and a polynomial floor.
* We have $W+U+2<b$ by (4) and $b\lambda>9$. We also have $U<0.139b$ and $g_*-C>2U$. Thus the same left entrance fits, the inner hold after $0.15$ of a block is late, and the word indices in VariableHeights are nonnegative.

It follows by the physical reduction of DelayedWidth that a failure to meet requires $N$ consecutive failed fast tests. For the fast argument use [WiderGap](WiderGap.md) at $b\ge10000$ and the original $0.60b$ version of VariableHeights below that cutoff. The same necessary conditions, including the closing edge when the run covers the circle, contradict CircularReturns. This proves the theorem. $\square$
