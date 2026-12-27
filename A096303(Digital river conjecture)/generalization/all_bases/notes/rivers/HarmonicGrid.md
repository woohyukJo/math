# A finer grid for the ordinary exits between harmonic thresholds

Use [HarmonicHolds](HarmonicHolds.md) with the notation
$$
 \begin{gathered}
   P=b^h,\quad Q=P/b,\quad R=Q/b,\quad H=Dh,\quad D=b-1,\qquad
         K=(\Xi+\Lambda)b/\log b,\\
              d=P-H-A,\qquad A=C+j,\qquad z=j/K .
 \end{gathered}
$$
Here the negative stable cycle of the physical label has moment bounded away from zero, and $j$ is an integer. Take bounded $k\ge1$, $z=H_k+\lambda/(k+1)$ and keep $\lambda$ in a fixed compact subinterval of $(0,1)$. Start with the same stable physical inputs and stay a fixed positive distance from the separating depth (5) of that note in units of $KQ$. This includes all inputs in $[0,P/2]$.

Write $x_{\rm out}$ for the first offset at $P^2$. If $t$ is the last held input clock, put
$$
                            m=\lfloor t/Q\rfloor .
$$
This $m$ is a clock index. We use $\ell$ for the length of the physical label. In these conditions $m=O(K)$ and for some fixed $0<\eta<1/4$,
$$
                        \eta K\le j-m-1\le(1-\eta)K                 \tag{1}
$$
by the last normalized coefficient in HarmonicHolds. The first estimate there places $x_{\rm out}$ between $mQ-O_b(h)$ and $(m+1)Q+O_b(h)$. The following gives more than the normalized formula.

**Theorem.** For constants $M$ independent of $b$ and $D_b$ fixed at the given base, consider
$$
 \begin{split}
      &|x_{\rm out}-mQ|\le D_b h,\qquad\text{or}\\
      &-MKR\le x_{\rm out}-(m+1)Q\le D_b h .                        \tag{2}
 \end{split}
$$
For each fixed $j$, count all **distinct** first offsets outside these intervals, counting an offset only if it has an occurrence that fails the test. The upper mean of the maximum of these counts over the indicated $j$ is $O(\ell/\log b)$. At all but a set of orders of upper density $O(\ell/\log b)$, every input satisfies (2) simultaneously for all those $j$. Bounds on the implied constants allow dependence on the fixed margins, moment and bound on $k$.

For periods $\ell=o(\log b)$ the density exception tends to zero. The second interval has width $o_b(Q)$ as a fraction of $Q$ after taking height sufficiently large. Its one-sided form is useful for [FrontRows](FrontRows.md).

## 1. A fixed coefficient after the last hold

Let $y(u)$ be the physical depth, taking the reset value at $u=t$. Up to clock $(m+1)Q$ the lower bound on signed depth is $-H-o_h(h)$ by the negative-side reverse calculation of HarmonicHolds. The upper bound at this clock is $Q+O_b(h)$. In fact a fresh nonnegative portion begins at $O_b(h)$, including after the last hold. Remove $mQ$ in time and use [LogarithmicError](../comparison/LogarithmicError.md) at speed one and coefficient $A-m$, exactly as in Section 1 of HarmonicHolds. Condition (1) has fixed slack, so the increment over $a_0$ is separated below $K$. The upper speed criterion of HarmonicRuns applies.

At local clock zero through two in the next cell the depth is nonnegative or has just recovered. In the first case use the signed comparison if necessary at the subsequent inputs. Since the coefficient $A-m-1$ exceeds $C$, the path first attains $Q$ by $(m+2)Q$ unless already there. The negative rule until recovery has order $h$ with optional physical boost, covered by the short recovery in RaisedCoefficient. The excess over $Q$ on this interval has upper coefficient $A-m$ from polynomial height and so has peak at most $Q+O_b(h)$. A fall after a hit of $Q$ leaves deficit at most $D(h-1)+o_h(h)$ by the reversed rule at that pivot. Therefore
$$
                -3D(h-1)/2\le y((m+2)Q)-Q\le Q+O_b(h) .           \tag{3}
$$

Now set
$$
          z_i=y((m+i)Q)-(i-1)Q,\qquad 2\le i\le b-m ,
                       \qquad a=C+j'=A-m-1 .
$$
Let $G_{j'}$ be the map (2) of [RepeatedCells](RepeatedCells.md) at order $n=h-1$. Then exactly
$$
                          z_{i+1}=G_{j'}(z_i) .                     \tag{4}
$$
Indeed throughout cell $i$ remove $(i-1)Q$ in position and $(m+i)Q$ from the clock. On inputs $-Q\le w<2Q$ the spatial digit sum at $(i-1)Q+w$ is $i-1+S_{h-1}(w)$ and the removed clock weight is $m+i$. One has $m\to\infty$ with $b$, since the last normalized hold time is bounded away from zero. Thus the same digit identity holds slightly above $2Q$ as required in the upper estimates. All actual positions in this calculation are positive, since the negative residuals have magnitude $O_b(h)$ by RepeatedCells, including at $i=2$. The state never reaches $P$ after the last hold. These observations validate (4) by first crossing, starting with (3). The phase is preserved since the prefix differences are the indicated differences modulo $D$.

## 2. Counting and testing the exits

At the end, the unheld clock convention gives
$$
                          x_{\rm out}=(m+1)Q-1-z_{b-m}.              \tag{5}
$$
There are $b-m-2\ge b/3$ iterations of the same $G_{j'}$. If the exit fails (2), after increasing $D_b$ and $M$ to absorb the unit and the constants in RepeatedCells, the pair $(j',z_{b-m})$ belongs to its exceptional set $\mathcal E_{h-1}$. At fixed $j$ each such pair determines $m$ and then the exit. This proves the assertions by (3) of that note, since the same set is used for the maximum over $j$.

In particular, put
$$
               A'=A+D-1,\qquad d'=Q-D(h-1)-A'.
$$
For all sufficiently high orders the next test can use drift $d'$ in a translated block after a carry, with the same physical label. Indeed $d'\equiv2-A\bmod D$ and the difference between $d+1$ and $d'$ is a positive multiple of $D$, as in [PhaseRouteCuts, Section 3](PhaseRouteCuts.md). This assertion needs only the local change of prefix in that proof, not coverage by a terminal list. For example at fixed external drift $e$, take a repunit $V$ of length $d'-e$ and a boundary $Y=V b^{(d+1-d')/D}P^2$. The drift of the inputs in $[Y-P^2,Y)$ is $d$ in local coordinates, and in $[Y,Y+P^2)$ it is $d'$.

Every accepted exit (2) fits the smaller row test at power $Q$, with row $m$ in the first case and $m+1$ in the second. In fact $A'/b-\Xi=1-(\Xi+\Lambda)+o(1)$ stays inside $(0,1)$ with fixed slack. The test has a fixed positive fraction of $Q$ on the left, and its smaller positive allowance on the right still exceeds $D_bh$ for large enough $h$. Its positions through meeting remain inside the translated block. Thus the selected inputs are represented after this test by at most
$$
                          \ell+|\mathcal E_{h-1}|
$$
visits, with the phase corrections of the two rows in (2). This is an assertion about the stated input family. The separating window of HarmonicHolds is still excluded. $\square$

The [integer checks](verify_repeated_cells.py) compare (3)–(5) with the translated ordinary rule, including the lack of a hold after the initial reset.
