# A larger simultaneous allowance for successive blocks

Use [SpeedEnvelope](../comparison/SpeedEnvelope.md) on a stable nonzero cycle with unit clock, ordered upper threshold $a_0$, $L=\log b$, and
$$
                  \omega=1-U-a_0/b\gg L^{-2}.
$$
Put
$$
            K=\frac{b\omega}{4L},\qquad J_*=\lfloor K/1000\rfloor .
$$

**Theorem.** At all sufficiently large bases, for $P=b^h$, $Q=P/b$ and any $0\le j\le J_*$, the ordered upper comparison at $a_0+j$ from an entry of height at most $J_*Q+o(P)$ cannot reach $P-o(P)$ by clock $J_*Q$ along arbitrarily large exponents. Entry clocks are arbitrary. Every limiting record from zero at this coefficient has the unit upper bound $f(t)\le t$.

Consequently one may use $J_*$ for the **simultaneous** allowance in [RecordRuns](RecordRuns.md). This treats $J_*-\Delta-3$ consecutive blocks. The order of $J_*$ is at least $b/(\log b)^3$ uniformly, and is $b/\log b$ on cycles of length at least $b^{3/4}$. The possibly larger initial-height allowance in Section 7 of SpeedEnvelope uses a shorter time range.

## 1. Passage clocks

Use the construction of [PhaseBridgeSubdivisions](PhaseBridgeSubdivisions.md) on this whole stable cycle. Write
$$
                  B_0=\lfloor b\omega/4\rfloor,\qquad
                  B=\lfloor b\omega/2\rfloor .
$$
Here $B<b/2$ and $B_0/K=L+O(1/K)$. For $0\le p\le B$, take $m(p)$ to be the minimum of $b$ and all integers $\lfloor b g(1)\rfloor$ from limiting records $f$ at coefficients $a_0+j$, $0\le j\le p$, with $f(0)=0$ and final record strictly above one. The function $g$ gives the last time at a level.

We have the uniform starting estimate
$$
                          m(p)\ge b^{1/6}. \tag{1}
$$
Indeed in SpeedEnvelope, (9), use $\theta=0$ and $D_*\ge\omega/2$. The number of excluded clock cells is at least $\lfloor\omega\exp((L-150\log L)/4)/200\rfloor$, much larger than $b^{1/6}$ uniformly. By the time a record passes one it must have passed the smaller test level there.

Recall the following facts on consecutive levels $i/b$, strictly between initial and final records, with $i+1<b$. Write
$$
 n_i=\lfloor b^2 g(i/b)\rfloor=b u_i+z_i,\qquad
 0\le z_i<b,\qquad p=j+i,\quad d_i=p-z_i .
$$
Whenever $p\le B$, the last passage theorem of [CriticalSpeed](../comparison/CriticalSpeed.md) gives $s_b(n_i)\le p$, so $d_i\ge0$. The integers $u_i$ are nondecreasing. When $u_{i+1}=u_i$, the translation of Section 2 of PhaseBridgeSubdivisions gives
$$
                    n_{i+1}-n_i\ge m(d_i). \tag{2}
$$
The coefficient after removing the clock prefix $n_i$ and position prefix $i$ is $a_0+p-s_b(n_i)$, in $[a_0,a_0+d_i]$. The clock stays in one cell of the larger mesh, which is what permits this removal.

## 2. An exponential bound with a correction term

Set $\alpha=1/100$. For $0\le x\le B$ define
$$
        \beta(x)=\frac{\alpha K}{e^{x/K}-\tfrac12 e^{x/(2K)}} .
$$
We claim that $m(p)-1\ge\beta(p)$ simultaneously. Assume to the contrary that the minimum ratio $(m(p)-1)/\beta(p)$ is at most one, and denote it by $\lambda$. By (1) it is positive. Write
$$
 r(x)=\lambda\beta(x),\qquad
 \Psi(x)=\frac{e^{x/K}-e^{x/(2K)}}{\lambda\alpha}+\frac{x}{K}.
$$
We will use
$$
 \Psi(0)=0,\quad \Psi'(x)=1/r(x)+1/K,\quad
           -r'(x)\,[1+\Psi(x)]\le1 . \tag{3}
$$
For the last inequality take $t=x/K$ and $z=e^{-t/2}$. Its left side is
$$
             \frac{(1-z/4)(1-z+\lambda\alpha(1+t)z^2)}{(1-z/2)^2}.
$$
The difference $(1-z/2)^2-(1-z/4)(1-z)$ is $z/4$, and $(1+t)z\le2$. This proves (3). The term $e^{x/(2K)}$ supplies slack for the discrete changes.

By (2), on a step without a change of $u$ one has $d_{i+1}\le d_i-r(d_i)$. The corresponding drop in $\Psi$ is at least one. In fact $0\le-(\log r)'\le3/(2K)$, so with $d=d_i$ and $R=r(d)$ we have
$$
 \Psi(d)-\Psi(d-R)
 \ \ge\ \int_0^R\left(\frac{1-3y/(2K)}{R}+\frac1K\right)dy
 \ =\ 1+\frac R{4K} .
$$
The integration range is valid since $d_{i+1}\ge0$.

Use $v_i=\Psi(d_i)/\Psi(p)\in[0,1]$ with $p=j+i\ge1$. The denominator increases. On any step,
$$
 u_{i+1}-u_i\ge
          \frac1{1+\Psi(p)}
          +\frac{\Psi(p)}{1+\Psi(p)}(v_{i+1}-v_i).
$$
The weighted differences cost at most one by summation by parts. Over steps $a+1\le p\le B_0$, (3) and integration of the decreasing first term give a total rise at least
$$
                   r(a+1)-r(B_0+1)-1\ge r(a)-3 . \tag{4}
$$
Here $r(0)\le2\alpha K$, $-r'\le 3r/(2K)$ and $r(B_0+1)\le 2\alpha K/b<1$.

For $B_0<p\le B$, (1) and (2) permit at most $b^{5/6}$ consecutive steps without a change in $u$, since $z_i<b$. Thus these remaining steps give at least $(B-B_0)/(1+b^{5/6})-1>8$ changes for all large $b$.

At an integer minimizer $a$ we have $m(a)=1+r(a)<b$. Moreover $a<B_0$ by (1) and $\beta(B_0)<1$. Take an attaining record with $j\le a$. All steps $a+1\le p\le B$ are available, whereas the total rise in $u_i$ is at most $m(a)$. Formula (4) and the last eight changes give a contradiction. This proves the simultaneous claim.

## 3. The two applications

Use the established bound with $\lambda=1$. For an entry as in the theorem a contradicting sequence gives a limiting record starting at most at $J_*/b$ and attaining at least one by time $J_*/b$. All levels for the sum (4) with $a=j+J_*$ lie strictly between the initial and final values. Since $a\le 2J_*$, we have $\beta(a)\ge \alpha K e^{-2/1000}> 2J_*+3$ eventually. Formula (4) contradicts the available rise of at most $J_*$.

From zero, a limiting record strictly above one before time one would have $g(1)<1$ with digit sum at most $j+1$, hence $\lfloor b g(1)\rfloor\le j+1$. But $m(j)> j+1$. The equal-prefix translation of [PhaseBridgeGrid, Section 3](PhaseBridgeGrid.md) now gives $f(t)\le t$ throughout. $\square$

For RecordRuns take the whole stable lift used there. The margin estimate gives $\Delta=o(J_*)$, and all uses of the simultaneous allowance there require only the first conclusion of the theorem. The last-passage argument still uses smaller coefficients on translated subintervals, exactly as in [RaisedCoefficient](RaisedCoefficient.md). For long cycles $U=1/2+O(b^{-1/5})$ by [GroupSpeed](../comparison/GroupSpeed.md), so $\omega$ is bounded below by a fixed positive constant. These statements give the claimed orders. They do not exclude an exceptional string as long as the enlarged number of blocks.

The [rational tests](verify_exponential_grid.py) check the derivative bound, the integrated drop and the summation over steps. The proof of the growth estimate is independent of the tests.
