# A missed record on any rotation orbit is usually enough

Let $b$ be a sufficiently large base and $s=s_b$, $F(x)=x+s(x)$. Write $D=b-1=2^\alpha m$ with $m$ odd. Fix a nonzero doubling cycle $\mathcal R$ modulo $m$, of length $\ell\ge b^{3/4}$. The physical question concerns $T_e=F+e$ on the label of $x+e\bmod m$, with $x,e\ge0$ and $x+e>0$. Meeting allows unequal iteration counts.

As in [RecordRuns](RecordRuns.md) use the stable lift $\mathcal P$ of $-\mathcal R$ to residues divisible by $2^\alpha$ modulo $D$. Let $\sigma$ denote doubling on it. Write
$$
             \ell=gu,\qquad g\mid b^\infty,\qquad (u,b)=1 ,
$$
where all primes of $g$ divide $b$. Index the orbits $\mathcal P_r$ of $\sigma^g$ by $r\bmod g$ so $\sigma$ advances the index by one. They have size $u$. At $p\in\mathcal P_r$ use $c_r$, the first exact unit-speed coefficient on this orbit in [FirstUnitCoefficient](../comparison/FirstUnitCoefficient.md), and the ordinary comparison
$$
              y(t+1)=F(y(t))+c_r-s(t),\qquad
                   y(0)+c_r-1\equiv p\pmod D.                      \tag{1}
$$
A successful launch stays nonnegative forever and has $y(t)/t\to1$. Define $\mathcal U$ as the set of phases $p$ for which **every sufficiently large launch** at clock zero is successful. In particular $\mathcal U$ contains every phase whose stabilized record at $c_r$ is a miss, by [RecordLaunches, Section 2](../comparison/RecordLaunches.md). A miss means that the position is still below a power of the base at the matching clock, with a fixed bounded deficit. This refers to the comparison, not to nonmeeting of the physical orbits.

Write $P^+(D)$ for the largest prime divisor of $D$, and put
$$
             L=\log b,\qquad \delta=(\log L/L)^{1/3}.
$$

**Theorem (hand proof candidate).** For all sufficiently large bases the conditions
$$
           g\le\frac{b}{100L},\qquad P^+(D)>\frac{2000}{\delta}
                                                                    \tag{2}
$$
have this consequence on the chosen label:
$$
 \boxed{\quad
  \mathcal U\ne\varnothing\quad\Longrightarrow\quad
             N_e(\mathcal R)=1\ \text{ for every }e\ge0 .
 \quad}                                                            \tag{3}
$$
Here $N_e$ is the number of permanent meeting classes. Thus a counterexample under (2) would require **only early hits at every first coefficient**, with arbitrarily large unsuccessful launches at **every** phase, even if a single rotation orbit contains a large part of the cycle. The arithmetic exclusions in (2) are sparse by [ExceptionalOrders](ExceptionalOrders.md). We have not shown that $\mathcal U$ is nonempty.

For example, when $b-1$ is an odd prime and two is a primitive root, $\ell=b-2$ and $g$ is the largest power of two dividing $b-2$. If $b$ is divisible by four then $g=2$, and (2) holds eventually. No primality or primitive-root distribution result is used below.

The argument uses **two indices**. One advances through physical blocks as in RecordRuns. A second advances through the many equal-length clock intervals **after** a hold inside a single block. The freedom to prescribe the height progression then rules out a persistent gap in the combined phase set.

## 1. The additional index

At height $h$ put $P=b^h$, $Q=P/b$, $H=Dh$. Use the coefficients $a_0,C$ of [RaisedCoefficient](RaisedCoefficient.md), $\Delta=C-a_0$ and $v_r=C-c_r$. Put $K=\beta b/L$ as in [TwoSlopes](TwoSlopes.md), where $1/2<\beta\le2/3$ on these labels. Use blocks with coefficients $C+j$ from $j_*=\lfloor0.88K\rfloor$ down to zero, with local drift $P-H-C-j$. Allow all the stable entrances of TwoSlopes.

Suppose that the early table in block zero fails for some path. At each $3\le j\le j_*$ the [run argument](RecordRuns.md) with the separate right allowance in TwoSlopes, Section 1, gives exactly one hold. Write $p_j$ for the normalized depth phase after that hold, $r$ for its orbit, and
$$
                q_j=j+v_r,\qquad p_{j-1}=\sigma^{P+1}p_j .          \tag{4}
$$
Use (4) when both indices are in the range. The hold is strictly before $q_j Q$. Let $w_j$ be the terminal depth at clock $P$ in this block, so it is also the initial depth in block $j-1$.

**Claim.** At any of these blocks with $w_j\le0.8P$, for every integer $a\ge0$ such that
$$
       q_j+a\le b/10,\qquad w_j\ge(a+5+3\Delta)Q ,
$$
the following phase is outside $\mathcal U$:
$$
                      \pi_{j,a}=\sigma^{(q_j+a)Q}p_j .             \tag{5}
$$
The height threshold may depend on the fixed base, uniformly over all the choices in this statement.

Indeed subtract $(q_j+a)Q$ in clock and $aQ$ in position from the depth trajectory after the hold. On the last nonnegative portion of this translated trajectory the ordinary coefficient is exactly
$$
                         C+j+a-(q_j+a)=c_r ,
$$
since the single-digit prefixes add up to the last input. The shifted normalized phase is (5) by $Q\equiv1\bmod D$. The remaining time is $dQ$ with $d=b-q_j-a\ge0.9b$. The endpoint is
$$
               (5+3\Delta)Q\le w_j-aQ\le0.8P .
$$
If the last portion begins by crossing from below, its entry is $O_b(h)$ by the digit bound. The same small-entry argument applies if its translated clock-zero height is at most $(h-1)^{12}$. In either case the two alternatives of FirstUnitCoefficient, (2), exclude this endpoint. Thus the portion begins at clock zero with height above $(h-1)^{12}$.

Such an input cannot be successful. For clarity, let $l=3(c_r-a_0)$ and $d'=d-l-2$. For a successful infinite continuation the gap below $d'Q$ at that clock is at most $(h-1)^5$ if positive. Indeed a larger gap delays every fresh crossing of that pivot in the remaining clocks through $bQ$ by $\gg_b h^4$ from its own clock. Each crossing has height $O_b(h)$ in local coordinates. The delayed estimate of FirstUnitCoefficient, (5), bounds the height by $(d'+l)Q+O_b(h)\le bQ-Q$ at $bQ$, just as in [RecordLaunches, Section 4](../comparison/RecordLaunches.md). The same argument from the gap at $bQ$ propagates a positive fractional gap at all larger powers, contradicting success. On the actual portion through $dQ$ the depth is below $P$ by the single hold. The decreasing-clock bound [AnyStride, (2)](../comparison/AnyStride.md) on its complement therefore gives endpoint at least $d'Q-o_h(P)>0.8P$, a contradiction. This proves the claim, since there are finitely many launch thresholds for members of $\mathcal U$ at the fixed base.

## 2. Two rectangles of indices

Every failure at sufficiently large $h$ excludes (5) from $\mathcal U$ throughout both rectangles below.

* Take $0.43K\le j\le0.47K$ and $0\le a\le\lfloor K\rfloor$. In fact [HarmonicRuns, (2)](HarmonicRuns.md) at block $j-1$ gives
$$
                   w_j/Q=(5/2)K-3(j-1)+o_b(K).
$$
  This is at least $(1.09-o_b(1))K$, and $\Delta=o(K)$.
* Put $W=\lfloor b\delta/400\rfloor$. Take
$$
             b^{9/10}\le j\le2 b^{9/10},\qquad 0\le a<W .           \tag{6}
$$
  By [FasterMargin](../comparison/FasterMargin.md), $\Delta\le2b\exp(-L\delta/30)+1$. At block $j-1$ the parameter $q_{j-1}$ is thus at most $b^{1-\delta/40}$ for all sufficiently large bases. These blocks are in the range of [RelativeFront, (1)](RelativeFront.md), since the allowance there is $\gg b/L$ on long cycles, and the cycle moment is bounded below by [GroupSpeed](../comparison/GroupSpeed.md). It follows that
$$
                  w_j/P=(\beta+o_b(1))(1-\log_b q_{j-1})
                            \ge \delta/100 .
$$
  We also have $w_j/P<0.8$, $\Delta=o(b\delta)$ and $q_j+W\le b/10$. Thus the claim applies.

If $u\le K$ and $g\le b/(100L)$, the first rectangle covers **every** phase. Its interval of $j$ contains at least $g$ consecutive integers. The orbit index advances by one by (4) since $g\mid P$. At each index the $a$ progression visits all $u$ phases since $\gcd(Q,\ell)=g$ for large $h$. If $K<u\le W$ then $g\le b/K\le 2L$, so the second rectangle works in exactly the same way.

## 3. A rotation covering lemma

Now take $u>W$, so $g\le b/u=O(1/\delta)$. In each orbit the $j$ interval of (6) contains at least
$$
                           N=\lfloor b^{9/10}/(2g)\rfloor
$$
successive indices with spacing $g$. Read them in decreasing order. The exponent of $\sigma$ changes by $g(P+1-Q)$ at each such step, since $v_r$ stays fixed. Inside this orbit use $\sigma^Q$ as generator. The change in its coordinates modulo $u$ is
$$
                        s_Q=g(D+Q^{-1})\pmod u .                   \tag{7}
$$
Indeed $g\mid Q$, $(g,u)=1$ and $P=bQ$, so division of the exponent by $Q$ in this orbit is valid. Each increase of $a$ adds one. Thus it suffices to arrange
$$
            \{t s_Q+a:0\le t<N,\ 0\le a<W\}=\mathbb Z/u\mathbb Z .  \tag{8}
$$
All inverses $Q^{-1}$ in the cyclic subgroup $G$ generated by $b\bmod u$ occur on arithmetic progressions of arbitrarily large heights.

Suppose (8) fails for every such inverse. For each $z\in G$ put $s_z=g(D+z)$ modulo $u$. By subdividing the circle, or taking the smallest gap among $\lceil2u/W\rceil+1$ multiples of $s_z$, there are integers $q_z,e_z$ with
$$
  1\le q_z\le\lceil2u/W\rceil,\qquad
        q_zs_z\equiv e_z\pmod u,\qquad |e_z|\le W/2 .
$$
Using the multiples of $q_z$ among the indices in (8), the resulting translates of $[0,W)$ cover a consecutive interval of length $W+\lfloor(N-1)/q_z\rfloor |e_z|$ before reduction modulo $u$. This length must be below $u$. Consequently
$$
               |e_z|\le 2q_z u/N\le b^{1/8}                         \tag{9}
$$
eventually, since $q_z,g=O(1/\delta)$.

Consider the rational numbers
$$
              z^*=1+\frac{e_z}{g q_z}-\frac{e_1}{g q_1} .
$$
Each has an integer numerator of magnitude at most $b^{1/7}$ and a positive denominator $b^{o(1)}$, with numerator congruent to $z$ times denominator modulo $u$ **before reduction of the fraction**. No inversion of the denominator is needed. For $z,w\in G$, both cross products comparing $z^*w^*$ to $(zw)^*$ have absolute value $o(u)$ by (9), and they agree modulo $u$. Hence $z^*w^*=(zw)^*$ over the rationals. Since $1^*=1$, this gives a finite subgroup of the nonzero rationals, contained in $\{1,-1\}$.

For $z=b\bmod u$, the small fraction $e_1/(g q_1)$ also represents $z$ by $D+1=b$. The same cross-product argument identifies it with $z^*$. Since $(g,u)=1$, we conclude
$$
           u\mid q_1(b-1)\quad\text{or}\quad u\mid q_1(b+1).
$$
In particular
$$
              U_0=u/\gcd(u,q_1)\ge W/3
$$
divides one of $b-1,b+1$. It divides $\ell$ and therefore $\varphi(D)$, since the period divides the order of the unit group of the odd part of $D$.

## 4. Excluding the two signs

If $U_0\mid D$, take the largest prime $p$ of $D$. Its multiplicity in $\varphi(D)$ is exactly one less than in $D$, as no smaller prime factor contributes $p$ through its predecessor. Hence $p\mid D/U_0$, which gives $p\le 3D/W<2000/\delta$ for large bases.

Suppose $U_0\mid D+2$ and put $v=(D+2)/U_0=O(1/\delta)$, $w=\varphi(D)/U_0$. We have
$$
                      \varphi(D)/D=w/v+2w/(vD).
$$
Let $p_1<\cdots<p_t$ be the distinct prime factors of $D$. Since $U_0\mid\ell$ and the exponent of the unit group modulo $m$ divides the least common multiple of the $\varphi(p^a)$ for the odd prime powers exactly dividing $D$, we have $2^{t-2}\le w$. Indeed all the odd prime powers contribute even factors and all but one of these factors of two are lost in the least common multiple.

Write $P_i=\prod_{j\le i}p_j$, with $P_0=1$. At every $i<t$ the partial product $\prod_{j\le i}(1-1/p_j)$ is strictly greater than $w/v$, hence exceeds it by at least $1/(vP_i)$. The excess is at most $t/p_{i+1}+2/D\le(t+2)/p_{i+1}$. Thus
$$
     P_{i+1}\le v(t+2)P_i^2,\qquad
     \log P_t\le(2^t-1)\log(v(t+2))=O(v\log(2v))=o(L).
$$
On the other hand $D/P_t$ divides $\varphi(D)$, and $\gcd(D,U_0)\le2$. Thus $D/P_t\le 2w\le2v$ by cancelling the common divisor with $U_0$. This contradicts $\log D\sim L$. The negative sign is impossible at all sufficiently large bases.

Under (2) we have therefore proved (8) on an arithmetic progression. If $\mathcal U$ is nonempty, (5) makes a failed path impossible at any sufficiently large height in that progression. Use [PhaseBridge](PhaseBridge.md) there to merge the entire early table at $C$. The physical placement supplies all the required preceding blocks and the stable entrance bound for any fixed finite set of earlier starts, as in RecordRuns. This proves (3). $\square$

This also gives a version without the arithmetic conditions. It suffices that the translated rectangles in (5) always hit $\mathcal U$ on some progression of heights, for every possible initial phase in (4). The [checks](verify_phase_rectangles.py) test the orbit coordinates, covering argument and the integer estimates for the two signs.
