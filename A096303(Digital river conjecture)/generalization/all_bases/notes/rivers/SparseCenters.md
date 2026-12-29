# Simultaneous use of all sparse centers after one carry

**Status.** Hand proof candidate, $b\ge128$. The change of physical drift in this result is bounded independently of the order. The initial and final tests both have exponents $2h+O_b(\sqrt h)$. The conclusion is a bound on the number of different exits. It does not identify all exits on one label.

Let $D=b-1=2^\alpha m$, $m$ odd, $s=s_b$, $F(x)=x+s(x)$ and $T_d(x)=F(x)+d$. Fix a nonzero label $\mathcal R$ of $x+d\bmod m$, a cycle of doubling of length $\ell$. Take the negative stable lift modulo $D$. Decompose it into minimal rotation orbits under multiplication by $2^{b^k}$ for large $k$. On these orbits let $c_i$ denote the exact finite-peak thresholds of [ExactFloor](../comparison/ExactFloor.md), and set $c=\min_i c_i$.

Put $P=b^h$, $H=Dh$, $d=P-H-c$ and
$$
       B=b^3,\quad C_*=\lceil b/2\rceil+8,\quad
       A=B-3D+C_*,\qquad d'=P-H-A,\qquad
                         I=\lfloor\sqrt{h/D}/20\rfloor .
$$
Write $q\in\{1,\ldots,D\}$ for the representative of $d'-d\bmod D$ and $t=(d+q-d')/D$. Both $q,t$ depend only on the fixed data. In particular $t\ge2$.

**Theorem.** Let $R_h$ be the number of distinct first offsets at $b^{2h+1}$ under $T_d$ from this label in $[0,2P)$, as in [PowerActivation](PowerActivation.md). At the smaller drift $d'-1$, all starts on the label in $[0,2P)$ together have
$$
               O_b\big(1+R_h/\sqrt h\big)                           \tag{1}
$$
different first offsets at $b^{2h+I+t+1}$. This includes the full natural rank of [NaturalRanks](NaturalRanks.md) there. In particular if $R_h=O_b(\sqrt h)$ on any unbounded sequence of heights then the label has only a bounded number of permanent meeting classes, uniformly at **every** nonnegative drift.

The proof replaces the choice of just one weight in Section 5 of PowerActivation by a simultaneous test. It uses the whole coefficient interval of [HigherBand](../comparison/HigherBand.md) at speed $b^3$. An important preliminary is that all rotation orbits fit into a short enough interval, even when the period is nearly $b$.

## 1. A common divisor bound

Let $g$ be the largest divisor of $\ell$ supported on the prime factors of $b$. Write $g_0=g$ and, until $g_i=1$, use
$$
 d_i=\gcd(b,g_i),\qquad g_{i+1}=g_i/d_i,\qquad
                    M=\sum_i(d_i-1).
$$
Then
$$
                \gcd(b,\ell)\le b/7,\qquad M\le b/7+5 .             \tag{2}
$$

We give a short arithmetic proof, with the small integer enumeration in the [certificate](verify_sparse_centers.py). Let $p_1<\cdots<p_s$ be the odd primes dividing $D$, and put
$$
  R=\prod p_i,\quad L=\operatorname{lcm}_i(p_i-1),\quad
              J=\prod(p_i-1)/L,\quad n=D/R .
$$
Here $s\ge1$. The order $\ell$ divides the least common multiple of the totients of the odd prime powers in $D$, by reduction to the individual factors. Since $(b,D)=1$, $d_0=\gcd(b,\ell)$ divides $L$, also using $d_0=1$ when $g=1$.

Suppose $k=b/d_0\le6$. With $w=JL/d_0$, $u=nw$, we have
$$
                k\prod(p_i-1)=u\prod p_i+w,\qquad
             2^{s-1}\mid J,\quad J\mid w,\quad w\mid u,\quad
                            1\le u<k .                              \tag{3}
$$
There are at most three primes. For completeness the possible values of $b=uR/w+1$ on retaining these necessary conditions are
$$
 \begin{array}{c|ccccc}
 k&2&3&4&5&6\\\hline
 b&4&6,36&4,8,16&10,15,120&4,6,12,36 .
 \end{array}
$$
To reproduce the table without a bound on the primes, take a chosen prefix with products $r=\prod p_i$, $l=\prod(p_i-1)$ over that prefix only. For $j$ missing primes the next prime $p$ must satisfy
$$
      kl(p-1)>ur p,\qquad kl(p-1)^j\le ur p^j+w .
$$
Indeed the ratios $p_i/(p_i-1)$ for the remaining primes are at most $p/(p-1)$. The second test, divided by $p^j$, eventually fails and then stays false, since $kl>ur$. With one missing prime use $p=(kl+w)/(kl-ur)$ directly. This proves the exclusion for $b\ge128$.

When $d_0\ge7$, bounding the tail of the sum defining $M$ by the product of the remaining factors minus one gives $M\le d_0+b/d_0-2\le b/7+5$ by convexity. When $2\le d_0<7$, all $d_i\le6$, so $M\le 5\log b/\log6\le b/7$. The empty sum satisfies (2) as well.

## 2. Lower growth at every required center

Set $p=M+5$. On every minimal orbit the ordered upper threshold of [GrowthEquivalence](../comparison/GrowthEquivalence.md) is at most $c+M$. Indeed choose a minimizing orbit of the **exact** threshold. Its ordered upper threshold is at most $c$. Every class modulo $g$ has a representative $j\ge0$ of digit sum at most $M$, by [WitnessTransport, Section 3](../comparison/WitnessTransport.md). Delay any growing upper trajectory by $j$ clocks, keep the positions and raise the coefficient by $s(j)$. Subadditivity of the clock costs preserves the upper inequality. Its normalized phase is multiplied by $2^{-j}$ since $s(j)\equiv j\bmod D$. The minimal orbits are indexed modulo $g$ in doubling order, so every required orbit occurs. The coefficient can be increased further by delaying by a multiple of a sufficiently high power of $b$ with the prescribed additional digit sum.

Consequently at coefficient $c+p-1$ all sufficiently large nonnegative starts at clock zero stay positive and reach any level $Z$ within $O_b(Z+1)$ clocks, by [FourUnitSurvival](../comparison/FourUnitSurvival.md). For the uniformity in the start, the waiting proof there gives a common lower speed after attaching to the same fixed initial level. Alternatively take the same fixed initial level and its wait for every larger start, stopping if $Z$ was already passed. All sets of parameters here are finite at the fixed base.

We now have
$$
                p\le b/7+10,\qquad
                  C_*+p\le\lfloor4b/5\rfloor                       \tag{4}
$$
because $(4/5-1/2-1/7)b>18.5$ for $b\ge128$. The right inequality is the reason for using a higher power speed at the carry.

## 3. Localization at powers

Use any fixed positive integer $l$ and put $V=P/b^l$. The set of centers is
$$
           \mathcal G=\{j V:0\le j\le b^l,\ s(j)\le p\} .
$$
For each of the $R_h$ paths and all but $O_{b,l}(1)$ indices $I/2\le i\le I$, its first offset $x$ at $q P^2 b^i$ satisfies
$$
                         |x-(P-Y)|\le8V,\qquad Y\in\mathcal G .     \tag{5}
$$
This holds simultaneously for all $1\le q\le D$, with the possible exchange of endpoints as in PowerActivation.

Here are the details of the change in that argument. Use the positions $(t'+1)P-1-v$ at row $t'$ and put $T_i=P b^i$. The hold count and the retreat estimate of PowerActivation, Section 2, still apply at $c$. In particular there is at most one hold after row $P$ and no retreat by more than $P^{0.8}$ below a previously reached grid level before another hold.

If an arrival at $T_i$ is not within $2V$ of a center, truncate its depth at digit sum $p$ as in that proof, reducing the final digit if needed. With the last digit $d_1>0$ at place $E\ge V$ and truncated depth $j'E$, the next parent boundary is $Z=(j'+b-d_1)E\in\mathcal G$. The depth lies between $j'E+2V$ and $Z-2V$. On the excess over $j'E$ the coefficient is $c+p-1$ after removing clock $T_i$. The digit additions are exact up to $Z$ and the excess starts large. The new phase is stable because the original position has made sufficiently many steps. Section 2 forces a hit of $Z$ within $O_b(P)$ clocks, inside $[T_i,bT_i)$ since $i\ge I/2$. When $Z=P$ this would be a hold. Otherwise this level cannot be charged again on the same hold-free part.

As in PowerActivation, the running maximum of the grid index differs from the current index by at most one. In a close interval a strict increase of that maximum can be charged to its starting value, with at most seven such values per center. Discard also intervals meeting a hold. This gives (5) by converting the row depths to actual first offsets. Choosing one representative trajectory for each of the $R_h$ offsets is sufficient by determinism.

## 4. One test for all weights

Write $\epsilon_b$ for the radius of HigherBand, decreased to be below $1/10$. Choose an integer $k$ such that $b^{-k}<\epsilon_b/10$, and fix $l=(p+2)k+2$ in (5). For each $Y\in\mathcal G$ strictly between zero and $P$, its first $l$ digits in $h$ places have at most $p$ nonzero positions. Among the first $p+1$ consecutive disjoint groups of $k$ digits one group is zero. Truncate just before that group to obtain $Y_0$. Then $s(Y_0)\le p$. At $Y_0>0$ take $L=b^{\nu_b(Y_0)}$, and at zero take $L=P$. We obtain
$$
     0\le Y-Y_0\le b^{-k} L,\qquad V\le b^{-2k} L,\qquad
                     |x-(P-Y_0)|\le\epsilon_b L/2 .                \tag{6}
$$
The same estimate holds for $Y_0=Y=0,P$, with $L=P$. There are only a fixed number of choices of the prefix and of $L/P$.

Consider the physical dynamics on offsets at drift $d'=P-H-A$. Take $0<Y_0<P$ first. Begin with row zero and write the positions as
$$
                         (j+1)P-1-Y_0-z .
$$
Until the first attainment of $z\ge L$ or the deadline $L/B$, use the rule (2) of HigherBand for $z$ at coefficient $A+s(Y_0)$, signed order $\nu_b(Y_0)$ and $p_j=0$. This is exact. Indeed $L\le Y_0\le P-L$, so $0\le Y_0+z<P$ on all inputs, and
$$
       s(Y_0+z)=s(Y_0)+
       \begin{cases}
         s(z),&z\ge0,\\
         D\nu_b(Y_0)-1-s(-1-z),&z<0 .
       \end{cases}
$$
Complementing below the end of the row gives the stated rule, with no need to rewrite the output at a hit. In particular the actual physical position is determined by the record even if the tentative step reaches depth $P$.

For $Y_0=0$ use depth $z=P-1-x$ at clock zero. The same representation gives (2) at order $h$, with $p_j=1+s(j)-s(j+1)$ on a negative input. For $Y_0=P$ use one physical step first and take $Y_0=0$ in the representation, with $z=H+A-1-F(x)$ at clock zero. In both cases (6) gives $|z|\le\epsilon_b P$ for large $h$, and it gives $|z|\le\epsilon_b L$ in the interior case. In every chart (4) puts the coefficient in the band (1) of HigherBand. Thus the entire set in (5) passes through $O_b(1)$ points under the **same** drift $d'$. All of them lie below $P^2$ for large $h$, since there are at most $P/B+1$ updates with increments at most $P+O_b(h)$.

## 5. The natural test and the external river

Choose $i$ in the indicated half interval by averaging (5) over the $R_h$ trajectories. The number of failures is $O_b(R_h/\sqrt h)$. Put $Q=P^2 b^i$ and use the block starting at
$$
                      X=(b^t-q)Q,\qquad Z=b^t Q.
$$
At drift $d'-1$ the local rule from $X$ until the first crossing of $Z$ is exactly $T_d$. Indeed $s(b^t-q)=Dt+1-q$ and the next $q-1$ prefixes add one successively. The block immediately before $X$ has drift $d-1$ since $b\nmid b^t-q$. All starts in $[0,2P)$ must enter this preceding block. The jump bound up to $Z$ is $P+O_b(h)<2P$ for large $h$. Thus the inputs at $X$ are within the domain used to define $R_h$. Their labels agree there since digit sums preserve the residue of the prefix modulo $m$.

These inputs first cross the internal cut at offset $P^2 b$ with one of the $R_h$ possibilities. Their offsets at $Z$ are therefore covered by (5) apart from the stated number of trajectories. On $[Z,2Z)$ the drift is $d'$. All the tests of Section 4 fit in that width and give (1) by deterministic continuation to $b^{2h+I+t+1}$. Its natural domain has length $d'-1+D(2h+I+t+1)<2P$ for large $h$.

Finally at any fixed physical drift $e$ take a repunit $U$ of length $d'-1-e$ and translate the whole test by $U b^{2h+I+t+1}$. The preceding block has drift $d'-2$, earlier jumps are $O_b(P)$ and every fixed earlier start enters at an offset below $2P$. The physical labels are unchanged. The bound (1) therefore also bounds the number of distinct meeting classes from any fixed finite collection of starts when the height is large enough. A bounded right side on an unbounded sequence proves the final assertion of the theorem. $\square$

No iteration of the gain in (1) is used. In particular $R_h$ is measured at $d$, while the new natural rank is measured at $d'-1$.
