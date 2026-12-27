# A harmonic law for the first passage at scale $b/\log b$

Use the notation and the nondegeneracy assumption of [HarmonicBound](HarmonicBound.md), with the full nonzero stable cycle, $L=\log b$, $K=\beta b/L$, $P=b^h$, $Q=P/b$. Consider
$$
                y(t+1)=y(t)+s_b(y(t))+a-s_b(t),\qquad
                          0\le y(0)<P .
$$
The normalized phase $y(t)-t+a-1\bmod D$ is on the prescribed cycle. Allow the signed continuations below zero in [SignedFront](SignedFront.md), with signed order $h$, or use the ordinary rule from a sufficiently large input, for instance $y(0)\ge3b$. Let $T$ denote the first clock of attaining $P$.

Set
$$
      x=\frac{a-a_0+b\,y(0)/P}{K},\qquad a\ge C,\qquad x=O(1),        \tag{1}
$$
where $C$ is the raised coefficient from [RaisedCoefficient](../rivers/RaisedCoefficient.md). Since $C-a_0=o(K)$ the two references are equivalent in the normalized expression.

**Theorem.** Away from $x=1$ we have, with height tending to infinity first at each base,
$$
 \boxed{
 \begin{array}{ll}
 T/P=1+o(1),& 0\le x\le1-\delta,\\
 T/(KQ)=\Phi(x)+o(1),& x\ge1+\delta,
 \end{array}}                                                       \tag{2}
$$
for every fixed $\delta>0$. Here
$$
 H_k=\sum_{i=1}^k\frac1i,\qquad
      \Phi(x)=\frac{1+H_k-x}{k}\quad(H_k\le x\le H_{k+1}).
$$
In particular at $x\to H_k$ for fixed $k\ge2$, the time in units of $KQ$ tends to $1/k$. This identifies a scale on which the logarithmic exponent of [PassageExponent](PassageExponent.md) alone gives the same leading exponent for both behaviors.

The lower time bounds are those of HarmonicBound on the last nonnegative portion before the hit. On the slow side the upper bound is the deadline at $C$ and larger coefficients by the lower part of [FasterMargin](FasterMargin.md), with the initial count or its short signed recovery as in RaisedCoefficient. In (1) $|a|\le b/5$ for large bases. For the fast side take fixed $0<\eta<\inf\beta/10$ sufficiently small and write
$$
 \begin{split}
 K_+&=\lceil(\beta+\eta)b/L\rceil,\qquad
 A=\lceil b(-\Lambda+L^{-2})\rceil,\qquad B=\lceil b(\Xi+\eta/3)\rceil,\\
 W&=B-A,\qquad \rho=L^{-3},\qquad J=\lceil L^8\rceil .
 \end{split}                                                        \tag{3}
$$
Then $A-a_0=o(K)$, $W/b=\beta+\eta/3+o(1)$ and $W/b<0.7$. The small change in slope and the padding $J$ below allow integer waiting times at every depth.

## 1. A schedule with integer clocks

Use the real numbers
$$
     Z_1=K_+,\qquad Z_{k+1}=\frac{kZ_k}{k+1+\rho},\qquad
     X_k=\sum_{l=1}^k Z_l .
$$
For $X_k\le z\le X_{k+1}$ define $f$ by linear interpolation between $Z_k-J$ and $Z_{k+1}-J$. Its slope is $-(1+\rho)/k$. For $1\le k\le b$,
$$
          Z_k=(1+O(\rho L))K_+/k,\qquad
          X_k=(1+O(\rho L))K_+ H_k ,
$$
by taking logarithms of the product of $i/(i+\rho)$ for $2\le i\le k$. For some fixed $\zeta>0$ depending on $\eta$ every piece needed up to $W+2b^{1-\zeta}$ has $k\le b^{1-2\zeta}$ and $f\ge b^\zeta$. Indeed choose $\zeta$ small enough that $(1-2\zeta)(\beta+\eta)>\beta+\eta/2$ uniformly. For bounded $z/K_+\ge1$,
$$
                    f(z)/K_+=\Phi(z/K_+)+o(1).                      \tag{4}
$$

Begin a period with integer $K_+\le d<W$ and $v=0$ or $1$, requiring $d-v\ge K_+$. Start a counter $l=0$. While $z=d+l-v\ge K_+$, make a step
$$
                     v\gets v+\lceil f(z)\rceil,\qquad l\gets l+1 .  \tag{5}
$$
Write $N$ for the final $l$ and $v_e$ for the final $v$. We claim
$$
 \begin{split}
       1\le N&\le 1+W/(b^\zeta-1),\\
       0&\le d+N-v_e<K_+,\qquad v_e\le W+N<0.8b,\\
                         f(d)-f(d+N)&\ge1 .                         \tag{6}
 \end{split}
$$
Indeed $z$ decreases by at least $b^\zeta-1$ and its last value is nonnegative since $f(z)\le K_+-J$. For the final assertion take $X_k\le d<X_{k+1}$. The map $z\mapsto z+1-\lceil f(z)\rceil$ is nondecreasing and at least $z-f(z)$. From $z\ge X_k-1$ it gives a value at least $X_{k-1}$ for $k\ge2$ since $f(X_k)=Z_k-J$ and the slope magnitude is at most two. A step at any $z\ge X_i$ gives at least $X_{i-1}$ for $i\ge2$. Therefore $N\ge k$.

If $k\ge2/\rho$, the indices on $[d,d+k]$ are at most $k+1+k/b^\zeta\le(1+\rho)k$ since the pieces have length above $b^\zeta$. Thus integrating the slope gives the required drop. If $k<2/\rho$ and $d+k\le X_{k+1}$ it follows directly. Otherwise the initial $z$ exceeds $X_{k+1}-k-1$. Since $J>3(k+1)$, the same first step gives at least $X_k$, so $N\ge k+1$. Over $[d,d+k+1]$ the index is at most $k+1$ by the length bound, again giving the drop. This proves (6).

## 2. Applying the schedule to the comparison

We prove the following lower comparison assertion at all orders $h\ge h_0(b)$. Take integer $p$ with $K_+\le p\le W$, coefficient $A+p$, signed digit order at least $h$ on negative inputs and ordinary digits on nonnegative inputs. Allow extra nonnegative multiples of $D$ with the same phase rule. Start at clock zero through 30 with any nonnegative input. Then $P$ is reached by
$$
                             \lceil f(p)\rceil Q                     \tag{7}
$$
without leaving through the lower edge of the signed chart.

Here are the initial estimates. In [Interpolation, Sections 2–4](Interpolation.md) we use the following choices.

* The lower comparisons at speed one need coefficients between $A$ and $A+K_++O(1)$, with the margin $L^{-2}/2$ above $-\Lambda$ in the normalization by $b$. Use the same margin for the reverse estimate (9) there. The comparison at speed $b$ has fixed slack since the coefficient there is at least $B-31$.
* For the base of the induction take $l_*=\lceil300+10\log L\rceil$ and $h_0=l_*+20$. In the variable-order verification of [RelativeFront, Section 1](../rivers/RelativeFront.md) take $\varepsilon=L^{-2}/4$ and $G=b^{-\zeta/2}$ there, reducing $\zeta$ below $1/10$ if necessary. With $\tau=\varepsilon^2$ one still has
$$
      h_0^2\tau=o(\varepsilon),\quad 2^{-l_*}=o(\varepsilon),
          \quad(\tau/32)^{h_0+1}=b^{-o(1)}\gg G,\quad
                        N_{h_0}=b^{1/4-o(1)} .
$$
  The successive widths are at least $\varepsilon/(32\cdot 2^{h_0})=b^{-o(1)}$. The first $O(1/(G\varepsilon))$ periods have digit cost $o(b\varepsilon)$, $Gb/2>\lceil4/G\rceil$ and $(100l_*+5)b<\varepsilon b^{l_*}/128$. The short recovery duration $O(b^3/\varepsilon)$ fits below $b^{l_*-1-1/3}$. These verify the bounds used there for the ascent and the reverse comparison with the new parameters. At order $h_0$ the ascent uses at most $\lceil4/G\rceil<b^\zeta$ periods, proving (7). These initial arguments do not use the schedule of RelativeFront.

For the induction write $R=Q/b$. At the start of period $u$ at time $uQ$ we have completed $i$ position intervals of length $Q$. This means $y\ge iQ$ at time $uQ+v_0R$ or within 30 steps thereafter, with $v_0=0$ at $u=i=0$ and $v_0=1$ later. Put
$$
                               d=p+i-u .
$$
Stop on attaining $P$. If $d\ge W$, the speed-$b$ comparison finishes within three periods as in Interpolation, Section 5. Its coefficient after removing the position prefix and actual starting clock is at least $A+d-v_0-30\ge B-31$.

Otherwise apply (5) starting at $v=v_0$. At each scheduled clock $uQ+vR$ there is a restart within 30 steps with position at least $(i+l)Q$. To reach $(i+l+1)Q$ the signed comparison at one lower order has coefficient
$$
                  A+p+i+l-u-v=A+z,\qquad K_+\le z<W .
$$
Indeed the two prefixes add exactly in position until the new target, including the signed continuation on the lower side, and the clock addition costs at most $u+v$ by subadditivity. All extra gains are multiples of $D$ with the correct phase. By induction the target is attained within $\lceil f(z)\rceil R$ clocks from the scheduled origin. If the target is already attained we can wait directly. Apply the wait of Interpolation, Section 3, at the new clock. Its required lower bound on the coefficient follows because the updated $z$ stays nonnegative. The time remains inside the period by (6).

After $N$ steps, at level $(i+N)Q$ the reduced coefficient is
$$
                     A'=A+d+N-v_e,\qquad A\le A'<A+K_+ .
$$
In particular the schedule stops **before** the reduced coefficient can drop below $A$. Apply the extra completion of Interpolation, Section 4. At clock $(u+1)Q$ it gives at least $(i+N)Q+(b-v_e-1)R$ unless already finished, by the unit comparison and its reverse bound at $A'$. From this pivot the coefficient becomes $A'+b-2$, above $b/2+8$, and the remaining distance is $(v_e+1)R$. This gives level $(i+N+1)Q$ by $(u+1)Q+R$ and a new restart within 30 steps. All the complementary estimates used there have the margins specified above.

Thus at the next period $d$ has become $d+N$. In particular on each later application $d-v_0\ge K_+$ since the first increment was at least one. This explains why the initial cell can start exactly at $p=K_+$. By (6) a complete period decreases $f$ by at least one. As long as $d<W$ we have $u\le f(p)-f(W)$. Therefore all period indices are below $b-1$ and the last three periods fit since $f(W)\to\infty$. This proves (7) at each successive order.

## 3. The initial spatial prefix

If $x\ge1+\delta$ in (1), take $i=\max(0,\lfloor y(0)/Q\rfloor-1)$. Until a hit of $P$ subtract $iQ$ in position. If $i>0$, the new entry is at least $Q$ and the coefficient is $a+i$. The rule remains ordinary and nonnegative up to the hit by the nonnegative-count estimate of FasterMargin. If $i=0$ the original signed convention applies. Write $p=a+i-A$. For sufficiently small fixed $\eta$ we have $K_+\le p<W$ since
$$
              p=Kx+o(K),\qquad K_+/K=1+\eta/\beta+o(1).
$$
The desired translated target $P-iQ$ is at most $P$, so (7) and (4) give
$$
              T/Q\le K_+\big(\Phi(p/K_+)+o(1)\big).
$$
Letting $\eta$ decrease, with the height cutoff always taken at fixed base and margins, proves (2). $\square$

The [checks](verify_harmonic_passage.py) implement the scheduling inequalities on a rational grid and the change in leading digits. The large-base conclusion is a hand argument. See [HarmonicRuns](../rivers/HarmonicRuns.md) for the exceptional blocks.
