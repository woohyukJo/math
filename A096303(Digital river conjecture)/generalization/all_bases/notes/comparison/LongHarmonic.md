# Relative harmonic passage times at growing arguments

Take a nonzero stable cycle of length $\ell\ge b^{3/4}$ in base $b$, in its prescribed doubling order. Use the full-cycle upper threshold $a_0$ and raised coefficient $C$ of [RaisedCoefficient](../rivers/RaisedCoefficient.md), and write
$$
 P=b^h,\quad Q=P/b,\quad L=\log b,\quad
 s=(\log L/L)^{1/3},\quad
 \beta=\Xi+\Lambda,\qquad K=\beta b/L .
$$
All logarithms are natural. Take the height limit first at each base. Here
$$
  \tfrac{1}{2}<\beta\le 2/3,\qquad
  1-U\le \Xi\le 1/2,\qquad U=1/2+O(b^{-1/5}),\quad
              a_0/b=-\Lambda+O(\exp(-sL/30))
$$
for all sufficiently large bases, by [HalfCell](../rivers/HalfCell.md), [GroupSpeed](GroupSpeed.md), [RelativeSpeedB](RelativeSpeedB.md) and [FasterMargin](FasterMargin.md). The symbol $s$ without a subscript denotes a scale, not a digit sum.

Consider the exact comparison at $a\ge C$, from clock zero with $0\le y(0)<P$ and normalized phase $y(t)-t+a-1\bmod(b-1)$ on the cycle:
$$
                    y(t+1)=y(t)+s_b(y(t))+a-s_b(t).
$$
Use the ordinary comparison from $y(0)\ge3b$, or the signed continuation of [HarmonicPassage](HarmonicPassage.md). Denote the first passage of $P$ by $T$. Set
$$
          x=(a-a_0+b\,y(0)/P)/K,\qquad \delta=(\log L)^3/L .
$$

**Theorem.** Uniformly for $2\le x\le sL$, with $\gamma_E$ Euler's constant,
$$
 \boxed{\qquad
 \log\frac{T}{KQ}=\gamma_E-x+
           O\big(e^{-x}+\delta x\big)+o_h(1).
 \qquad}                                                        \tag{1}
$$
In particular the error tends to zero for $x\to\infty$ throughout this range. An additive $o(1)$ in the ratio $T/(KQ)$ alone would not permit this conclusion. The estimate is used to locate a family of distinct first low cuts in [DenseTables](../rivers/DenseTables.md).

## 1. Lower bound

Use [HarmonicBound](HarmonicBound.md) with
$$
  K_-=(1-\delta)K,\qquad
  B_0=\lfloor (1-\delta/2)\beta b\rfloor,\qquad
  B_1=\lfloor (1-\delta/4)\beta b\rfloor,\qquad
                        \zeta=\delta/100.
$$
We give the details needed for a moving margin. In [SpeedEnvelope, (9)](SpeedEnvelope.md) the distance at entry zero for every increment $j\le B_1$ above $a_0$ is
$$
             D_* = 1-U-(a_0+j)/b\ge\delta\beta/8.
$$
Indeed $1-U-a_0/b=\beta+O(b^{-1/5}+\exp(-sL/30))$. Thus $\lambda_0D_*/2\ge\delta L/20$ eventually and $D_* e^{\lambda_0D_*/2}/100>2b^\zeta$. This proves $m(j)\ge b^\zeta$ in the notation of HarmonicBound. Further,
$$
 K_- e^{-(B_0-2K-2)/K_-}=o(1),\qquad
             \frac{B_1-B_0}{1+b^{1-\zeta}}\longrightarrow\infty .
$$
These are the small tail and the eight extra changes needed in its proof of (6). The two-digit translation and group argument use no lower bound on $\delta$ beyond these inequalities.

For the final grid start at the first multiple of $Q$ strictly above the entry in a limiting record. The increment in the starting grid index plus the coefficient increment is at most $Kx+1=O(sb)=o(B_0)$. Thus the levels through $B_0$ are available, including for the last nonnegative portion of a signed path. If $T/Q>2K$ the desired lower bound is automatic. Otherwise (7) there gives, with $\Phi$ the harmonic interpolant,
$$
                 T/Q\ge K_-\Phi((Kx+1)/K_-)-1-o_b(1)-o_h(1).     \tag{2}
$$
The same estimate holds for an ordered upper comparison from any entry clock, at $a\ge a_0$, with $y(0)$ in $x$ replaced by a bound for the entry height. It also holds for $0\le x<2$. As in HarmonicBound, the little-oh in height follows by passing to subsequences at each fixed base, allowing varying initial positions.

For $H_k=\sum_{i=1}^k1/i$ we have $H_k=\log k+\gamma_E+O(1/k)$. On $[H_k,H_{k+1}]$ the interpolant lies in $[1/(k+1),1/k]$. It follows that $\log\Phi(z)=\gamma_E-z+O(e^{-z})$ for $z\ge1$. The main term on the right of (2) is at least $b^{1-o(1)}$ for $x\le sL$. Taking logs gives the lower estimate in (1).

## 2. Upper bound

Use the integer schedule of [HarmonicPassage](HarmonicPassage.md), with
$$
 \begin{gathered}
 K_+=\lceil(1+\delta)K\rceil,\quad
 A=\lceil b(-\Lambda+L^{-5})\rceil,\quad
 B=\lceil b/2\rceil+50,\quad W=B-A,\\
               \rho=L^{-3},\qquad J=\lceil L^8\rceil .
 \end{gathered}
$$
We have $W/b=\beta+o(\delta)$ and $(A-a_0)/K=O(L^{-4})$. The knots in that schedule, for $1\le k\le b$, satisfy
$$
                 Z_k=(1+O(L^{-2}))K_+/k,\quad
                 X_k=(1+O(L^{-2}))K_+H_k .
$$
Consequently $X_{\lfloor b^{1-2\zeta}\rfloor}>W+2b^{1-\zeta}$, since $\delta L=(\log L)^3$ and $b^{-\zeta}=o(L^{-m})$ for each fixed $m$. Throughout these pieces $Z_k-J>b^\zeta$ and $b^\zeta>10/\rho$. In particular all the rounding and slope inequalities in (5)–(6) there hold, including $W+1+W/(b^\zeta-1)<0.8b$.

For clarity the ascent at the bottom of the induction still fits the new time allowance. In the verification of [UniformHarmonic, Section 2](UniformHarmonic.md) take
$$
 l_*=\lceil400+20\log L\rceil,\quad h_0=l_*+20,\quad
      \varepsilon=L^{-5}/4,\quad \tau=\varepsilon^2,\quad G=b^{-\zeta/2}.
$$
No growing auxiliary order is needed for the fast finish here. We have
$$
 h_0^2\tau=o(\varepsilon),\quad 2^{-l_*}=o(\varepsilon),\quad
 (\tau/32)^{h_0+1}=\exp(-O((\log L)^2))\gg G,\quad
                         N_{h_0}=b^{1/4-o(1)} .
$$
The errors $10/N_{j-1}$ and $b^{-1/3}$ are $o(G\varepsilon)$, and the smallest strip width is at least $\varepsilon/(32\cdot2^{h_0})=b^{-o(1)}$. The initial $O(1/(G\varepsilon))$ periods cost $o(b\varepsilon)$ digits in the estimates there. Also $\lceil4/G\rceil<b^\zeta$, $Gb/2>\lceil4/G\rceil$, $(100l_*+5)b<\varepsilon b^{l_*}/128$ and the recovery duration $O(b^3/\varepsilon)$ is less than $b^{l_*-1-1/3}$. This verifies the ascent, the unit comparison and its reverse bound as in that proof.

For the finish in [Interpolation, Section 5](Interpolation.md) when $d\ge W$ remove the actual starting clock, which costs at most $u+v_0+30$ digits there. The resulting excess over $iQ$ starts at clock zero, nonnegative, with coefficient at least $B-31$. By [SpeedB, part 1](SpeedB.md) the distance $(b-i)Q$ takes at most $(b-i)Q/b+1$ further clocks without going negative. For $i=0$ the target is a single power. This finish fits in three periods. All other waits and the extra completion are unchanged from HarmonicPassage. Thus its estimate (7) applies at every sufficiently large order.

Subtract $iQ$ with $i=\max(0,\lfloor y(0)/Q\rfloor-1)$ in position, exactly as in Section 3 of that proof. For $i>0$ the excess begins above $Q$ and remains nonnegative until the hit by the nonnegative-count comparison. The schedule uses
$$
              p=a+i-A=Kx+O(1+bL^{-5}),\qquad K_+\le p<W .
$$
On the piece $X_k\le p<X_{k+1}$ the time bound is $T/Q\le\lceil f(p)\rceil\le Z_k+1$. Since $H_k=p/K_++O(L^{-2}x+1/k)$, we get
$$
        \log k=x-\gamma_E+O(\delta x+1/k),\qquad 1/k=O(e^{-x}).
$$
Here $\delta x\le s(\log L)^3=o(1)$. This proves (1). $\square$

## 3. Inverting a known short passage

Suppose $C\le a\le C+3b^{1-0.01s}$ and an actual passage from a nonnegative entry at clock zero has
$$
  T/Q=j(1+o_b(1)),\qquad b^{1-0.025s}\le j\le b^{1-0.011s} .
$$
Include height errors tending to zero first. Then
$$
 \boxed{\quad
           y(0)/Q=K\big(\log(K/j)+\gamma_E+o_b(1)\big).
 \quad}                                                          \tag{3}
$$
In fact $x\le2$ is impossible by (2), since $j=o(K)$. If $x>sL$, subtract just enough whole intervals $Q$ in position so the new coefficient $a+i$ has $(a+i-a_0)/K=sL/2+O(1/K)$. The remaining entry is at least $Q$. Apply the schedule directly at $p=a+i-A$, aiming at the full $P$ in the translated coordinates. The true target $P-iQ$ occurs no later, since the excess stays nonnegative and the position digits add exactly until then. The resulting upper bound $O(K e^{-sL/2})$ for $T/Q$ contradicts the range of $j$. Hence $x$ is in the interval of (1) and tends to infinity by (2). Now $(a-a_0)/K=o_b(1)$ and (1) gives (3).

The [finite checks](verify_long_harmonic.py) use rational interpolation and integer prefixes. They do not estimate a cutoff in the base or replace the two limiting arguments.
