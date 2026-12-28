# From one comparison estimate to the full meeting criterion

**Status.** Hand proof candidate. This gives a second proof for all sufficiently large integer bases. It uses a quantitative error for the unit comparison and a single estimate on three adjacent binary digits for the fast comparison. Neither short cycles nor long ones require separate merger arguments. Section 1 is a conditional implication at fixed bases. In particular $2^{36}$ in that section is **not** an unconditional starting base.

Let $b\ge2$, $D=b-1=2^\alpha m$ with $m$ odd. Write $s=s_b$ and $T_e(x)=x+s(x)+e$ with $e\ge0$ fixed, $x\ge0$ and $x+e>0$. Put $R=\lceil\log_2 D\rceil$. On a nonzero cycle $\mathcal R$ of doubling modulo $m$ take the lift of $-\mathcal R$ divisible by $2^\alpha$ modulo $D$. Use $\lambda=\Lambda(\mu)$ of [RotationIteration](../comparison/RotationIteration.md) for the uniform measure on the fractions of this lift with denominator $D$.

**Theorem.** For every sufficiently large $b$ and every $e$ the meeting criterion is
$$
    \boxed{\quad
       \exists i,j\ge0:\ T_e^i(x)=T_e^j(y)
          \quad\Longleftrightarrow\quad
       \exists k\ge0:\ x+e\equiv2^k(y+e)\pmod m .\quad}             \tag{1}
$$
The argument below isolates one normalized accuracy, $1/(100R^2)$, sufficient for all the comparisons once the elementary inequalities in Section 2 hold. It does not identify the smallest base at which that accuracy holds uniformly.

## 1. A sufficient estimate on a single cycle

Let $b\ge2^{36}$ and fix $\varepsilon$ with $1/b\le\varepsilon\le1/(100R^2)$. Define
$$
             \delta_-=\lfloor b(\lambda-\varepsilon)\rfloor,
        \qquad \delta_+=\lceil b(\lambda+\varepsilon)\rceil .
$$
Let $c_i$ be the exact finite-peak thresholds on the rotation orbits as in [ExactFloor](../comparison/ExactFloor.md). Two assumptions on the ordinary comparison suffice:
$$
 \begin{array}{ll}
   \text{upper:}& c_i\ge2-\delta_+\quad\text{on every orbit},\\
   \text{lower:}& \text{common early exit at } C=1-\delta_-
                  \text{ on the whole lift}.
 \end{array}                                                       \tag{2}
$$
Here common early exit has precisely the two clauses of [WeightedBridge, Section 1](WeightedBridge.md). In particular it implies $c_i\le C$: take a fixed sufficiently large height at clock zero in each required residue and let the target order increase. Under (2) **all** starts on $\mathcal R$ meet at every drift $e$.

The same implication will hold at any $b\ge10000$ where the numerical inequalities for [WiderGap](WiderGap.md) below can be checked directly. This observation makes it possible to use more precise input bounds without changing the physical construction.

## 2. The size of the two gaps

Write $c=\min c_i$, $\Delta=C-c$, and let $g_i$ be the first speed-$b$ coefficient on each orbit. We have
$$
          1-b\lambda-b\varepsilon\le c\le C
          \le 2-b\lambda+b\varepsilon,\qquad
                    \Delta\le2b\varepsilon+1 .
$$
By [BroadRows, Section 2](BroadRows.md), $-1/8\le\lambda\le1/6$. Thus $C\le\lceil b/3\rceil$ and $c+D-1\ge\lceil b/2\rceil+8$. The upper fast bound $g_i\le\lceil b/2\rceil+8$ of [FastLines](../comparison/FastLines.md) gives
$$
                     g_i-c\le(2/3+\varepsilon)b+8<0.68b .           \tag{3}
$$
This explains the wider gap allowance. The lower bound of [FastMoment](../comparison/FastMoment.md) gives
$$
         g_i-c> b/(24R)-2\sqrt b\log b-b\varepsilon-2
                        \ \ge\ b/(32R).                            \tag{4}
$$
For detail, $2^{R-1}<b\le2^R$ since there is a nonzero cycle. For $R\ge36$,
$$
       200R\log b\le140R^2\le2^{(R-1)/2}<\sqrt b,
  \qquad
       \frac1{24}-\frac1{100}-\frac1{100R}-\frac{2R}{2^{R-1}}
                        >\frac1{32}.
$$
The bounds start at $R=36$ and improve by increasing $R$. They hold independently of the cardinalities of the cycle and its rotation orbits.

Since $D>60R^2$, [CircularReturns](CircularReturns.md) needs at most $N=\lceil1.5R^2+22R\rceil\le3R^2$ consecutive failures. A smaller choice when there are fewer rotation orbits only helps. For $U=\Delta+N+1$, $W=\Delta+2$ use the weight
$$
                 r=\exp(-32R\log b/b).
$$
We have $W\le U$, $U+W+2\le b$ and $L_r r^{\min g_i-c}<1$ by (4), since $L_r=\sum_{j=0}^D r^j<b$. Also
$$
          U\log(1/r)\le22.4\left(0.02+
                    \frac{3R^4+2R^2}{2^{R-1}}\right)<0.455 .
$$
The last upper bound again decreases from $R=36$. Therefore
$$
       r^{-U}+r^b< e^{0.455}+0.001
                             <1+e^{-0.455}\le1+r^W .
$$
These are all the hypotheses of WiderGap, proving the fixed-base implication.

## 3. A uniform choice at large bases

Now take $\varepsilon=b^{-1/7}$. It is eventually at most $1/(100R^2)$. Use [PowerMargin](../comparison/PowerMargin.md) at this exponent, simultaneously on every cycle and rotation.

At $\delta_+$ the upper assertion and the pivot argument in Section 6 there give the linear bound on exact peaks at coefficient $1-\delta_+$, proving the first part of (2). At $\delta_-$ put $I=\lceil\log_2(2b)\rceil+4$. This is less than $\sqrt b$ eventually. At each clock $0\le i\le I$ write the height as
$$
                    x_i=i+\delta_-+d_i+Dn_i
$$
with $d_i$ the actual phase on the lift. If $n_i\ge0$, PowerMargin gives passage to every large power by its deadline with no negative output first. All sufficiently large inputs at these clocks have nonnegative count, uniformly in the phase.

For $i=0,1$ and negative count we have $x_i<i+\delta_-$. Until a negative output,
$$
              x_{i+t}=i+t+\delta_-+2^t(x_i-i-\delta_-)
$$
through clock $I-1$. Indeed all the nonnegative values in this formula are below $I+\delta_-<b$, as are the clocks, so the one-digit identity applies at every input. The last displayed value at clock $I-1$ would be negative. This proves the other early alternative, giving (2).

Every common nonzero label therefore meets by Section 2, with the **same** lower cutoff on $b$. Use [AlignedZero](../../../zero_cycle/notes/AlignedZero.md) on the zero label. For necessity the shifted residue doubles on every update. Since doubling is invertible modulo $m$, any common visit forces equality of cycles. This proves (1). $\square$

The [arithmetic checks](verify_single_cost.py) verify the common scalar inequalities. The only asymptotic hypothesis on the radix needed before the fixed-base argument is the accuracy of (2). This proof avoids the split by period and the separate coverage estimates of [AllLargeBases](AllLargeBases.md). It does not remove the need for further work on the remaining range of bases.
