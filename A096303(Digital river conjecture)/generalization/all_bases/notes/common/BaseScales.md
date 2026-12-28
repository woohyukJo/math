# How large is the base in the asymptotic argument?

**No numerical sufficient cutoff has been established for [AllLargeBases](../rivers/AllLargeBases.md).** Its quantifiers give a single absolute threshold on $b$, independent of the nonnegative drift and the two starting values. At a fixed base, the orders used to construct meetings can then be taken as large as necessary. Increasing these orders cannot repair an inequality that involves the base alone.

This note measures three individual parameter choices and improves one of them. None of the examples gives a lower bound for a counterexample or for the smallest possible threshold of the theorem. Put $L=\log b$ (natural logarithm) and write $d=\log_{10} b$ when giving numerical examples.

## 1. Two explicit conditions

The choice $D_0=10^8$, $\lfloor b/10\rfloor>2D_0+100$ in [FastBracket](../comparison/FastBracket.md) requires
$$
                               b\ge 2\,000\,001\,010 .
$$
This is an integer condition on that comparison test.

Another restriction is already much larger. In [FasterMargin, Section 1](../comparison/FasterMargin.md) put
$$
    W=(L/\log L)^{1/3},\qquad h=\lceil10+W/2\rceil,\quad
    \tau=\exp(-L/(15W)),\quad N_h=\lfloor b^{1/4}\tau^{3(h-2)}\rfloor .
$$
The requirement $N_h\ge b^{0.12}$ implies
$$
                  \frac14-\frac{h-2}{5W}\ \ge\ 0.12 .              \tag{1}
$$
At $d=1\,290\,000$ one has $h=40$ and the left side is between $0.1198888$ and $0.1198889$. Thus this condition fails even with a base of more than a million decimal digits. At $d=1\,293\,550$ it still fails and at $d=1\,293\,551$ the displayed comparison passes. One must account for the jumps of the ceiling in $h$ when using such tests.

## 2. A large numerical loss from splitting one estimate

In [SpeedEnvelope, Section 7](../comparison/SpeedEnvelope.md) one sets
$$
      \sigma=\frac1{1000W},\qquad
       E=2(L^{150}/b)^{1-3\sigma}.
$$
There the main term $E$ is bounded by $b^{-1+4\sigma}$, with room also needed for error terms. For this main-term comparison alone,
$$
 \log_{10}\frac{E}{b^{-1+a\sigma}}
   =\frac{\log 2+150(1-3\sigma)\log L-(a-3)\sigma L}{\log 10}.       \tag{2}
$$
For $a=4$ the right side exceeds $46$ even at $b=10^{500\,000\,000}$. The transition for this isolated comparison lies between $d=527\,948\,361$ and $527\,948\,362$.

## 3. Keeping the sharper bound on the number of periods

An alternative avoids that particular loss. The total normalized increase is what is needed, so one can use
$$
              E+O(1/T)\le b^{-1+30\sigma},\qquad
                        \Delta+6\le b^{1-32\sigma}                 \tag{3}
$$
for sufficiently large $b$. The product is at most $b^{-2\sigma}$, the same final bound as from the exponents $4$ and $6$. As before, errors vanishing with the order are taken to zero at each fixed base first. Indeed $1/T=O(L^{60}/b)$, $\sigma L/\log L=W^2/1000\to\infty$, and [RaisedCoefficient, (1)](../rivers/RaisedCoefficient.md) gives
$$
        \Delta+6\le 2b\eta_b+7,\qquad \eta_b=b^{-(1000/30)\sigma}.
$$
Since $1000/30>32$, the second inequality of (3) follows. The same change works for $V=C-c_-+6$ in the cell bound of [FiniteMesh](../comparison/FiniteMesh.md) and the corresponding product with $V_0$ in [FiniteUnitBracket](../comparison/FiniteUnitBracket.md), using $C-c_-=2b\eta_b+O(1)$. Their exponent $1-2\sigma$ on $L^{150}/b$ only decreases the main term.

For $a=30$, (2) is positive at $d=2\,800\,000$ and below $-39$ at $d=3\,000\,000$. This illustrates the effect of changing the estimates. It does not check every constant even in (3).

The [rational checks](verify_base_scales.py) enclose the logarithms using a geometric tail for the series of $2\operatorname{arctanh}$ and the cube roots by integer bisection. They avoid constructing the bases. The remaining dependencies include fixed-margin compactness arguments, unspecified constants in asymptotic inequalities and uniform choices over the cycles. A sufficient numerical cutoff would have to bound all of them together. Even replacing an individual large exponent by a much smaller one does not fill the gap between the small-base formal proofs and the large-base argument.
