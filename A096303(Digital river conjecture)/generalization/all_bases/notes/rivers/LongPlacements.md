# Consecutive phase placements of length at least $\exp((\log\log H)^{1-o(1)})$

Keep $b\ge4$, $D=b-1$ and the fixed finite early list and drift of [ThickBridges](ThickBridges.md). We strengthen [CarryCost, (1)](CarryCost.md). There are intervals $[H,H+T)$ at arbitrarily large $H$ on which the same list merges at every height, with
$$
           \boxed{\qquad
           \log T\gg_b \frac{\log\log H}
                                {(\log\log\log H)^{209}} .
                      \qquad}                                       \tag{1}
$$
Constants may depend on the fixed data. In particular $T\ge\exp((\log\log H)^{1-\xi})$ for any fixed $\xi>0$, eventually on these intervals. The placements used at the different heights need not coincide.

The improvement comes from using the **signed** mean of the changes in a terminal part of the recursion, and paying for the only large error in that mean with a digit sum of known sign. The length cost of the latter will be linear in the number of digits of the largest multiplier.

## 1. Repetition of a cost without a change of sign

Use $N=b^p$ and the parameters $u,M,A_*,L$ in [CarryCost, (5)](CarryCost.md). Thus
$$
      M=b^u\asymp_b p(\log p)^{48},\qquad A_*=u^{44},\qquad L=40pA_* .
$$
Put $G=u^{120}$, $h=u^2$ as in [PackedColumns](PackedColumns.md), so $G=o(p)$. Write $s=s_b$. We need a nonnegative multiple $g_*(j)$ of $D$ with the following properties:
$$
 \begin{split}
  &0\le g_*(j)\ll_b p\quad (1\le j\le N),\qquad
                   g_*(j)=0\quad (1\le j\le b^{G/4}),\\
  &\sum_{j=1}^Y g_*(j)\gg_b pY
           \qquad(b^{G/2}\le Y\le b^{3G}) .                          \tag{2}
 \end{split}
$$
It suffices that $g_*(j)=s(jV)-v$ with $\log_b V+v=O_b(p)$ and $D\mid v$.

Here is the construction. Take $N'=b^{3G}$ and $J'=\lceil b^{G/3}\rceil$. Use $a,l$ of CarryCost, (4), at cutoff $N'$ and threshold $J'$, so $l=9G+8$ and
$$
                g'(j)=s(ja(b^l-1))-Dl,\qquad 1\le j\le N'.
$$
Take the least integer $r\ge p/G$ with $r\equiv1\bmod 4$, and put
$$
       V=a(b^l-1)\sum_{i=0}^{r-1} b^{4li},\qquad
                       g_*(j)=s(jV)-Dlr .
$$
Through $N'$ the fields of width $4l$ do not overlap in the products, so $g_*(j)=r g'(j)$. This gives the vanishing and, by (3) of CarryCost, the lower bound in (2) since $\log_b(Y/J')\ge G/7$ in its required range for large $p$.

For **every** $j\ge1$ we have $s(jV)\ge Dlr$. Indeed the exponents $4i\bmod r$ permute $0,\ldots,r-1$. Reducing the displayed sum modulo $b^{lr}-1$ proves that $V$ is a multiple of $b^{lr}-1$. Every positive multiple has digit sum at least $Dlr$, by repeatedly adding the quotient at $b^{lr}$ to the remainder until the result is below $b^{lr}$. This operation preserves the congruence and cannot increase the digit sum. The positive result must be $b^{lr}-1$. Finally the length of $V$ is $O(p)$, proving all the assertions.

## 2. Replacing the individual long columns

Use the selection of $j_0$, $J=j_0+1$ and the modified columns through $j_0$ from CarryCost, Section 2. They satisfy (1) of PackedColumns. In fact (6) of CarryCost gives the two bounds before modification. The one change is $O_b(Mu^{40})$ at $j_0\ge M/2$, and all later columns are deleted.

Apply PackedColumns to this list. Write $E(j)=s(jP)-s(jQ)$ for its signed difference, with
$$
              \log_b(2+P+Q)\ll_b M u^{161}
                            \ll_b p(\log p)^{209}.                  \tag{3}
$$
It agrees with the previous extension through $b^{G-20h}$, in particular throughout the prescribed part ending at $j_0$. For the whole recursion use
$$
              T'_j=E(j)-g_*(j)-A_*g(j),                              \tag{4}
$$
where $g$ is (2) of CarryCost at threshold $J$ and cutoff $N$. None of the two costs acts on indices $1,\ldots,j_0$.

For $1\le Y\le N-j_0$ we claim
$$
 \begin{split}
 -C_b pY &\le\sum_{j=J}^{J+Y-1}(E(j)-g_*(j))\\
         &\le C_b (u^{43}+\log_b(2+Y))Y .                           \tag{5}
 \end{split}
$$
If $J+Y-1\le b^{G-20h}$ use (9) of CarryCost and the elementary bounds of (2). For larger $Y$ subtract the prefix through $j_0$ from (2) of PackedColumns at $J+Y-1$. The subtracted sum is negligible since $J=O(M)$ and $\log_b Y\ge G-21h$ for large $p$. Now $M/u^{70}=o(p)$ by (5) of CarryCost. This proves the lower bound since $\log_b Y\le p$. For the upper bound the extra $M/u^{70}$ occurs only when $b^{G/2}\le J+Y-1\le b^{3G}$. There it is paid for by the lower estimate on $g_*$ in (2), since $g_*$ vanishes up to $j_0$. Elsewhere dropping $g_*$ suffices. This proves (5).

## 3. Why signed sums suffice

Use precisely the signed recursion (10) of CarryCost with (4), permitting the same fixed additions in its first steps. We give the estimates because an average of absolute values at the large multipliers was not proved in PackedColumns.

Every individual translation is $O_b(p(\log p)^{209})$ by (3), (2) and the digit bounds. The initial magnitude is at most $C_bN$. The whole range through $j_0$ is therefore below $N p^3$ for large $p$, by first crossing, since the digit costs up to that magnitude are at most $2Dp$. This justifies $|r_j|<b^L$. For a negative endpoint take the suffix from the last crossing below zero. Apart from the translations in (4) the crossing costs at most zero in a lower bound and every later negative input gains at least $DL-1-2Dp$. The first line of (5) applies to the **same suffix**, and $A_*g\le2DpA_*$. Thus $r_{j_0}\ge-O_b(pA_*)$ by $L=40pA_*$.

For a nonnegative endpoint take a suffix from the last negative input or the whole interval if none. If the length is $Y$, the nonnegative states inside it are $O_b((Y+1)p^3)$ using the pointwise bounds just obtained. In the case beginning with a negative input, discard that negative initial value in this upper estimate. In the other case $N=O(Y)$. Thus the positive digit costs are $O_b(\log_b(p+2)+\log_b(Y+2))$. Add (4) over the suffix, using the upper bound in (5). Exactly as in (12) of CarryCost this gives
$$
 \begin{split}
 r_{j_0}\le {}&O_b(pA_*)+C_bN\,\mathbf1_{\rm all\ nonnegative}\\
      &+Y\left[O_b\big(u^{43}+\log_b(2+Y)\big)
                -c_b A_*\big(1+\log_b(1+Y/J)\big)\right].
 \end{split}
$$
The bracket is at most $-c_bA_*/2$ and hence pays the initial height also in the second case. We conclude $|r_{j_0}|=O_b(pA_*)=o(M)$. The unchanged translation at $j_0$ and the ordinary part of RepeatedTranslations now give the same final rows as in CarryCost.

## 4. Realization and consequence

Use the positive field $P$ and the complementary field for $Q$, with spacing for products through $N$. This costs $O_b(p(\log p)^{209})$ digits by (3). Explicitly a field $V'$ with a minus sign is replaced by $b^c-1-V'b^{p+1}$, with $b^c>NV'b^{p+1}+N$, contributing $Dc-s(jV')$ as in CarryCost. Use such a field for $V$ of Section 1 and $A_*$ such fields for the last cost in (4). These additional fields cost $O_b(pA_*)$ digits. Place a complementary field at the units end to ensure that $Z$ is prime to $b$. The baselines and the resulting multiplier are divisible by $D$ since $T'_1$ is a multiple of $D$. We have obtained
$$
              T'_j=s(jZ)-v,\qquad \log_b Z+v\ll_b p(\log p)^{209}.
$$
All bounds in the physical placement of CarryCost, Section 4, apply with this $Z,v$ and the same $L$. In particular the signed formula is exact before entry to the ordinary part. Taking the interval length $T=N$ there yields
$$
                         \log_b\log_b H\ll_b p(\log p)^{209}.
$$
Inversion gives (1). $\square$

For sufficiently large $b$ on a label satisfying [ThickBridges, (5)](ThickBridges.md), a counterexample would thus require, at arbitrarily large orders $n$,
$$
         \log(2+B_1(n)+B_2(n))
                        \gg_b \frac{\log\log n}{(\log\log\log n)^{209}} .
$$
Here $B_1,B_2$ are the two counts of that note. In particular a bound $B_1(n)+B_2(n)\le\exp((\log\log n)^{1-\xi})$ for any fixed $\xi>0$ at all sufficiently large orders would suffice for that label. This is conditional. The argument does not replace the missing upper bound by an average over unrestricted heights.

The [checks](verify_packed_columns.py) include the repeated fields both before and after overlap and the signed suffix estimates.
