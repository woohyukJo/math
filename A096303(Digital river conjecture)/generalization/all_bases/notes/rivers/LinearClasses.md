# A linear bound in the number of phases

Write $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$, and $T_e(x)=x+s(x)+e$ on $x\ge0$, $x+e>0$. Meeting permits independent step counts. Let $N_e(\mathcal R)$ count the meeting classes on a doubling label $\mathcal R$ of $x+e\bmod m$. For a nonzero label let $\ell=|\mathcal R|$ and use $\omega=1-U-a_0/b$ on its negative stable lift as in [RadixCount](RadixCount.md).

**Theorem (hand argument).** For every sufficiently large radix $b$, uniformly in the nonnegative drift $e$,
$$
          \boxed{\qquad N_e(\mathcal R)\ll\ell/\omega^2
                      \quad(\mathcal R\ne0),\qquad
                      \sum_{\mathcal R}N_e(\mathcal R)\ll m .\qquad} \tag{1}
$$
All implied constants are absolute. In particular the total count has a linear bound in the number of phases. This does not give the conjectured count of one per label.

We use two different size allowances. The smaller one controls entrance to the physical blocks. A larger one is possible when counting the internal comparison records, at the cost of waiting one more cell before projecting them. A short terminating chain can then be charged in proportion to its length, even if the physical entrance test does not require a long chain.

## 1. Allowing a larger initial height

Take $C,\Delta$ as in [RaisedCoefficient](RaisedCoefficient.md), and write
$$
 J_0=\lfloor b\sigma\omega\rfloor,\qquad
 J=\lfloor b\omega/100\rfloor,\qquad K=\lfloor J/20\rfloor ,
 \qquad
          \sigma=\tfrac1{1000}(\log\log b/\log b)^{1/3}.
$$
Thus $\Delta=o(J_0)$ and $J_0=o(J)$. Fix one minimal rotation orbit of size $u$ and its first exact unit-speed coefficient $c$. Take $B=b^n$, $R=B/b$ and a nonnegative exact portion at coefficient $a=c+k$ with $0\le k\le2$, $c+k\le C$.

**Cell estimate.** On $[0,B]$ from height at most $JB/b$, at any entry clock, the peak is bounded by
$$
                            B+(2+3\Delta)R+O_b(n) . \tag{2}
$$
On the next cell $[B,2B]$ the peak is at most $2B+O_b(n)$, and on every subsequent cell of index $j$ through the input before $bB$ it is at most $(j+1)B+O_b(n)$. A first hit of $jB$ by its clock, or a miss with $x(jB)\ge(j-1)B+JB/b$, projects to the usual single-cell data at every $j\ge3$.

To prove (2), a first hit of $B$ before $(k+2)R$ is impossible for large $n$. Indeed apply [SpeedEnvelope, Section 6](../comparison/SpeedEnvelope.md) from initial fraction $\omega/100$. Its parameter $D_*$ is at least $0.9\omega$, since $\Delta/b=o(\omega)$. The number of excluded time units $R$ tends to infinity with $b$, uniformly because $\omega\gg(\log b)^{-2}$. We only need four units.

After the first hit consider each nonnegative excess over $B$ in this cell. Subtract $B$ in space and $(k+2)R$ in time. Until any first attainment of $2B$, both prefixes add exactly and the adjusted coefficient is
$$
                              c+k+1-(k+2)=c-1 .
$$
The entry is $O_b(n)$ and the normalized phase remains in the same minimal orbit. If $c=a_0$, use the subcritical bound. Otherwise use [FirstUnitCoefficient, (6)](../comparison/FirstUnitCoefficient.md) at $c-1$ with spatial cell $R$. The list is empty by minimality of $c$ and the entry fits its initial allowance. The peak of the excess through the remaining clocks is at most $(2+3\Delta)R+O_b(n)$, which excludes $2B$ and proves (2).

At the second cell the inherited excess above $B$, when present, is therefore below $J_0 B/b$. This is within the smaller allowance of [SpeedEnvelope, Section 7](../comparison/SpeedEnvelope.md). So are all fresh crossings. Use the original one-cell bound on the excess by removing $B$ from both coordinates. This gives the claimed second-cell bound, then the same argument works in the later cells. The assertion also holds for original entries after the first cell, since they are below $B$. The projection from cut three onwards follows as in [LayerCounts](../comparison/LayerCounts.md) from $O_b(n)$ entry into the last matched cell. Notice that the larger general allowance has not been used to claim an $O_b(n)$ excess at cut one.

At $k=0$ we have a further consequence. Through any clock $dB$ with $3\le d\le b$, terminal positions above $(3+3\Delta)B+O_b(n)$ must use the continuing record at $(dB,dB)$. Indeed the last nonnegative portion above $2B$ in the third cell begins with polynomial height. A record there continues by FirstUnitCoefficient. Otherwise a miss larger than $n^5$ delays every subsequent crossing of $3B$ beyond the late bound of that note. This is the second observation of LayerCounts, Section 1, with the decisive cut moved from two to three. For a terminal position specified at the deadline the record determines the value, including the steps after an early hit.

## 2. The larger allowance in the image count

Define $\mathcal H_{k,n},G_{k,n},N_n,\rho_n,Z_{1,n},Z_{2,n}$ as in [QuantitativeImages, (3)](../comparison/QuantitativeImages.md) with the present $J,K$. The entries for a single-cell list are still bounded by $n^{12}$. A cut is high if it gives a hit or the specified high miss. For paths from the larger initial allowance of Section 1 use only cuts of index at least three for projection. For the polynomial entries at scale $n+1$, all cuts starting with index two project as before. Include all realized regular high-to-high transitions in $G_{k,n}$. They agree on overlaps by the signed rule, and a realized high-to-low transition cannot have a high successor elsewhere.

We spell out the changes giving the two estimates
$$
                 \langle Z_1\rangle\le u,\qquad
                 \langle Z_2\rangle\ll b(b/J)u. \tag{3}
$$
The brackets denote the upper mean over exponents at fixed base, and the second inequality is used only when $c+2\le C$.

At a low cut $j$ remove time $jB$ and position $(j-1)B$ as before. The last nonnegative portion in the translated coordinates begins at most at $JB/b$. This follows from the low condition or a later crossing or original start. Its coefficient drops by one. If the terminal clock is $dB$, there are $d-j$ remaining cells. No hit of $dB$ is possible: with two or more cells left the peak is at most $(d-1)B+O_b(n)$ by Section 1. With just one use (2), where $(2+3\Delta)/b<1/2$. If the low cut itself is final the assertion is immediate.

* For $\mathcal H_{1,n+1}$ test indices two through $K+2$. At a low index here the adjusted coefficient is $c$ and the translated terminal requirement exceeds $(3+3\Delta)B+O_b(n)$. Thus the terminal position is in the single shifted list of size $u$, independent of the index. If all are high, the cut at $K+2$ lies in $\operatorname{im}G_{1,n}^K$. Hence $N_{n+1}\le N_n-Z_{1,n}+u$ and the first mean bound follows.
* At coefficient $c+1$ with entry up to $JB/b$, consider the union of terminal data over $b-3J\le d'\le b$ with endpoint at least $JB/2$. Start testing at cut **three**. If every cut through the last is high the record projects. If a low cut occurs by $K+3$, the small option has height at most $(K+5+3\Delta)B+O_b(n)<JB/2$. The shifted list of at most $u$ deficits does not depend on $d'$. Otherwise charge the last high record before the first low cut. Its terminating component contributes at least $K$ to $Z_{1,n}$. As in QuantitativeImages, Section 3, there are at most $b$ possible relative deficits for each such record over the whole union, because only the number of remaining cells is needed. This gives the same bound $E_n=u+(b/K)Z_{1,n}$ for the nonprojected data.
* At the next height each miss of deficit at least $\epsilon bB$ is either among these $E_n$ data or projects with unchanged deficit at least $(b\epsilon)B$. Thus the count of misses of $\mathcal H_{1,n}$ at relative deficit at least $\epsilon=b^{-22b}/2$ has upper mean $O(b(b/J)u)$ by $22b+1$ iterations.
* For $\mathcal H_{2,n+1}$ test indices two through $K+3$. A path high there has a record in $\operatorname{im}G_{2,n}^{K+1}$. At a low cut there the reduction uses the union in the second item. Except for the $E_n$ data and large projected misses of the third item, every outcome lies within $b^{-22b}B$ of $(b-1)B$. This includes the actual deadline positions of projected hits by their bounded leads. By QuantitativeImages, Section 1, these near outcomes give at most $u$ images under the next transfer. The other costs are additive since restoring a translated deficit always adds $B$. Telescoping the resulting bound for $\rho_{n+1}$ as in (7) there proves the second inequality of (3).

## 3. Short terminating chains and the original physical interval

We now require only the smaller terminal interval
$$
                         [J_0 B,(d-J_0)B],\qquad
                          b-2J_0\le d\le b . \tag{4}
$$
The internal high test still uses $J$. For a terminating component of $G_{1,n}$ let $l$ be its maximum number of consecutive vertices. It contributes at least $\min(l,K)$ to $Z_{1,n}$, by the longest-chain argument of QuantitativeImages. At a **fixed horizon**, if we test starting at index $j_0$ and the first low cut is later, the number of high cuts before that low cut is between one and $\min(l,b)$. This number fixes the index of the terminal high record, which in turn fixes the remaining output. Thus the whole component accounts for at most
$$
                       \min(l,b)\le(b/K)\min(l,K)
$$
outcomes. For $G_{2,n}$, if the first **two** tested cuts are high, use instead
$$
                 \min(l-1,b)\le (b/K)\min(l-1,K).
$$
Its charge to $Z_{2,n}$ is at least $\min(l-1,K)$, since the first image omits the initial vertex of a longest terminating chain. This is the point at which the short lengths matter.

For paths at $c+1$ with entry at most $JB/b$, test from index three. A low cut there would give at most $(5+3\Delta)B+O_b(n)$ or a shifted value $(d-1)B+O_b(n)$ by Section 1. Neither is in (4). A later low cut must occur because the terminal cut is low. The component argument bounds the number of endpoints by $(b/K)Z_{1,n}$. The same proof works with $J_0/2$ in place of $J_0$ and $b-3J_0\le d\le b$.

For paths at $c+2$ from the polynomial entry of LayerCounts, a low cut at two or three reduces to one of two fixed horizons at $c+1$, with translated endpoint in the enlarged interval just covered. Otherwise at least two successive high cuts occur before the first low one. Consequently the number of endpoints in (4) is bounded by
$$
                    2(b/K) Z_{1,n}+(b/K)Z_{2,n} .
$$
By (3) the upper mean is $O(b(b/J)^2 u)$, now with $J$ a fixed multiple of $b\omega$ up to rounding.

## 4. The original river

Use the four blocks and the list $\mathcal S_h$ of RadixCount with the original physical allowance $J_0$. The preceding bounds show that for arbitrarily large $h$,
$$
                    |\mathcal S_h|\ll b\omega^{-2}\ell .
$$
The smaller allowance in (4) is exactly what is needed in those blocks. The proof of RadixCount, Sections 2–4, uses the size of this list only in the final averaging over lengths. It gives
$$
                         N_e(\mathcal R)\le\ell+
                       100|\mathcal S_h|/b\ll\omega^{-2}\ell .
$$
Finally $\omega\gg H_\mu^2$ in the notation of RadixCount, Section 5. By (5) there the sum of $\ell H_\mu^{-4}$ over nonzero labels is $O(m)$. Including the single zero class proves (1). $\square$

The [integer checks](verify_linear_classes.py) cover the extra prefix removal, the fixed-horizon charges on short chains and the restored deficits. The constants from stabilization are not used as radix-uniform counts in this proof.
