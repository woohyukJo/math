# Grid bounds at every height on every nonzero cycle

Use a stable nonzero doubling cycle modulo $D=b-1$, with $\ell$ elements and normalized distribution $\mu_b$. In the physical application it is the negative of the stable lift of the label. Let
$$
 L=\log b,\qquad \beta=\Xi(\mu_b)+\Lambda(\mu_b),\qquad K=\beta b/L,
 \qquad \Delta=C-a_0 .
$$
Here $a_0$ and $C$ are from [RaisedCoefficient](RaisedCoefficient.md). By [UniformHarmonic](../comparison/UniformHarmonic.md), $\beta\gg L^{-2}$, $\Delta=o(K)$ and both the passage estimates and the discrete increment rule of [HarmonicSteps](HarmonicSteps.md) hold for **every** such cycle. The constants implicit below can depend on the fixed interior margins and size bounds of the respective notes. Take the height limit at each base first.

**Theorem.** Without any hypothesis on the cycle moment the following assertions hold.

1. In [RepeatedCells, (3)](RepeatedCells.md), the upper mean of the number of exceptional pairs is
$$
                             O(\ell/(L\beta^2)).                    \tag{1}
$$
2. Both monotonicity assertions of [GridDescent](GridDescent.md) hold. Over $a\le m\le c$ in its range (2) at any fixed index, the number of outputs at every sufficiently large order is at most
$$
                          (c-a+2)\ell+O(\ell/(L\beta^2)).           \tag{2}
$$
   The error term bounds all outputs missed by the grid over this entire interval. The same two estimates apply on a minimal rotation orbit with its size in place of $\ell$.
3. The conclusions of [SeparatingStates](SeparatingStates.md) hold, in particular the following physical one. Write $P=b^h$, $H=Dh$. Run the consecutive blocks with coefficients $C+j$ for $j$ decreasing from $\lfloor0.93K\rfloor$ to zero. Let $\mathcal S_h$ be all first offsets at the end from stable entrances on the label with offset at most $P+H+O_b(1)$ in the first block. Then
$$
                 \boxed{\qquad
              \limsup_{h\to\infty}|\mathcal S_h|=o(K\ell).
                        \qquad}                                    \tag{3}
$$

The proof must allow the width of the speed transition to tend to zero. In particular an upper estimate with a fixed margin in a normalized coefficient does not justify extending the grid argument. We give the needed replacements below.

## 1. The count of repeated comparisons

Use [RelativeSpeedB, (3)](../comparison/RelativeSpeedB.md) with a fixed parameter $1/200$. Denote its $U',\omega'$ by $\bar U,\bar\omega$. Thus
$$
  \bar\omega=1-\bar U-a_0/b\asymp\beta,\qquad
  J=\lfloor b\bar\omega/100\rfloor,\quad W'=\lfloor J/20\rfloor,
  \qquad \Delta=o(K),\qquad K=o(W').
$$
Use this $J$ for the internal high cuts of [LinearClasses, Sections 1–2](LinearClasses.md) and $W'$ for the length of the chains in that argument. Its first-cell bound still holds. In fact at coefficients $c_r+k\le C$, $k\le2$, and initial fraction $\bar\omega/100$, the distance in [SpeedEnvelope, (9)](../comparison/SpeedEnvelope.md) with the new origin is at least $0.9\bar\omega$. The excluded time in its smaller periods tends to infinity and the argument only requires four. After a first hit the upper estimate at $c_r-1$ is unchanged. The excess then fits the **original** smaller allowance of SpeedEnvelope, Section 7, since $2+3\Delta=o(b\sigma\omega)$ there. All later uses of that smaller allowance are unchanged.

The low-cut reductions of LinearClasses use $W'\asymp J$, $\Delta=o(W')$ and $J\le b/100$. For projection at polynomial entrance heights the ordinary smaller allowance still applies. In [LogarithmicCount, Section 1](LogarithmicCount.md) the displaced input test remains at a coefficient at most $C$. It uses the original [ShorterShifts](../comparison/ShorterShifts.md), with $O(b/L)$ contributing orders. Thus on one minimal rotation orbit of size $u$, with these new internal cuts, the losses satisfy
$$
       \langle Z_1\rangle\le u,\qquad
       \langle Z_2\rangle\ll (b/L)(b/J)u\ll bu/(L\beta).
$$

Now take the repeated comparison $G_j$ of RepeatedCells, with index $\eta K\le j\le(1-\eta)K$. At order $n$, $B=b^n$, $R=B/b$, its lower and upper intermediate cutoffs are $\eta K R/4$ and $M K R$. Sections 1–3 of that note use the slow-side time bound from a small entry, the fast-side bound with $\Phi(M)<\eta/20$, and the inequalities $\Delta=o(K)$ and $K=o(b)$. UniformHarmonic gives both time estimates, including the lower bound $(b-2)R-o_n(B)$ used on the last three intervals. In the large-entry test take the relative slack of UniformHarmonic small in terms of $\eta$ and $M$. The boosted coefficients $C+j+D-v$ with $v=O(K)$ are still in [SpeedB, part 2](../comparison/SpeedB.md) since $C/b=-\Lambda+o(1)$, $|\Lambda|\le1/6$.

For the union in Section 4 of RepeatedCells the first-layer cost is $O((b/K)Z_1)$ and the second-layer cost is $O((b/W')Z_2)$. Indeed the horizon interval has length $O(K)$, and for each late component of length $s\gg K$ one has
$$
       \min(b,s+O(K))\ll(b/W')\min(s-1,W').
$$
The early components reduce to the first layer with the internal allowance $J$. The threefold multiplicity of $w+jR$ is independent of these parameters. Hence the upper mean of the intermediate pair count on the orbit is
$$
       O\left(\left(\frac bK+\frac{b}{L\beta^2}\right)u\right)
                       =O\left(\frac{bu}{L\beta^2}\right).
$$
Each endpoint in (1) requires at least $b/4$ distinct pairs, shared by at most three endpoints as in RepeatedCells, Section 5. This proves (1).

## 2. Agreement at speed $b$ with a shrinking margin

For any fixed $M_0>0$ take coefficients
$$
             A=b+c',\qquad |c'-a_0|\le M_0 K .
$$
Then $|c'|\le b/5$ and $|c'-a_0|/b=o(\bar\omega)$. We claim that [SpeedBRecords](../comparison/SpeedBRecords.md) applies at these coefficients, and that the positive input allowance for agreement after four cells in [GridDescent, Section 1](GridDescent.md) can be taken to be $\bar\omega/16$ in units of a spatial cell.

First use $E=b^k$, $Q=E/b$. On a nonnegative portion at coefficient $A$ with the prescribed rotation, entering at any clock in $[0,Q]$, the following peak bounds hold:
$$
 \begin{array}{c|c}
 \text{entry at most} & \text{peak through clock }Q\text{ at most}\\ \hline
 \bar\omega E/16&E+b^{-1/4}E\\
 b^{-1/4}E&E+\bar\omega Q/16\\
 \bar\omega Q/16&E+O_b(k).
 \end{array}                                                        \tag{4}
$$
Use only the upper argument of [OneGapSynchronization, Sections 1–2](../comparison/OneGapSynchronization.md), before the appeal to a record table. Here are the margins. The upper ceiling (7) of [SpeedBCeiling](../comparison/SpeedBCeiling.md) is independent of phase. In the first row it excludes a hit of $E$ before $(1-\bar\omega/8)Q$. On the excess after a hit, remove $E$ in space and the leading digit $d=\lfloor(1-\bar\omega/8)b\rfloor$ in time. Its coefficient $a'=A+1-d$ satisfies
$$
                     1-\bar U-a'/b\ge 3\bar\omega/4 .
$$
Up to excess $b^{-1/4}E$ the further position digit costs at most $b^{3/4}+1$. By the new version of SpeedEnvelope, (2), the total increase of any fresh portion in units of $E$ is at most
$$
             2(L^{150}/b)^{1/2}+O(L^{60}/b)+o_k(1)<b^{-1/4}.
$$
In the second row take $d=\lfloor(1-b^{-1/13})b\rfloor$. Use the distance $\min(1-\bar U-a'/b,\bar\omega)=(1-o(1))\bar\omega$ in the proof of SpeedEnvelope, (9). The actual coefficient and phase do not change. The bound uses zero growth at any subcell below threshold. With $\nu=0.96$ in that proof at spatial scale $Q$, the number of excluded periods of length $Q/b$ is $b^{0.96-o(1)}$, more than $2b^{12/13}$, and the excluded level is below $\bar\omega Q/16$. The third row follows by the first row on $b$ smaller matched cells and the final two time digits. Indeed $A+1-D-\lfloor3b/4\rfloor\le-\lceil D/2\rceil-3$ and $b^{-1/4}<\bar\omega/16$ eventually.

The first row of (4) implies the invariant allowance (2) of SpeedBRecords at $\theta=\bar\omega/16$. Its Sections 2–4 therefore give bounded first-hit leads and overshoots for entries at most $\theta E/b^3$ and the unique exact record per tag from nonnegative polynomial inputs at clock zero, one or two. The remaining restrictions there are $|c'|\le b/5$ and the nonzero stable cycle hypothesis. At the interior cut $jE$ with clock $jQ$, $1\le j<b$, the bounded-lead assertion follows by projecting the last cell from the preceding cut. Its entry is polynomial in $k$ over that pivot by the same proof at spatial scale $bE$.

For a signed entry of size $O_b(k)$ on either side of zero and of signed order $k$, the conclusion on the unique first record is also valid. Indeed in ShorterShifts the lower proof uses $0.8b\le A\le1.2b$, the boosted comparison and the choice of the order $m$ there. It gives a lower bound $bt-O_b(k)$ on the last half of the first cell until a hit. The matching upper allowance just proved applies since $b^{-m-4}<\theta/b^3$. In the fixed shift at the end of [FiniteClasses, Section 1](FiniteClasses.md) one needs only $A-1\ge\lceil b/2\rceil+8$ and the record and recovery assertions of SpeedBRecords. Thus the argument of ShorterShifts, Section 4, goes through with the same range of signed inputs. In particular this proof permits any fixed multiplier of $k$ in a negative entry.

Return to GridDescent, (5), where the spatial cell is $V=B/b$. Write $L'$ for its index called $L$ there, so $A=C+L'+D-j$ and $c'=C+L'-j-1$. The above range applies. At each of the first four interior pivots the exact nonnegative rule up to the next hit keeps coefficient $A$, and the upper rule after a hit uses subadditivity. A fall after a hit leaves deficit at most $D(n-2)+o_n(n)$ at the deadline, with return by local clock two as in SpeedBRecords. Thus (4) gives the three successive allowances before the fourth cell, where the exact table determines the common first record. The larger negative inputs just treated are included by their first hit and the same recovery. This proves agreement for
$$
                         -C_b'n\le e\le \bar\omega V/16
$$
about a grid point, with any fixed $C_b'>0$.

## 3. From the grid to physical exits

Section 2 of GridDescent now uses the bounded early lead at its interior cuts, the true speed-$b$ lower deadline and the speed-one upper bound from UniformHarmonic. The smaller comparison still has exactly the same index and rotates the phase as in (8)–(9) there. At the end of that argument an input of size at most $M'K/b$ in cell units is allowed by (4), since $M'K/b=o(\bar\omega)$ for every fixed $M'$. All the other prescribed perturbations are $O_b(n)$ in the appropriate spatial chart. The monotonicity and grid-image argument of Section 3 there applies without further change. The mean (1) bounds its nonincreasing error and proves (2).

The error in (2) is $o(K\ell)$ because
$$
                   \frac{1}{L\beta^2 K}=\frac1{b\beta^3}
                                      \ll L^6/b .
$$
For visits with a large remainder in SeparatingStates, Section 3, (2) thus gives at most $(2\delta K+4)\ell+o(K\ell)$ possibilities for every fixed small $\delta>0$. The arguments about a common visit and its at most three parent outputs use only $K\to\infty$, $K=o(b)$, $\Delta=o(K)$ and the uniform passage and increment statements. Letting $\delta$ decrease gives the same $o(K\ell)$ term for regular paths. The four disjoint intervals of Section 4 there give $4E_n\le3E_{n-1}+o(K\ell)$ with an error uniform for all sufficiently large $n$ at each fixed base. Iteration, then the physical passage of Section 5 there, proves (3). $\square$

The [finite checks](verify_uniform_grid.py) test the changes of scale and the estimates for the two layers. The [drift application](AllLinearDrifts.md) uses (3) without averaging over heights.
