# A bound close to the length of the label

Fix $D=b-1=2^\alpha m$, $m$ odd, and $T_e(x)=x+s_b(x)+e$. Let $\mathcal R$ be a nonzero doubling label of $x+e$ modulo $m$, of length $\ell$, and let $N_e(\mathcal R)$ count its meeting classes, with unequal iteration counts allowed. Put
$$
 g=\prod_{p\mid b}p^{\nu_p(\ell)},\qquad L=\log b,\qquad
 \delta= U-\tfrac12+\frac{\log(g+2)+\log L}{L},
$$
where the product uses primes and $U$ is the supremum of the mean fractional part over translates of the negative stable cycle, as in [LinearClasses](LinearClasses.md).

**Theorem (hand argument).** For sufficiently large $b$ and $\delta$ below an absolute positive constant,
$$
                          N_e(\mathcal R)\le(1+O(\delta))\ell . \tag{1}
$$
The implied constant is absolute and there is no dependence on the external drift. In particular this applies with a vanishing error on any family with $U=1/2+o(1)$ and $g=b^{o(1)}$. The first condition holds, for example, for $\ell\ge b^{3/4}$ by [GroupSpeed](../comparison/GroupSpeed.md). We do not assume a one-unit bound on the original gaps $C-c_r$.

The refinement in [WitnessTransport](../comparison/WitnessTransport.md) replaces $\log(g+2)$ by $\log(2\gcd(b,\ell))$ in the error term.

Two estimates are needed. Lowering the last coefficient shortens the time available for an exceptional repetition. The initial depth in the **following** block then restricts the index at which many different terminal positions could have arisen in the preceding one.

## 1. A short time range

Use [LowerTerminal](../comparison/LowerTerminal.md) and [RecordRuns](RecordRuns.md) with the same $g$ minimal rotation orbits. Write $a_0,C,\Delta=C-a_0$ as in [RaisedCoefficient](RaisedCoefficient.md). Throughout the proof take $\delta$ sufficiently small, for example $\delta<10^{-5}$. Then $\omega=1-U-a_0/b\gg1$ and $g<b^{1/10}$.

If at least one orbit has no early tag, RecordRuns, Section 1, already gives a single class. Indeed the required run has length at least $g$, and no phase of that orbit is available for the run. Hence we may take all orbits active. By (6) of LowerTerminal,
$$
          A=\min(C,\,2+\max_r c_r),\qquad
                    0\le v_r=A-c_r\le 3g+2 . \tag{2}
$$
Use the five blocks of coefficients $A+j$, $j=4,3,2,1,0$, with $P=b^h$, $Q=P/b$. The counted list is again the set of first offsets beyond block zero, now using the changed reference of LowerTerminal and one more preceding block. The test allows all stable entrances to block four in the usual range $[0,P+Dh+O_b(1)]$.

By LowerTerminal, apart from at most $\ell$ possible first offsets, block four must send an unacceptable entrance into block three, which must in turn have an exceptional repetition. Thus the repetition in block three is before $(3g+5)Q$. Let $w$ be the depth at clock $P$ of block four. It is the initial depth of block three. Put
$$
                   \beta=\tfrac12-A/b,\qquad \epsilon=100\delta.
$$
Then
$$
                           |w/P-\beta|\le\epsilon . \tag{3}
$$
The upper bound follows because $w\ge(\beta+10/b)P$ is in the accepted left range of offsets. For the lower bound, at any initial height at most $(\beta-\epsilon)P$ in block three the parameter in [SpeedEnvelope, (9)](../comparison/SpeedEnvelope.md) satisfies
$$
 D_* =1-U-(A+3)/b-(\beta-\epsilon)
                  =\epsilon-(U-1/2)-3/b\ge\epsilon/2 .
$$
In particular it excludes a hit through $(3g+5)Q$ since $\lambda_0\ge L/2$ for large $b$ and $D_*e^{\lambda_0D_*/2}/100>3g+6$. This applies also to a fresh nonnegative entry after a loss of sign. The contradiction proves (3). All the factors in the exclusion are uniform as $b$ grows. We have $3/10\le\beta\le7/10$ eventually.

## 2. An estimate on the number of possible positions in a short interval

Take $B=Q$, $n=h-1$, and use the single-cell lists, partial functions and $Z_{1,n}, Z_{2,n}$ of LinearClasses at coefficient $c_r+k$, $k=1,2$, on one orbit of size $u$. There $K\gg b$ since $\omega\gg1$ and
$$
                     \langle Z_1\rangle\le u,\qquad
                     \langle Z_2\rangle\ll bu . \tag{4}
$$
Only use layers with $c_r+k\le C$. After removing the time prefix of (5) in LowerTerminal from block four after its repetition, the endpoint $w$ belongs to a comparison at $k=\min(2,v_r)$ with a polynomial entry and horizon $dB$,
$$
                      d=b-4-v_r+k,\qquad b-d=o(\epsilon b).
$$
There could have been no hit of $dB$ since that would require losing a positive fraction of $P$ before the end, by the reverse estimate applied below $P$. A zero gap does not occur for such an exception.

At $k=1$ there are $O(Z_{1,n})$ possible endpoints by LinearClasses, Section 3. We claim that at $k=2$ the number in (3) is
$$
                      O\big(\epsilon Z_{2,n}+\epsilon^{-1} Z_{1,n}\big). \tag{5}
$$
The second term allows paths which lose a cell much earlier than the final position would suggest.

Take the first low cut $a$ from index two, using the internal high threshold of LinearClasses. It exists since the terminal cut is low. By the preceding high cut if $a>2$, and the bound on any later decrease,
$$
                              a\le(\beta+\epsilon)b+3 .
$$
In fact the preceding cut gives a position at least $(a-2)B$, including a hit in place of a miss. If $a\ge(\beta-2\epsilon)b$, we have a chain of at least $b/5$ consecutive high records before the low cut. Its terminating component accounts for at least $K$ in $Z_{2,n}$ by [QuantitativeImages, Section 2](../comparison/QuantitativeImages.md). Its last record fixes the endpoint once the index $a$ is chosen. There are $O(\epsilon b)$ choices of index, giving the first term of (5).

If $a<(\beta-2\epsilon)b$, translate at that cut by removing $aB$ from time and $(a-1)B$ from position. The last nonnegative portion has entry at most $JB/b$ using the internal allowance $J$ of LinearClasses. Its coefficient is $c_r+1$, the remaining length is $d'B=(d-a)B$, and its endpoint satisfies
$$
                   w'=w-(a-1)B\ge\epsilon b B,\qquad
                           d'B-w'=dB-w-B\ge bB/5 .
$$
In particular $d'\ge b/5$ and a first hit of the translated target could not have occurred, by the small possible drop after a hit or the bounded projected lead. Test at $c_r+1$ from cut three. A low cut by $\lfloor\epsilon b/2\rfloor$ gives by reduction to $c_r$ either a position at least $(d'-1)B-O_b(n)$ or one at most $(\epsilon b/2+2+3\Delta)B+O_b(n)$. Both are excluded by $\Delta=o(\epsilon b)$ and the displayed bounds. All the reductions use at least three remaining cells. Hence the chain to the first low cut has length $\gg\epsilon b$. The contributing components number $O(Z_{1,n}/(\epsilon b))$.

Across **all** the choices of $a$ in this second case a terminal record before the first low cut has at most $b$ continuations when counted by the relative deficit. As in QuantitativeImages, Section 3, equal shifts of the time and position by whole cells preserve the continuation to the deadline when the number of remaining cells is fixed. The original deficit is exactly $B$ plus the translated one. This proves the second term of (5) with no extra factor for $a$.

## 3. Averaging and the ordinary placement

By (4)–(5), summing over orbits gives an upper mean $O(\ell(\epsilon b+\epsilon^{-1}))$ for the number of exceptional positions. Since $\epsilon^2 b\to\infty$, there are arbitrarily large heights with at most $O(\ell\epsilon b)$ members of the entire first-offset list, including the at most $\ell$ from the ordinary end ranges. Use the choice among at least $b/100$ different lengths in [RadixCount, Sections 2–4](RadixCount.md), with the modifications for $A$ in LowerTerminal, Section 4. The extra preceding block still fits before each of these placements, since $q+6<b$ there. Each member fails at most once across the choices. The successful ones use at most $\ell$ points on the final comparison. We obtain at most
$$
                          \ell+O(\ell\epsilon)
$$
classes, proving (1). $\square$

The [integer checks](../comparison/verify_lower_terminal.py) test the time and position shifts and the count across changing horizons. A consequence after summing over labels is given in [TypicalRadices](TypicalRadices.md).
