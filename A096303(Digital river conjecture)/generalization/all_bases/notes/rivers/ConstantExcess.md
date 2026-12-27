# An absolute additive bound over the number of phases

Let $D=b-1=2^\alpha m$ with $m$ odd, $T_e(x)=x+s_b(x)+e$, and allow $e,x\ge0$ with $x+e>0$. Use the notation of [LogarithmicCount](LogarithmicCount.md). For a doubling cycle $\mathcal R\bmod m$ of length $\ell$, $N_e(\mathcal R)$ is the number of permanent meeting classes with $x+e\bmod m\in\mathcal R$. We allow different iteration counts. The finite count $B_{e,k}(\mathcal R)$ uses the distinct first offsets at $b^k$ from all permitted starts of this label below $b^{k-1}$. For fixed $0<\gamma<1$ write
$$
 X_\gamma(\mathcal R)=
      \left(\sup_{e\ge0}N_e(\mathcal R)-\ell\right)_+
       +\limsup_{k\to\infty}
          \left(\max_{0\le e\le k^\gamma}B_{e,k}(\mathcal R)-\ell\right)_+ .
$$

**Theorem (hand argument).** For all sufficiently large $b$, with absolute implied constants,
$$
       \boxed{\qquad \sum_{\mathcal R} X_\gamma(\mathcal R)
                      \ll \frac{m}{b(1-\gamma)} .\qquad}             \tag{1}
$$
In particular, uniformly over nonnegative drifts, there are at most **$m+O(1)$** permanent classes in each base. For sufficiently high powers depending on $b,\gamma$ there are at most $m+O(1/(1-\gamma))$ first offsets in the indicated range of drifts.

More precisely for some $c_\gamma>0$, for **every** cycle of length $\ell\le c_\gamma b$, both counts are at most $\ell$, the latter at sufficiently high powers. In particular if $m=o(b)$ along a sequence, eventually the integer upper bound $m$ holds on the totals. These results bound the excess over the number of phases. Proving a single class on each nonzero cycle is still a separate question. No numerical value of the base cutoff is given.

## 1. Two successive counts

On any nonzero label use $\omega=1-U-a_0/b$ from [NormalizedRuns](NormalizedRuns.md) and its list $\mathcal S_h$ at $P=b^h$. The mean in $h$ of its size is $O(\ell/\omega^3)$ at the fixed base. We claim that
$$
                    X_\gamma(\mathcal R)
                     \ll \frac{\ell}{b(1-\gamma)\omega^3}.          \tag{2}
$$

To see this, use the choices of $q$ in [RadixCount, Section 2](RadixCount.md) with $0.78b\le A_q=C-q+D-1\le0.80b$. There are at least $b/100$ choices and $q\le0.4b$. Use the natural test of [LinearExits, Section 1](LinearExits.md) with
$$
                d_q=P-Dh-A_q-1,\qquad u=2h+2 .
$$
The larger number of preceding blocks required here fits in the same test. In units of $P^2$ the prefix $b$ has coefficient $A_q$, and $b-t$ has coefficient $A_q+t-D$ for $1\le t<b$. Thus we realize the list starting at $C+j_*$, continuing down to $C$, then $C-1,\ldots,C-q$, then $A_q$. The prefix at the start is $b-q-1-j_*$, at least two for large $b$ since $j_*=o(b)$. Every natural input is below $P^2$, and every earlier step is at most $P+Dh+O_b(1)$. Hence all inputs reach the first block at allowed offsets with stable phases. The label used in the local coordinates is preserved.

For each member of $\mathcal S_h$ compute the successive offsets through the $C-i$ blocks up to the largest indicated $q$. These computations are independent of which length will be used. As in RadixCount, Section 4, each member can fail the entrance test at the subsequent $A_q$ at most once. Indeed failure places the depth above $(q+1)P/b+2b$ in the continued list. That pivot gives coefficient $C$, forcing repetition. Every later coefficient is below the ordered upper threshold, so the small signed ranges after this reset are preserved at subsequent boundaries. Successful entries use at most $\ell$ positions at the last test. Thus for some $q$,
$$
                    R(d_q,u)\le\ell+100|\mathcal S_h|/b .            \tag{3}
$$
This division by $b$ counts lengths after the end of the list. The division by the length of the run in NormalizedRuns already occurred **before** that end.

For permanent classes use arbitrarily large heights with $|\mathcal S_h|\ll\ell/\omega^3$. The test drift tends to infinity and [ExitCertificate](ExitCertificate.md) bounds the number of disjoint earlier paths by (3). For completeness the propagation to all sufficiently high powers is as follows. Write $\epsilon=1-\gamma$. On the band
$$
             (1-2\epsilon/3)\log_b k\le h\le(1-\epsilon/3)\log_b k
$$
the sum is bounded by the sum over the entire initial interval. Thus one such $h$ has $|\mathcal S_h|\ll\ell/(\epsilon\omega^3)$. The test in (3) propagates to every positive drift at most $k^\gamma$ at exponent $k$, by [NaturalRanks, (1)](NaturalRanks.md) as in LinearExits. In fact $d_q\sim b^h$, $u+d_q=o(k)$ and two iterations of $\psi$ there already exceed $k$. For the full domain use the second child at drift $e+1$ and exponent $k-1$, with $\gamma$ replaced by $(1+\gamma)/2$. Its inputs include all the first offsets delivered by the first child. This proves (2).

## 2. Summing the excesses

For the normalized negative cycle measure let $H_\mu=\tfrac12\int\|x\|\,d\mu(x)$. We have $\omega\gg H_\mu^2$ by [SpeedEnvelope, Section 2](../comparison/SpeedEnvelope.md). By [RadixCount, Section 5](RadixCount.md) the labels with $H_\mu<1/128$ have altogether $O(m^{2/3})$ nonzero phases and $H_\mu\gg1/\log(2m)$ on each. Hence
$$
      \sum_{\mathcal R\ne\{0\}}\frac{\ell}{\omega^3}
                \ll m+m^{2/3}\log^6(2m)\ll m .
$$
Use (2) and the single class and single exit of [ZeroExit](ZeroExit.md) to get (1). To bound the totals choose $\gamma=1/2$ for permanent classes, or keep $\gamma$ for the finite images. The upper limits at a fixed base apply simultaneously after increasing the height cutoff over finitely many labels. Since $m<b$ we obtain the stated absolute bounds.

## 3. Which periods can exceed their length?

Uniformly on nonzero cycles $\omega\gg(\log b)^{-2}$, so for each fixed $\gamma$ the bound (2) is strictly below one for $\ell\le b^{3/4}$ at large $b$. On longer cycles the discrepancy bound in [GroupSpeed](../comparison/GroupSpeed.md) gives $U=1/2+o(1)$ uniformly. Thus $\omega$ is bounded away from zero since $a_0/b\le1/5$. Now (2) is less than one up to $c_\gamma b$ for some $c_\gamma>0$. As the positive excesses are integers, both vanish in this whole range. The same argument from (1) works on the totals if $m/b\to0$. $\square$

For example the permanent partition conclusion of [SaturatedRanks, Sections 1–2](SaturatedRanks.md) applies on every period in Section 3 with (1) there taken at $r=\ell$. Its later assertions about special representative sets also require the separate coverage condition. The [checks](verify_normalized_runs.py) concern the common coordinate, lengths and bounds on the union of deficits.
