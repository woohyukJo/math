# An upper count of $(1+o(1))m$ in every sufficiently large radix

Let $D=b-1=2^\alpha m$ with $m$ odd, $T_e(x)=x+s_b(x)+e$, $e\ge0$, and allow $x\ge0$ with $x+e>0$. Two starts are equivalent if their forward paths have a common visit, with independent iteration counts. For each doubling cycle $\mathcal R$ modulo $m$ of length $\ell$, use the starts with $x+e\bmod m\in\mathcal R$. Let $N_e(\mathcal R)$ count their equivalence classes. Let $B_{e,k}(\mathcal R)$ count the distinct first offsets at $b^k$ from all these starts below $b^{k-1}$, as in [LinearExits](LinearExits.md). Use $N_e$ and $B_{e,k}$ for the respective sums.

**Theorem (hand argument).** For every fixed $0<\gamma<1$,
$$
 \boxed{\quad
   \limsup_{b\to\infty}\frac{\sup_{e\ge0}N_e}{m}\le1,\qquad
   \limsup_{b\to\infty}\limsup_{k\to\infty}
                \frac{\max_{0\le e\le k^\gamma} B_{e,k}}{m}\le1 .
       \quad}                                                       \tag{1}
$$
The limit in the base ranges over **all integers**. For any sequence of nonzero labels whose negative stable lifts have normalized distributions $\mu_b$ with
$$
                      \liminf_b\int\|x\|\,d\mu_b(x)>0,                \tag{2}
$$
both bounds also hold with the counts on that label alone and $\ell$ in place of $m$. There is no hypothesis on the order of doubling, the factorization of $b$ or the size of a gap between first exact coefficients.

This is an upper bound in terms of the number of phases. The conjectured count is the number of cycles of doubling on the phases. For example, even an exact upper bound $\ell$ on one nonzero cycle could permit all of its phases to give separate classes. The order of limits for the finite images is part of the assertion.

## 1. One interval per rotation orbit

Take a sequence satisfying (2). Write $a_0,C,\Delta$ as in [RaisedCoefficient](RaisedCoefficient.md) for the entire negative stable lift, and $\beta=\Xi+\Lambda$ as in [RelativeFront](RelativeFront.md). Both $\omega=1-U-a_0/b$ of [LinearClasses](LinearClasses.md) and $\beta$ are bounded below by positive constants depending only on the lower bound in (2). Put $L=\log b$, $\sigma=(\log L/L)^{1/3}$.

Use the five consecutive physical blocks of coefficients $C+4,\ldots,C$ with $P=b^h$, $Q=P/b$. The list $\mathcal S_h$ of first offsets after the last block uses all stable entrances of the label into the first block with offsets at most $P+Dh+O_b(1)$, with the constant chosen as in LinearExits. As in [NearPhaseCount, Section 1](NearPhaseCount.md), there are at most $\ell$ ordinary record positions at the end. Any further outcome requires block four to send an unacceptable entrance to block three and block three to have an exceptional repetition. This use of the original reference $C$ needs only the entrance argument of [RecordRuns](RecordRuns.md) on these blocks. It does not require all orbits to be active. In particular the assertions hold for these allowed entrances even without identifying a prior physical orbit that produces them.

On such a path let $w$ be the depth from block four entering block three. Let $r$ index the minimal rotation orbit after the repetition in block four, in the cyclic numbering of RecordRuns. The corresponding index after the repetition in block three is $r+1$ since the change in phase index is $P+1$. Both orbits are active. Use $c_r$ for the first exact coefficient on orbit $r$ and $v_r=C-c_r$. The previous paragraph and [RelativeFront, (1)](RelativeFront.md) at $j=3$ give
$$
 T_r=\beta\left(1-\log_b(3+v_{r+1})\right),\qquad
          c_0\sigma\le T_r\le 2/3,\qquad
                (1-\delta)T_r\le w/P\le(1+\delta)T_r,              \tag{3}
$$
for each fixed $0<\delta<1/50$, all sufficiently large bases and then all sufficiently large $h$. Here $c_0>0$ depends only on (2). The bounds are simultaneous over the orbits, since a violating sequence could use its violating orbit in RelativeFront. The interval depends on $r$, but its center uses the **following** orbit. This distinction permits counting separately before summing.

## 2. The loss charged to a short interval

Put $n=h-1$, $B=Q$. In block four use the last nonnegative portion at coefficient $c_r+k_r$ after removing the time prefix of [LowerTerminal, (5)](../comparison/LowerTerminal.md), where
$$
        k_r=\min(2,v_r),\qquad d=b-4-v_r+k_r .
$$
Here $k_r=1$ or $2$. The initial height is $O_b(h)$, at an arbitrary clock in the translated comparison. Its endpoint at $dB$ is $w$. In particular it does not reach $dB$ earlier, since $b-d=O(\Delta+4)=o(b)$ and the drop to (3) would violate the complementary estimate below $P$ of [AnyStride](../comparison/AnyStride.md). The same argument bounds any decrease on this path by $o_h(P)$ in absolute value. This is a fixed-base statement and we may bound that decrease by $B/2$ after increasing the height cutoff.

Use the high records and regular transitions $G_{1,n}$ and $G_{2,n}$ of LinearClasses, Section 2, at $c_r+1$ and $c_r+2$ when needed. The high threshold at a cut $jB$ is a hit by the deadline, or an endpoint at least $(j-1)B+JB/b$, where $J=\lfloor b\omega/100\rfloor$. The first low cut means the first tested cut failing this condition, including an absent path. With $K=\lfloor J/20\rfloor\gg b$ and $u$ the size of the orbit, the counts $Z_{1,n},Z_{2,n}$ defined by [QuantitativeImages, (3)](../comparison/QuantitativeImages.md) with this $K$ satisfy
$$
             \langle Z_1\rangle\le u,\qquad
             \langle Z_2\rangle\ll b u .                            \tag{4}
$$
The brackets denote the upper mean over integer $n$ at the given base. The second bound is needed only for $k_r=2$. A chain of $l$ high records ending at a low cut gives a terminating component. A longest such chain in this component contributes at least $\min(l,K)$ to $Z_{1,n}$ or at least $\min(l-1,K)$ to $Z_{2,n}$. The last high record is unique in the component and determines the continuation given the remaining number of cells. These facts are the deterministic chain argument of QuantitativeImages. Below, constants in $\ll$ can depend on the lower bound in (2), independently of $\delta$.

For $k_r=1$, test starting at cut two. A low cut there gives, after removing prefixes of lengths two and one in clock and position respectively, a comparison at $c_r$. By LinearClasses, Section 1, the small option is at most $(4+3\Delta)B+O_b(h)$ in the original coordinates. The continuing option gives $(d-1)B+O_b(h)$. Neither fits (3), since $\Delta=o(T_r b)$ uniformly. A low cut later is required since the last cut is low. As in Section 3 there the number of possible indices per terminating component is at most $\min(l,b)$ for its longest length $l$. Thus there are $O(Z_{1,n})$ outcomes from this case.

For $k_r=2$ we claim the bound
$$
                     O\left(\delta Z_{2,n}
                        +\frac{Z_{1,n}}{\delta T_r}\right).           \tag{5}
$$
Take the first low index $a$ starting at cut two. If $a>2$, the preceding high cut gives $w\ge(a-2)B-o_h(P)$. Thus always $a\le(1+\delta)T_r b+3$.

* When $a\ge(1-2\delta)T_r b$, the length of the preceding high chain is at least $T_r b/2$ for large $b$. Each contributing component therefore costs $\gg T_r b$ in $Z_{2,n}$. There are at most $O(\delta T_r b)$ possible indices and one continuation per index in each component. This gives the first term of (5). The two factors $T_r$ cancel even for centers tending to zero.
* Otherwise translate at the low cut by removing $aB$ from time and $(a-1)B$ from position. The last nonnegative portion in the new coordinates has coefficient $c_r+1$, initial height at most $JB/b$ by the low cut or a later crossing, horizon $d'B=(d-a)B$ and terminal position $w'=w-(a-1)B$ with
$$
                     w'\ge\delta T_r b B,\qquad
                        d'B-w'=dB-w-B\ge b B/5 .
$$
  In particular it has no earlier hit of $d'B$. Test this comparison starting at cut three. A low cut by $\lfloor\delta T_r b/2\rfloor$ gives by translation to $c_r$ either a position within $O_b(h)$ of $(d'-1)B$ or one at most $(\delta T_r b/2+3+3\Delta)B+O_b(h)$. Neither is possible, since $\Delta=o(\delta T_r b)$, and there are more than three remaining cells at every such cut. A low cut must eventually occur by the final bound. Consequently the contributing components number $O(Z_{1,n}/(\delta T_r b))$.

For the second case, over **all** choices of the earlier index $a$ one such last high record has at most $b$ possible terminal deficits. This uses the equal-prefix argument of [NearPhaseCount, Section 2](NearPhaseCount.md). In detail, fixing the number of remaining cells fixes all subsequent steps after translating time and position by the same number of cells. The positions stay above the preceding pivot by the fixed-base reverse estimate, and both upper prefix indices are single digits before the final cut. The terminal deficit in the original coordinates is always $B$ plus the resulting translated deficit. Thus only the number of remaining cells is needed. This proves (5).

## 3. Propagation

The depth $w$ determines the later position. Take upper means of the count, using (3)–(5), and sum over the orbits of total size $\ell$. With $M_h=|\mathcal S_h|$ we have
$$
        \limsup_{H\to\infty}\frac1H\sum_{h\le H}M_h
             \ll \ell\left(1+\delta b+\frac1{\delta\sigma}\right).
$$
For fixed $\delta$ the right-hand side is $O(\delta b\ell)$ as $b\to\infty$. Use the at least $b/100$ choices of the number of intervening full blocks from [RadixCount, Sections 2–4](RadixCount.md). The input list is independent of that choice, each member fails at most once, and the others give at most $\ell$ common positions. With one additional preceding block the same placement works since the required number of blocks plus six is less than $b$.

This gives the permanent bound $\ell+O(\delta\ell)$ on (2). For the finite images use exactly the local tests of [LinearExits, (3)](LinearExits.md) with the five blocks at reference $C$. For every sufficiently large $h$ some test has natural rank at most $\ell+100M_h/b$. The band of heights and the propagation to the second child in Section 2 there give
$$
         B_{e,k}(\mathcal R)\le
                      \ell+O\left(\frac{\delta\ell}{1-\gamma}\right)
                   \qquad(0\le e\le k^\gamma)
$$
for large $k$ at this base. This uses the whole initial interval for the mean and then bounds the sum over the band by that initial sum. Letting $\delta$ decrease proves the per-label assertions.

## 4. Total over all cycles

If $m\to\infty$, split off the cycles with $\frac12\int\|x\|\,d\mu_b(x)<1/128$. As proved in [RadixCount, Section 5](RadixCount.md), their combined number of phases is $O(m^{2/3})$, and their contribution to $\sum\ell/\omega^2$ is $O(m^{2/3}\log^4(2m))=o(m)$. Thus [LinearClasses](LinearClasses.md) and [LinearExits](LinearExits.md) bound their contribution to either sum by $o_\gamma(m)$. On all other nonzero cycles the per-label estimate is uniform by (2), or by applying it to any sequence of putative violations. The finite-height cutoff at each base can be taken over finitely many labels. The zero cycle contributes one by [ZeroExit](ZeroExit.md). This proves (1) for $m\to\infty$.

On a subsequence with $m$ bounded the lengths are bounded. By [FrontCount](FrontCount.md) the individual integer bounds are then at most $\ell$ for all large bases, including the finite images for sufficiently large $k$. This proves (1) in full by subsequences. $\square$

The [checks](verify_relative_front.py) test the loss per component with variable centers and the arithmetic of the relative margins. They do not give a numerical base cutoff or prove the one-class assertion.
