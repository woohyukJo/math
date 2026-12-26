# Quantitative counts for the two remaining coefficients

We track the dependence on $b$ in the mean bound of [FiniteClasses](../rivers/FiniteClasses.md). Use sufficiently large $b$, $L=\log b$, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$. On the full negative stable lift of one nonzero label let $a_0,C,\Delta=C-a_0$ be as in [RaisedCoefficient](../rivers/RaisedCoefficient.md) and put
$$
 \omega=1-U-a_0/b,\qquad
 \sigma=\frac1{1000}\left(\frac{\log L}{L}\right)^{1/3},\qquad
                    J=\lfloor b\sigma\omega\rfloor,\qquad
                    K=\lfloor J/20\rfloor .
$$
Here $U$ is the supremum of the translated mean fractional part in [SpeedEnvelope](SpeedEnvelope.md). In particular $\omega\gg L^{-2}$, $\Delta=o(J)$ and $J=o(b)$. In the counts below constants in $\ll$ are absolute. All estimates as the integer exponent $n$ tends to infinity are taken **after** the base is fixed. In particular the initial cutoff on $n$ may depend on the base.

Fix a minimal rotation orbit of size $u$ and first exact unit-speed coefficient $c$. Use the counts $M_{k,n}(d)$ in [LayerCounts](LayerCounts.md) at coefficient $c+k$, with the present $J$. Thus $B=b^n$ and we count different endpoints at clock $dB$ in $[JB,(d-J)B]$, from entries at most $(n+1)^{12}$ staying nonnegative and below $dB$. For a nonnegative sequence $f_n$ write $\langle f\rangle=\limsup_{H\to\infty}H^{-1}\sum_{n\le H} f_n$.

**Theorem.** For $b-2J\le d\le b$,
$$
 \boxed{\quad
     \langle M_1(d)\rangle\ll (b/J)u,\qquad
     \langle M_2(d)\rangle\ll b(b/J)^2 u .
       \quad} \tag{1}
$$
Use each estimate only when $c+k\le C$. Using the larger single-block allowance $J$ is justified by SpeedEnvelope, Section 7. In particular on the first cell of length $B$ from height $JB/b$ a path reaches at most $B+O_b(n)$, since early passage is excluded and the later excess is subcritical. The subsequent projections and the low-cut reductions of LayerCounts use only this bound and $\Delta=o(J)$. We do not increase the number of simultaneous blocks in [RecordRuns](../rivers/RecordRuns.md).

## 1. An explicit number of digits for the boost

We first prove that the one-cell allowance in FiniteClasses, Section 1, can be taken to be
$$
                                  b^{-22b}. \tag{2}
$$
What matters here is that its negative base-$b$ logarithm is $O(b)$.

**Speed $b^2$.** For $v=b^2$ and $a\ge10v$, a lower comparison
$$
                         x'\ge F(x)+a-s(i)
$$
from a nonnegative input at clock zero, one or two reaches each sufficiently large power $S$ by $S/v$ without a negative step. We supply the uniformity in the base needed for the coefficient. Use a checkpoint $x\ge vi$, obtained on the next step. If the digits above the two lowest agree with those of $vi$, the checkpoint persists. Otherwise let $k\ge2$ be the highest differing digit, $W$ the next multiple of $b^k$ after $vi$, $T=W/v$. As in [PhaseBridgeDelay, Section 2](../rivers/PhaseBridgeDelay.md), losing a checkpoint requires a fall below $W$ and the first deficit $r=W-1-x'$ satisfies
$$
                 r\le D(k-2)-a-2,\qquad k\ge 10b .
$$
Until the clock $T$ or a return to the checkpoint, $r'\le F(r)-2D-a-s(T-1-i)$. From the floor $Dk$ this gives $r\le3Dk$ by [SpeedB, Section 1](SpeedB.md), so the chart is valid. From clock $T+j$ with $0\le j\le6$, while still below $W$ use
$$
                    r'\le F(r)+1-Dk-a+s(j).
$$
Since $s(r)\le D(1+\log_b(3Dk))\le Dk/2$ uniformly for $k\ge10b$, there is a return to $W$ by $T+6$. If this input is not yet a checkpoint, it is below $W+6v$, so $s(x)\ge s(W)$, while $s(T+j)=s(W)+s(j)$. The next step restores the checkpoint. Before reaching $S$ any such watched $W$ is strictly below $S$, with $S-W\ge b^k$, so all repairs finish by $S/v$. The claim follows.

**The changes of shift.** In [BoostedShift](BoostedShift.md), Sections 1–2, take boost order $m_0=20b$ instead of the earlier, unspecified large order. Use the same $U_0$ and successive powers $U$ down to $U_*\asymp_b n$. To avoid confusion with the angular parameter $U$, the letter $U$ in this paragraph and the next two denotes only the current time shift. Take the lower cutoff $U_*\ge C_2 n$ with $C_2$ as large as needed after fixing $b$. The initial allowance $b^{-m_0-4}$ then includes (2). The upper allowance of [SpeedBRecords](SpeedBRecords.md) also includes (2).

At a change $I=b^{m_0}(U_0+\cdots+U)$ we use the closer spatial pivot $Y=b(I-U)$ instead of $b(I-2U)$. Write $p=\log_b U$. We claim that $y$ reaches $Y$ at some clock $I+i$, $0\le i\le2$, unless the final target was already attained. Use (4) of BoostedShift and its proof with the shifted clock $t-U$. If the level $Y$ has not been attained anywhere on $[I-U,I]$, at $I$ the ordinary barrier gives a bounded deficit unless it is inside a repair. Such a repair started within these last $U$ steps: at order $k$ its initial clock is at most $O_b(k+1)$ steps before the watched clock by the first loss in SpeedB, Section 2, and its duration past that clock is at most six. Here $k\le n$ and $C_2$ can be increased. The watched level would therefore be strictly below $Y$ and at least $Y-6b$. Its order is bounded, giving a bounded deficit in this case too.

If $Y$ was attained on that interval, use the last fall below it, if any. The spatial order is $p+1$ and the shifted clock $I-U$ has order $p$. A fall starts with deficit at most $Dp+O_b(1)$ by the shifted lower coefficient $A-1$ of BoostedShift, since a falling input is within $O_b(n)<bU$ of the pivot. Until clock $I$ the complementary upper rule has coefficient $-(A-1)-D$ and decreasing clock $I-1-t$. By [AnyStride](AnyStride.md) the deficit stays at most $Dp+o_b(p)$. In both cases at $I+i$ while below $Y$ the shifted lower rule reduces it by $D(p+1)-O_b(1+\log p)$ until recovery. This proves the claim.

On the excess $0\le y-Y<bU$ the coefficient from $I$ through inputs before $I+U/b$ is
$$
                      A+Dm_0-1\ge10 b^2
$$
since $s(Y)=s(I)+Dm_0-1$ and the low digits add. Apply the speed-$b^2$ assertion with target $bU$ and starting clock at most two. This gives $bI$ by $I+U/b$. All the waiting estimates after reaching $bI$ in BoostedShift, (5), are unchanged. This proves its lower estimate (6) with the new order. The remaining proof of FiniteClasses, Section 1, applies, giving a single image per phase for every displacement within (2).

## 2. Counting many predecessors at a time

For $k=1,2$ use the single-cell lists $\mathcal H_{k,n}$, with threshold $JB/b$ for misses as in LayerCounts. On a longer path starting at height at most $JB/b$, a cut $jB$, $2\le j\le d$, is high if it has a first hit by that clock or a miss with $x(jB)\ge(j-1)B+JB/b$. A low cut may be before the start. Every high cut supplies a member of the single-cell list. Use the partial function $G_{k,n}$ of regular transitions between high cuts from [ImageLoss](ImageLoss.md). A record immediately before a low cut has no successor. Put
$$
 \begin{array}{ll}
 N_n=|\mathcal H_{1,n}|,&
 Z_{1,n}=N_n-|\operatorname{im}G_{1,n}^K|,\\
 \rho_n=|\operatorname{im}G_{2,n}|,&
 Z_{2,n}=\rho_n-|\operatorname{im}G_{2,n}^{K+1}|.
 \end{array} \tag{3}
$$
A terminal chain of at least $K$ high records followed by a low cut belongs to a component of the first partial function contributing at least $K$ to $Z_{1,n}$. For the second function require at least $K+1$ such records and the component contributes at least $K$ to $Z_{2,n}$. Indeed take a longest chain in the component ending at the record without a successor. Its first $K$ records have backward lengths $0,\ldots,K-1$, and in the second case its records two through $K+1$ have backward lengths $1,\ldots,K$. A longer backward chain to one of these vertices would contradict maximality. Each terminating component has just one terminal record, by determinism.

For the first layer, dividing at mesh $B$ in a witness at $bB$, any low cut among indices $2,\ldots,K+2$ gives either a small outcome below $JB$ or one of $u$ shifted outcomes. This is [IntermediateCounts, (4)](IntermediateCounts.md). The shifted list is independent of the low index, since the same tag gives the same record at the translated terminal pivot $(b-1)B$, and the remaining steps to the clock are fixed. Otherwise there is a chain of $K$ transitions by index $K+2$. Thus
$$
             N_{n+1}\le N_n-Z_{1,n}+u,\qquad
                              \langle Z_1\rangle\le u. \tag{4}
$$

## 3. All the needed lower-layer horizons together

Consider paths at $c+1$ of initial height at most $JB/b$ on $[0,d'B]$, with $b-3J\le d'\le b$. Require endpoint at least $JB/2$. Use the terminal **deficit** $d'B-1-x(d'B)$ for misses and the hit pair otherwise. For different $d'$ we count the union of the data, with only the lead and overshoot or the relative deficit retained.

If every cut from two through $d'$ is high, the data are a projection into $\mathcal H_{1,n}$. If a low cut occurs by index $K+2$, the small option is bounded by $(K+3+3\Delta)B+O_b(n)<JB/2$. The shifted option is a miss at distance $B+O_b(n)$ from the target. These shifted **deficits** are independent of $d'$ up to the choice of tag. Indeed the final position pivot $(d'-1)B$ has order $n$ and the last clock $d'B$ is approached through the preceding cell, so the signed rule until the deadline depends only on the record and $n$, even at $d'=b$. There are at most $u$ such deficits.

Otherwise the last high record before the first low cut is the endpoint of a chain as in (3). At this fixed record the remaining number of cells is the only further choice needed, and takes at most $b$ values **over all** $d'$. To check this, shifting the cut to another index with the same number of remaining cells shifts time and position by equal multiples of $B$. From the last high record the position remains above the preceding pivot, by the reverse bound of LayerCounts. Up to the terminal clock the inputs before a first hit are below $d'B$ and the high digits are single digits. The two prefix differences are identical. This includes the bounded portion before the last high clock for a hit record. There is no terminal hit after a low cut: translate at that cut, where the smaller coefficient is $c$, and the successive upper cell bounds give a peak at most $(d'-1)B+O_b(n)$. If the low cut is the terminal cut this is immediate from the low condition. Consequently the union of all data outside the projected high case costs at most
$$
                            E_n=u+(b/K) Z_{1,n}. \tag{5}
$$
This also proves the $k=1$ bound of (1), since a projected high outcome cannot be intermediate at the indicated horizon.

Let $A_n(\epsilon)$ count the misses of $\mathcal H_{1,n}$ at deficit at least $\epsilon B$. Taking $d'=b$ at the next height and using (5) gives
$$
                     A_{n+1}(\epsilon)\le E_n+A_n(b\epsilon).
$$
Thus for $\epsilon=b^{-22b}/2$ we obtain
$$
                \langle A(\epsilon)\rangle\le (22b+1)\langle E\rangle
                                     \ll b(b/J)u. \tag{6}
$$
The number of iterates is fixed before taking the mean.

## 4. The second layer

In a witness for $\mathcal H_{2,n+1}$ high at every index $2,\ldots,K+3$, the data by $K+3$ lie in $\operatorname{im}G_{2,n}^{K+1}$. Otherwise remove time prefix $jB$ and position prefix $(j-1)B$ at a low index $2\le j\le K+3$. In the coordinates at coefficient $c+1$ the requirement is at least $(J-j+1)B>JB/2$, and the remaining time is $(b-j)B$. Apply Section 3. The outcome at the original clock has deficit exactly $B$ plus the translated deficit, so no extra factor $K$ occurs from the choice of $j$. Projected hits, with a bounded number of subsequent steps, give positions within $O_b(n)$ of $(b-1)B$. Thus all but $E_n+A_n(\epsilon)$ different outcomes are within $b^{-22b}B$ of $(b-1)B$ for large $n$. By Section 1 these give at most $u$ images under the next regular transfer. Hence
$$
 \rho_{n+1}\le \rho_n-Z_{2,n}+u+E_n+A_n(\epsilon),
           \qquad \langle Z_2\rangle\ll b(b/J)u . \tag{7}
$$

For an intermediate endpoint in $M_{2,n}(d)$ a low cut by $K+3$ gives the same reduction, at horizon $(d-j)B$. Its translated endpoint is too low for a final high projection and exceeds $JB/2$, costing at most $E_n$ data. Otherwise there is a subsequent low cut and the terminating-component argument in Section 2 gives at most $(b/K) Z_{2,n}$ choices. As in ImageLoss a low cut must occur because a high cut at $d-J+2$ would require a subsequent drop by at least $B$. Consequently
$$
                  M_{2,n}(d)\le E_n+(b/K) Z_{2,n}.
$$
This and (4)–(7) prove (1). $\square$

See [RadixCount](../rivers/RadixCount.md) for the use of these bounds on a single physical label. The [finite checks](verify_radix_counts.py) cover the record charges, relative coordinates and shortened boost.
