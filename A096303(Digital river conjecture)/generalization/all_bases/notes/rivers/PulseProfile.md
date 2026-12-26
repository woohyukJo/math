# The first passage across a row and the time before two starts can meet

Write $D=b-1=2^\alpha m$, $m$ odd, $s=s_b$, $F(x)=x+s(x)$ and $T_d(x)=F(x)+d$. Use a nonzero doubling label $\mathcal R$ of $x+d\bmod m$ and let $\Xi$ be the endpoint of [SpeedFront](../comparison/SpeedFront.md) for the negative stable lift of the label. Put
$$
 P=b^h,\quad H=Dh,\quad Q=P/b,\quad R=Q/b,\qquad
 d=P-H-A,\quad c=A/b-\Xi,\qquad X_n=T_d^n(x).
$$
The estimates are uniform over these labels. Take $b$ large, then $h$ large enough depending on the base. In a normalized error, $o(1)$ means that the limsup in $h$ tends to zero with $b$. All fractions separated from a boundary below are separated by a **fixed** $0<\delta<1/40$.

## 1. Three trajectories on one time interval

Take $|A|\le 3b/2$ and $\lambda=x/P$ with $\delta\le\lambda\le 1-\delta$. On $0\le n\le Q+1$ put $\tau=n/(Q+1)$. Then
$$
 \boxed{\quad \frac{X_n-nP}{P}=
 \begin{cases}
    \lambda+o(1),&\lambda\ge1+c+\delta,\\
    (\lambda-\tau)_++o(1),&c+\delta\le\lambda\le1+c-\delta,\\
    \lambda-\tau+O(b^{-1/12})+o_h(1),&\lambda\le c-\delta .
 \end{cases}\quad}                                                    \tag{1}
$$
Here $o_h(1)$ is at fixed base and the constants in $O$ are independent of the base. The row index $i$ in Section 2 is held once in each of the last two cases. The step of this hold, divided by $Q+1$, equals $\lambda+O(b^{-1/12})+o_h(1)$. There is no hold in the first case. We leave the two indicated transition regions open.

## 2. Proof of (1)

Use the representation $(i+1)P-1-v$ with initial $i=0$, $v=P-1-x$. The positive and negative tentative rules are
$$
      v'=F(v)+A-s(i),\qquad
      v'=v+H+A-s(i+1)-s(-1-v),
$$
respectively. If $v'\ge P$, keep $i$ and reset the depth to $v'-P$. Otherwise increase $i$ by one. See [GapRows](GapRows.md) for the identities. The phase $v-i+A-1$ is the negative shifted physical phase. At most $\alpha$ preliminary steps are needed for it to be stable. They cost $O_b(h)$ in depth and do not leave the initial row chart. On any negative excursion from a fresh entry the depth magnitude stays below $H+o_h(h)$ by the decreasing-clock estimate of [WideLinearRows](WideLinearRows.md). In particular such excursions cannot exit the chart. A positive portion entered from below or from a reset starts at $O_b(h)$.

For the first case of (1), take $p=\lceil b(1-\lambda)\rceil$. Above $pQ$ the excess has coefficient $A+p$ with unchanged phase since $Q\equiv1\bmod D$. That coefficient divided by $b$ is at most $\Xi-\delta/2$. The first entry and all fresh entries are $O_b(h)$. By the upper part of SpeedFront, every such excess is $o(P)$ on this interval, up to a first hit. The possible last extra step costs $O_b(h)$. No hit is possible. Also the original depth cannot fall by a positive fraction of $P$ on the full nonnegative part before a first negative value, since $P-1-v$ has the reverse rule at coefficient $-A$ on the decreasing clock $P-1-i$. Use [AnyStride, (2)](../comparison/AnyStride.md) with initial floor $x$. Thus it stays positive, proving the first case.

For the other two cases set
$$
               p=\lfloor b(1-\lambda)\rfloor-1,\qquad
               a=A+p-s(\alpha) .
$$
The excess $u=v-pQ$ at clock $\alpha$ lies between $Q-O_b(h)$ and $2Q+O_b(h)$. Its coefficient on time $t=i-\alpha$ is at least $a$, with any extra a nonnegative multiple of $D$ by subadditivity. Its normalized phase at $a$ is that at the original input. We have $a/b\ge\Xi+\delta/2$. If $a>2b$, subtract $D$ from $a$ in the lower bound, retaining the margin since $\Xi\le1/2$. From this entry use [SpeedFront, Sections 1–2](../comparison/SpeedFront.md) to reach $(b-p)Q$ by time $(b-p)R+1$ in the new clock. This precludes a prior lower exit. During the comparison the matched levels give $u\ge bt-O_b(h)$, by [SignedFront, Section 2](../comparison/SignedFront.md), including all waits at higher carries. Thus up to the first hit
$$
                         v/P\ge1-\lambda+i/Q-2/b-o_h(1).
$$
For an upper bound use [SpeedBCeiling, (7)](../comparison/SpeedBCeiling.md) up to that hit, from the original depth. As in [FrontRows, Section 1](FrontRows.md) the proof allows this larger starting bound, since only pivots up to $P$ are needed. We have
$$
                        v/P\le1-\lambda+i/Q+O(b^{-1/12})+o_h(1).
$$
These estimates include the tentative output if the clock is tentatively advanced. They give the stated time of the reset, strictly inside the interval for large bases. Before it the normalized position is $\lambda-\tau+O(b^{-1/12})+o_h(1)$.

Let $i_*$ be the held clock. After the reset the position minus $nP$ is $-1-v$ until a second hold. The upper argument of SpeedBCeiling on an interval **from** $i_*$ gives
$$
                v/P\le(i-i_*)/Q+O(b^{-1/12})+o_h(1).                 \tag{2}
$$
One can subtract $\lfloor i_*/R\rfloor R$ from time as in FrontRows. Up to $Q$ the clock prefix adds exactly, its weight is at most $b-1$ and the adjusted coefficient is within $2b$ in absolute value in these two cases. Indeed $A/b\ge\Xi-1+\lambda+\delta$. Rounding the time costs at most $1/b$. The same bound covers fresh nonnegative portions and excludes a second hold by $\lambda\ge\delta$.

When $\lambda\ge c+\delta$, this adjusted coefficient is at most $b(\Xi-\delta/2)$ for large bases. SpeedFront thus reduces the entire right side of (2) to $o(1)$ as an upper bound. This proves the middle case. When $\lambda\le c-\delta$ use instead $j=\lceil i_*/R\rceil$ and begin a lower comparison at $jR$, which is less than $Q$. The coefficient $A-j$ is at least $b(\Xi+\delta/2)$ and the signed entry depth is at least $-2H$. Apply (4) of SignedFront at the shifted origin. On the negative inputs the extra term after removing $jR$ is nonnegative and divisible by $D$, since $1+s(t)\ge s(t+1)$ and $s(jR+t+1)\le j+s(t+1)$. The proof of that lower estimate uses only the lower rule with such extra terms. It gives
$$
                 v/P\ge(i-jR)/Q-o_h(1),\qquad jR\le i\le Q .
$$
Before $jR$ the depth is at least $-2H$. This matches (2) to the stated error and proves the final case. $\square$

## 3. A sharp test on a growing number of cells

Fix
$$
          4\delta\le c\le1-4\delta,\qquad
          M=\lfloor b^{1/24}\rfloor,\qquad N=M(Q+1).
$$
Take starts $x<y$ on the same label with $\lambda=x/P$, $\mu=y/P$ in $[\delta,1-\delta]$, both outside $(c-\delta,c+\delta)$, and $\mu-\lambda\ge\delta$.

**Separation.** If $\lambda\le c-\delta$ there is no common visit $T_d^n(x)=T_d^{n'}(y)$ with $0\le n,n'\le N$. This applies even when their phases are equal.

**Meeting.** If $\lambda\ge c+\delta$ and $A$ is at distance at least $2\lceil b^{9/10}\rceil$ from both $l,r$ of [TwoStates](../comparison/TwoStates.md), then in the same range the two paths meet if and only if their initial phases are equal. Equal phases already give a meeting at a common time at most $(\lceil\log b\rceil+9)(Q+1)$.

Here and throughout, $\log$ without a subscript denotes the natural logarithm. For any fixed interior choice of $c$ one can choose an integer $A$ making that choice to $o(1)$ accuracy and avoiding the two short exceptional intervals. The exclusion concerning $l,r$ is only for the shorter meeting assertion.

**Proof.** At physical clock $pQ$ put the depth $v$ relative to $(pQ+1)P-1$. Until clock $(p+1)Q$ both formulas from Section 2 hold in local time with $a=A-p$, since $p+1<b$. The entries below use exactly $p(Q+1)$ actual steps, charging a repetition on the first input at the ending boundary to the cell just finished in case of a miss. One may also apply (1) after subtracting $pPQ$ in position while the local position lies in $[0,PQ)$. In using the proof at the very end of a cell, the signed formulas on the original clock remain valid even if that interval has been crossed.

For a start on the side $\lambda\le c-\delta$, at the end of the first cell the new fraction relative to $QP$ is $\lambda+O(b^{-1/12})+o_h(1)$ by (1). Apply the last case again at the next coefficient. Up to $M$ cells the accumulated error is $O(M b^{-1/12})+o_h(1)=o(1)$, and the change of coefficient divided by $b$ is at most $M/b=o(1)$. Thus the argument continues with half the original margins and the new fraction remains strictly inside $(0,1)$. In particular
$$
            T_d^n(x)=x+n(P-b)+o(P)\qquad (0\le n\le N),               \tag{3}
$$
since replacing $1/(Q+1)$ by $1/Q$ on each cell adds $O(M/Q)$ to the normalized error.

For a start with $\lambda\ge c+\delta$ the depth at the end of the first cell is $o(P)$ with negative part at most $2H$. On each further cell from such an entry, until the first hit,
$$
                              v/P=i/Q+o(1)
$$
in the local clock. The upper estimate is SpeedBCeiling, applied on all nonnegative portions, and the lower one is SignedFront, (4), from the signed origin. On an initial negative run its recovery is included in that proof. A hit is near the deadline, leaving only $o(P)$ after the reset. Indeed the coefficient after subtracting the clock prefix there is below $b(\Xi-\delta)$, so the bound on that new entry is independent of the old error. More precisely, from $v/P\le\delta/10$ and $v\ge-2H$ this argument gives the same uniform $o(P)$ bound for the next entry. A miss has bounded deficit by SignedFront and charges one repetition at the boundary, with new depth $O_b(h)$. Thus the errors in this argument do not accumulate with the number of cells. On cells $1\le p<M$ it gives
$$
      \frac{T_d^{\,p(Q+1)+i}(x)-(p(Q+1)+i)P}{P}
                    =1-p-i/(Q+1)+o(1)\qquad(0\le i\le Q+1),        \tag{4}
$$
where here $i$ counts actual steps in the cell.

Comparing (1), (3), (4), the difference $T_d^n(y)-T_d^n(x)$ in units of $P$ is at all common times between $-o(1)$ and $1-\delta+o(1)$. If the smaller start obeys $\lambda\le c-\delta$ it is also at least $\delta-o(1)$. Indeed on the first cell the difference in the mixed case increases from $\mu-\lambda$ to $1-\lambda$, and on later cells it stays at $1-\lambda$ to the stated accuracy. Every single step is at least $d=P-o_h(P)$. So an unequal-count meeting in this range is impossible, and no meeting is possible in the separated case.

For both starts on the other side apply [FrontRows](FrontRows.md) in row one at margin $\delta/4$. Its reductions in Sections 1–2 take at most $4+\lceil\log_4 b\rceil$ cells before the small-entry classification. The next two coefficients are already classified in the same case, since $O(\log b)$ shifts cannot enter the forbidden neighborhoods under the stated distance assumption. Section 3 there gives a common visit for equal phases in the indicated time. Distinct phases cannot give a same-time meeting by doubling modulo $m$. This proves the assertions. $\square$

## 4. At either transition

There is a restriction even when the distance assumptions in (1) at a change of regime are removed. Take a sequence of bases tending to infinity with orders sufficiently large at each base, and assume $x/P\to\lambda_0\in(0,1)$ and $c\to c_0$. In the following statements, convergence of the normalized trajectory means uniform convergence at the grid times $\tau=n/(Q+1)$. Equivalently one can interpolate linearly. We use iterated limits, or a diagonal on which the fixed-base errors tend to zero at all fixed positive margins.

* If $\lambda_0=1+c_0$, every subsequence has a further subsequence with limiting trajectory $\lambda_0-\min(\tau,t_*)$ for some $0\le t_*\le\lambda_0$.
* If $\lambda_0=c_0$, the same conclusion holds with $\lambda_0\le t_*\le1$.

We do not claim all stopping times $t_*$ are realized.

**Proof.** On a nonnegative portion before a first hit, the limiting increase of $v/P$ between any two times $s_0<t_0$ is between zero and $t_0-s_0$. For the lower bound use the reverse comparison below $P$, allowing a fixed positive fraction as an extra floor and then letting it decrease to zero. For the upper bound subtract the time prefix at the preceding $R$-grid point and use the argument for (2) with the current height as initial bound, as in Section 2. If $A-j<-2b$ one can increase that upper coefficient to $-2b$ since this ceiling uses no phase. The same bounds hold after the reset, allowing a negative part of magnitude $O_b(h)$ and starting the upper estimate at a fresh nonnegative entry when needed. These estimates are uniform for all two endpoints at fixed base, by including the normalized starting bound rounded up on a fixed finite grid before passing to the limit. For the reverse estimate use AnyStride uniformly on floors between a fixed fraction of $P$ and $P$.

It follows by compactness, stopping at the first tentative hit and passing to a convergent subsequence of its time when necessary, that the depth has continuous limiting pieces $v/P\to f(t)$. Each piece has nonincreasing $f(t)-t$. On such a piece suppose that
$$
                               f(s_0)-s_0<-c_0 .                     \tag{5}
$$
If $f(s_0)<1$, take the next spatial pivot in units of $Q$ just above the current nonnegative depth, or a pivot one unit $Q$ higher to ensure separation at a fresh entry. Take the time prefix in units of $R$ at or just before the current clock. If these are $pQ$ and $jR$, the effective coefficient on the excess is $A+p-j$ and the phase is preserved. By (5) it is below $b\Xi$ by a fixed positive fraction of $b$. In the first transition $A/b\to \Xi+c_0$ in the sense of a vanishing difference, with $c_0>-1$, and in the second $c_0>0$, so this coefficient is at least $-2b$ for large bases. Every excess portion enters at $O_b(h)$, and SpeedFront precludes any further macroscopic increase up to the end of the piece. Thus $f$ is constant thereafter. When $f(s_0)=1$ it already has the largest possible value.

At the first transition $f(0)=1-\lambda_0=-c_0$. The equality set for the nonincreasing difference is an initial interval. After it, (5) and continuity force the depth to be constant. A hit thus requires its limiting time to be at least $\lambda_0$. Even if it occurs later than this, the physical residual has already approached zero at $\lambda_0$ and the post-reset depth stays small by (5) at the reset. Without a hit the plateau may start earlier. At the second transition the lower argument before the reset has a strict margin because $1+c_0-\lambda_0=1$. Thus the first reset has limiting time $\lambda_0$, and just after it $f(\lambda_0)-\lambda_0=-c_0$. Repeat the preceding argument on that piece. A second hit is excluded in both cases by (2) and the positive lower bound on first hitting time. Undoing the chart at the hold gives the asserted residuals. $\square$

For example, at the first transition, reaching depth $P-o(P)$ at the end of the interval without attaining $P$ requires staying at depth $P-o(P)$ from every fixed normalized time strictly larger than $\lambda_0$. A first exact hit much later than the onset of this plateau is not excluded.

Section 3 concerns the stated times. In particular its separation conclusion gives a lower bound on the time needed to meet in these tests and does not give nonmeeting at later powers. The [integer checks](verify_pulse.py) compare the signed coordinates with the ordinary map, including the cell endpoints and the time at a boundary repetition.
