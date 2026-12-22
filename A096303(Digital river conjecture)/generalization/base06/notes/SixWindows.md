# Three exclusions from a single base-six calculation

Put $s=s_6$, $F(x)=x+s(x)$, $P=6^h$, $Q=P/6$ and $\delta=6^{-7}$. On a nonnegative portion of
$$
 x'=F(x)+a-s(i),\qquad x-i+a-1\equiv 2^i p\pmod5, \tag{1}
$$
the input clock $i$ increases by one. A portion ends at any negative output. A hit is an output at least $P$.

**Theorem.** From an entry of size $o(P)$ at any nonnegative index, the following hits are impossible for all sufficiently large $h$.

| Case | $a$ | $p$ | Excluded input indices |
|---|---:|---|---|
| I |2|2 or 3|$i\le Q+\delta P$|
| II |3|1|$i\le Q+\delta P$|
| III |3|2|$i\le 2P/9$|

In particular III covers the required cut $7P/36+\delta P$. We use one finite inequality for all three cases and [DigitDelay](../../all_bases/notes/comparison/DigitDelay.md) to extend the third exclusion. The finite part uses 1296 heights and a clock of length 36. A separate [integer verifier](verify_six_windows.py) reproduces it.

**Lean coverage.** For the entry sizes used here, [the two-phase certificate](LeanSixCells.md) covers I and [the exact certificate](LeanSixOne.md) covers II. An [eight-step argument](LeanSixGrid.md) covers III. The [combined theorem](../../all_bases/lean/Classification/Six/Windows.lean) uses $h\ge88$ and an entry of at most $6^{h-18}$.

## 1. A local cost

Put
$$
 r=4/5,\quad L=1+r+\cdots+r^5,\quad w(j)=r^{s(j)},\qquad
 B=6^4,\quad M=36,\quad H=33 .
$$
We price a step at its clock weight $w(i)$. In a spatial cell $[BA,B(A+1))$ use $y=x-BA$. On a clock block $i=MJ+u$ put $c=a+s(A)-s(J)$. As long as the input lies in the cell,
$$
 y'=F(y)+c-s(u),\qquad y-u+c-1\equiv 2^u p\pmod5. \tag{2}
$$
Indeed $4\mid M$ and $B\equiv M\equiv1\bmod5$. The price divided by $w(A)$ is $r^{a-c+s(u)}$, at least $r^{3-c+s(u)}$ for every case. We always use the latter, smaller price.

Call a cell good if
$$
 F(x)\le BA+s(A)+H\qquad (0\le x<BA). \tag{3}
$$
If the path enters it from below at an update with $v=c-s(u)$, the **output** $y$ of this entry satisfies
$$
 0\le y\le H+v,\qquad y-u+c-2\equiv2^{u+1}p\pmod5 . \tag{4}
$$
The congruence follows from the absolute output at index $i+1$ with the old $J$, even at $u=M-1$.

Consider a passage from below a good cell to its upper boundary or higher, with all intermediate states in the cell and at least one intermediate state. Charge half the price of the entry and exit steps and the full prices of all intervening steps. In addition to the original freedoms, allow an independent choice of coefficient and phase $p\in\{1,2,3\}$ at each clock block boundary. One may also decrease the height inside the cell for free at such a boundary.

**Finite inequality.** In these enlarged choices the price in units of $w(A)$ is at least $D_0 L^3$, where $D_0=101/100$.

Here is the full finite recurrence. Use the vertices $0,\ldots,B-1$ for heights at clock block boundaries and $B$ for the goal. Initialize the cost $C(x)$ of each vertex at $2L^3$ as a cap. Use the following operation $\operatorname{run}(y,j,c,z)$ with starting cost $z$.

* For $u=j,\ldots,M-1$, put $k=c-s(u)$ and replace $y$ by $F(y)+k$. A negative output discards the operation. At $y\ge B$, lower $C(B)$ to the smaller of itself and $z+r^{3-k}/2$, and stop. Otherwise add $r^{3-k}$ to $z$ and continue.
* At the end of the block lower $C(y)$ to the smaller of itself and $z$. This also specifies the empty operation at $j=M$.

First use all $0\le u<M$, $-H\le v\le26$, $c=v+s(u)$ and the heights in (4) for any of the three phases. Apply $\operatorname{run}(y,u+1,c,r^{3-v}/2)$. Then process $x=0,\ldots,B-1$ in increasing order. For each $-19\le c\le26$ with $x+c-1$ congruent to 1, 2 or 3 modulo 5 use
$$
 \operatorname{run}\left(x,0,c,\min_{x\le z<B} C(z)\right).
$$
The result is
$$
 \frac{C(B)}{L^3}=\frac{1941524825620823}{1915512236111250}>D_0 . \tag{5}
$$
The verifier uses only nonnegative integer prices in this recurrence. On multiplying by $2\cdot4^{33}5^{46}$ each half-price is $4^{36-k}5^{43+k}$, with $-43\le k\le36$.

To check sufficiency of the recurrence, a block with $c\le-20$ cannot increase the height since $s(y)\le20$ inside the cell. The first cost for $v\ge27$ or for a full block with $c\ge27$ already exceeds the cap even at half price. The remaining entry choices have $H+v<B$. Finally, in a least-cost passage the paid inputs at successive full block boundaries can be taken strictly increasing. If a later input is no larger than an earlier one, one may instead drop to it for free before the earlier operation, omitting the intervening costs. The minimum in the display allows precisely a free decrease before a new paid input. This proves the finite inequality, with (5) its computational step.

## 2. Accounting for exceptional cells

For $x=B(A-d)+z$, $1\le d\le A$, $0\le z<B$, we have
$$
 F(x)\le BA-(d-1)B-1+20+s(A-d).
$$
A failure of (3) for $d=1$ needs $\nu_6(A)>3$. For $d\ge2$ let $\ell$ be the highest differing digit position of $A$ and $A-d$. Then $s(A-d)-s(A)\le5\ell-1$. A failure requires $\ell>3+(d-1)B/5$ and $A\bmod6^\ell<d<1+5\ell/B$.

Use the mass function $M_r$ of [DigitDelay](../../all_bases/notes/comparison/DigitDelay.md), equation (2), writing a subscript to distinguish it from the clock length. On an interval of scaled spatial levels $[x,y]$ the mass of cell indices, divided by $L^{h-4}$, tends to $M_r(y)-M_r(x)$. We count only whole cells. This follows immediately for aligned intervals of any fixed depth by factoring over the low digits of $A$, and then for arbitrary fixed intervals by continuity. The same holds for convergent endpoints. In this normalization the mass of bad cells has limsup at most
$$
 \eta\big(M_r(y)-M_r(x)\big),\qquad
 \eta=L^{-4}+\sum_{\ell>3+B/5}(1+5\ell/B)L^{-\ell}. \tag{6}
$$
Indeed trailing zeroes of length 4 cost a fraction $L^{-4}$ of the mass. For the other failures each permitted low string has weight at most one. On an aligned interval use this bound for $\ell$ up to the number of free digits. Larger $\ell$ can occur only a bounded number of orders further up at fixed depth in a bounded scaled range. Each such order allows only $O(h)$ indices in that interval, of negligible normalized mass. Approximation by aligned intervals then gives (6).

A single step may skip a good cell completely. Writing $u$ for its overshoot of $B(A+1)$, (3) gives $w(A)\le r^{B-H-3+u}w(i)$. For a given step the overshoots of distinct skipped cells are spaced by at least $B$. Thus their total weight is at most $\zeta w(i)$ with
$$
 \zeta=r^{B-H-3}/(1-r^B) .
$$
For the other good cells traversed, select the last entry from below before the first attainment of the upper edge. These passages are ordered, and consecutive passages can share only an endpoint step. The half-prices ensure that the total charge does not exceed the available clock weight.

## 3. An inequality on every intervening interval

Suppose an exclusion failed along an unbounded sequence of scales. Stop at the first hit of $P$, and pass to a record limit $f$ in the convention of [CriticalSpeed](../../all_bases/notes/comparison/CriticalSpeed.md). A single jump before the hit has upward size $O(h)$, so $f$ goes from 0 to 1. Let $T$ be the limit of the scaled hitting times along this subsequence. Extend constantly after the hit, and let $g(y)$ be the last time at $0\le y<1$.

Take $0\le x<y<1$ and apply the preceding bookkeeping to the steps between times approaching $g(x)$ and $g(y)$ at which the corresponding records are attained. To avoid any issue at a plateau, one can start at $g(x)$ and take the first record exceeding the earlier record by $o(P)$ on its right. For each fixed positive time increment within the range the record is strictly larger, so the first such strict record converges in time to $g(x)$ and in scaled height to $x$. The same argument applies at $g(y)$. The starting cell is discarded at negligible normalized cost. The endpoint $y=1$ is also allowed if we use $T$ in place of $g(1)$.

Let $\Delta$ be the difference of $M_r$ at these two clock endpoints and let $\Delta_x=M_r(y)-M_r(x)$. The clock mass divided by $L^h$ tends to $\Delta$. The available good cell mass divided by $L^{h-4}$ has lower limit at least $(1-\eta)\Delta_x-\zeta L^4\Delta$. Each unit of this cell mass needs $D_0L^3$ units of clock cost. Thus
$$
 L\Delta\ge D_0\big((1-\eta)\Delta_x-\zeta L^4\Delta\big),\qquad
 L\Delta\ge\kappa\Delta_x,\qquad
 \kappa=\frac{D_0(1-\eta)}{1+D_0\zeta L^3}>\frac{251}{250}. \tag{7}
$$
The final rational comparison uses (6). Its infinite sum is a geometric tail and its first moment.

Since $M_r(6t)=L M_r(t)$, (7) applied to the entire traversal gives $M_r(6T)\ge\kappa$. But $M_r(1+6^{-6})=1+r/L^6<251/250$. This proves I and II.

In III the phase belongs to $\{2,3\}$. For that set the critical coefficient is 2 by [SixForward](SixForward.md) and [SixExit](SixExit.md), as explained in [DepartureTimes](../../all_bases/notes/comparison/DepartureTimes.md), Section 4. At coefficient 3 the last passage theorem of CriticalSpeed therefore gives
$$
 S(6g(y))=S(g(y))\le S(y)+1
$$
at every level with a finite expansion. Apply the lemma of DigitDelay with $H(y)=6g(y)$. Its interval hypothesis follows from (7) and its two weight inequalities hold at $r=4/5$. We obtain $6T>1+2/6$, proving III. $\square$

**Consequence of I.** In the coefficient-two comparison of phases 2 and 3, an entry of size $O(h)$ at any index gives $x_i\le i+O(h)$ through $0\le i\le P$ on its nonnegative portion. Indeed use Sections 1–2 of [LogarithmicError](../../all_bases/notes/comparison/LogarithmicError.md) with $V=1$, $\beta=1/6+\delta$ and depth 7. Every seven-digit prefix at or after this cut has digit sum at least 2, so the excess coefficients are at most 1, covered by SixForward. The same unit bound at coefficient one in phases 1 and 4 follows from [CrossingCost](../../all_bases/notes/comparison/CrossingCost.md) and LogarithmicError.
