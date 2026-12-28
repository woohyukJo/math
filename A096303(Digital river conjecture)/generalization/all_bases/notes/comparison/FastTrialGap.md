# A uniform relative gap below the first fast line

**Status.** Hand proof using [FractionalTracking](FractionalTracking.md) and the short-word estimates in [MeshPassage](MeshPassage.md). The constants are chosen for a stated starting order and a strict relative gap. They are not intended as a practical search range.

Fix $b\ge128$, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$ and a minimal rotation orbit $\mathcal P$ of a stable nonzero cycle. Let $g$ be the first coefficient for the **exact** line of speed $b$ on this orbit. A test path uses the more permissive ordered upper rule
$$
       x(t+1)\le F(x(t))+a-s(t),\qquad x(t)-t+a-1\equiv2^t p\bmod D,
                \quad p\in\mathcal P .                              \tag{1}
$$
It may enter at any clock and must remain nonnegative. Put
$$
                L_0=b^5,\qquad S=b^h,\qquad H_h=b(h+2)^{12}.
$$

**Theorem.** At every $a\le g-5$, for every $h\ge b^{40}$, the peak of (1) through $S$ from any height at most $H_h$ is strictly less than
$$
                         bS-S b^{-L_0}.                             \tag{2}
$$
We give the descent in a form that also bounds unit-speed trials. In the fast proof, a direction which cannot be excluded by the mass inequality returns to the **same trial at a strictly smaller order**.

## 1. Starting the induction

We have $g\le\lfloor b/2\rfloor+3$. Indeed at that coefficient [ZeroLeadRows, Section 2](../rivers/ZeroLeadRows.md) supplies near hits at unbounded orders from a fixed positive input on the orbit. At a smaller coefficient than $g$ this is impossible by [FastLines](FastLines.md). If $a\le-\lceil D/2\rceil-3$ the upper bound of [SpeedB, Section 1](SpeedB.md) already proves (2). We therefore take $-b\le a\le\lfloor b/2\rfloor+1$.

For $b^{40}\le h\le b^{b^{25}}$ suppose there is an attainment of (2). Divide into $b$ cells of time $S/b$ and position length $S$. The proof of MeshPassage, Section 3, using only its upper estimate at order $h-1$, puts the attainment in the last cell. The original floor fits $3b(h+1)^{13}$, and different cells need only $Dh+b$ on entry over their pivots. A negative coefficient can be raised to zero for this unrestricted upper bound. For each parameter in the orbit use the final $l$ cells ending in the prescribed deadline tag, $1\le l<b$. This gives the witnesses of FractionalTracking at speed $b$. The same projection works for ordered inequalities since the input prefixes add on the last nonnegative excess before the target, and normalized phases rotate inside $\mathcal P$.

By that theorem the exact trajectories at $a+4$ from any fixed sufficiently large start at clock zero give near hits at arbitrarily high powers. This contradicts $a+4<g$. The same observation works up to $h=b^{b^{b-3}}$, but the shorter stated interval suffices.

## 2. A clock tree for two choices of speed

For the induction suppose $h>b^{b^{25}}$ and the fast claim is known at every smaller order down to $b^{40}$, simultaneously at all coefficients through $g-5$. We set up a second use at speed one. Write $v=1$ for the fast argument and $v=0$ for the second use. In both cases consider (1) on $[0,S]$, truncated at position $b^v S$, with initial height at most $H_h$ for $v=1$ and at most $S$ for $v=0$. Denote the running maximum with constant extensions by $X$. With $W_r$ and $D_r=\sum_{i=0}^{D}r^i$ the interval mass and the single-digit sum from [DeepPassage](DeepPassage.md), use
$$
            \rho([l,t))=\frac{W_r([X(l),X(t)))}{D_r^v W_r([l,t))}.
$$
Here $D_r$ denotes the quantity called $L_r$ there. Put $A_-=\lceil D/2\rceil+3$. Use one row of the following table. The lower coefficient $c_-$ and the density $\beta$ below concern **local increments**.
$$
 \begin{array}{c|ccc}
 v & r & c_- & \beta\\ \hline
 1 & b^{-1.15/b^2}& -A_- & 1-b^{-4}\\
 0 & 1/2\le r\le b^{-1.15/b^2} & c-4 &
                                   (1+b^{-4})r^{c-4-a}
 \end{array}                                                       \tag{3}
$$
In the second row $c$ is the exact finite-peak threshold of [ExactFloor](ExactFloor.md) on this orbit and we impose
$$
 \begin{gathered}
       c-4\le a\le\lfloor b/2\rfloor+1,\qquad D_r r^{g-c-1}\le1,\\
       r_*=b^{20\cdot20^b},\qquad h\ge r_*^{10}.
 \end{gathered}                                                     \tag{4}
$$
For this second use take the **proved** fast theorem for all orders. The proof for $v=1$ will not use any consequence of the second row.

We show the following impossibility. At the root or on any aligned first-digit time interval the ratio cannot exceed
$$
      1-b^{-5}\quad(v=1),\qquad
                  (1+b^{-3})r^{c-4-a}\quad(v=0).                    \tag{5}
$$
Attaining (2) would violate (5) at the fast root, since the missing final mass is at most $D_r^{-L_0}$ of the total, and the initial mass at most $H_h/D_r^{h+1}$. This proves the induction once the impossibility is established.

Here are the ceiling bounds used below. On an aligned clock with $b^p$ inputs in our tree we always have $p>h-h/(100b^2)$. A single crossing size from below any positive pivot before truncation is at most $J=3b(h+2)$. At a local coefficient strictly below $c_-$ we have a bound on the excess from this floor, and a return to a specified restart floor at the end of the block, as follows.

* For $v=1$ use the floor $J$ and peak $3bJ$ by SpeedB. The last $3bJ$ clocks restore the floor by the complement estimate of DeepPassage.
* For $v=0$ use $s_0=\max(r_*,\lceil\log_b J\rceil)$, floor $b^{s_0}$ and peak $2b^{6s_0}$. Indeed [FourUnitSurvival, Section 1](FourUnitSurvival.md) selected a coefficient $a'$ with a bounded test through $a'-1$ at order at most $r_*$. Its proof gives $c\le a'+4$ by actual positive lower speed at $a'+4$. Thus this test covers every coefficient through $c-5$. Apply FiniteBounds as in that proof at floor $b^{s_0}$. On the final $b^{7s_0}$ inputs the clock costs more than the digit sum anywhere in this peak, plus the coefficient, so the restart floor is restored.

The estimates also hold on the final parts of these clock words, with arbitrary fresh restarts. In both rows the same return works down to clock exponent $h/3$. Indeed $s_0<h/1000$ in (4), and $J$ is only linear in $h$. Prefix removal preserves the ordered phase, as all the time shifts are multiples of powers of order at least $h/3$. The integer coefficient in the translated upper inequality includes the actual digit sums of the prefixes.

### Extracting the tree

Let $N=b^{16}$. Assume a violation of (5) and descend as in DeepPassage, (7)–(8). We record the estimates for the wider range of weights so that the depth is explicit. On $I=[iR,(i+1)R)$ with $R=b^p$ decompose the output increase into full aligned cells of width $b^v R/b^w$, starting at $w=0$. Index a cell by $j$, put $C=a+s(j)-s(i)$ and use depths through $\lfloor p/2\rfloor$. Every full cell satisfies $C\ge c_-$ by the preceding peak bounds, since its width exceeds those bounds. It contributes $D_r^{-w} r^{C-a}$. Here the entry over its origin is at most $J$ even at a later start because the running maximum already includes the original entry.

The remaining two pieces contribute at most $2 D_r^{-\lfloor p/2\rfloor}r^{-D(h-p)}<b^{-3}$ in total. At $w\ge1$ there are at most $2b$ cells per depth and $r^{C-a}\le2^{2b}$. Thus the depths beyond $b^3$ contribute less than $b^{-3}$ since $D_r\ge1.5$. At depth zero use the crude estimate (4) of DeepPassage at $C$ from the leftmost cell with that coefficient, giving at most $2+b[100(b+C_+)]^2$ such cells. As there, the sum from $C>b^4$ is less than $b^{-3}$, even including the later depths. For example bound the combined tail by $\sum_{C>b^4}10^6 b C^2 b^{-C/b^2}$ using $C-a\ge C/1.15$. Hence $\rho(I)<b^{10b^2}$, and if $\rho(I)$ violates (5) there is a full cell with
$$
                     w\le b^3,\qquad c_-\le C\le b^4.              \tag{6}
$$

If any descendant through $N$ levels has ratio below $\beta$, its relative time mass is at least $(2^{-D}/b)^N\ge b^{-2bN}$. The weighted average then gives another interval at that same depth increasing the current ratio by a factor at least $1+b^{-3bN}$, since the relative gap between (5) and $\beta$ exceeds $b^{-6}$. This cannot repeat $b^{5bN}$ times by the upper bound on $\rho$. Also $2+Nb^{5bN}<h/(100b^2)$. Thus choose $I$ satisfying (6) with all descendant ratios through $N$ levels at least $\beta$.

## 3. Markers of small absolute height

Normalize the clock as $(i+\tau)R$ and space in units $b^vR$. Write $s(y)$ on a terminating fraction for the digit sum after clearing its denominator by a power of $b$. In the full cell of (6), begin at its left endpoint $y$. Set $M=N-5$. At a level whose **integer** height is $Y=y b^v R$ use the marker width
$$
             H'=4bJ\quad(v=1),\qquad H'=b^{7s_0}\quad(v=0).
$$
We use levels well inside the right end, with depth through $M-L_0-100$. There is a marker $\tau$ such that
$$
   Y\le X((i+\tau)R)<Y+H',\qquad
                  a+s(y)-s(i)-s(\lfloor b^M\tau\rfloor)\ge c_- .    \tag{7}
$$
Otherwise use the portion of clocks between the first recorded attainments of $Y$ and $Y+H'$ in $I$. On removing $Y$ in space and the current whole prefix at depth $M$ in time every nonnegative excess has coefficient below $c_-$. The input at the first attainment is at most $J$ above $Y$. The two bounds and returns of Section 2 applied successively to these blocks keep every excess below $H'$, a contradiction. This is [DeepPassage, Section 3](DeepPassage.md) with the marker width in integer units. Note that $H'$ is smaller than $b^{p-N-100}$ in either use.

Select a clock marker at $y$ and a digit position $d$ **strictly beyond** its current spatial depth. Require the time digits from $d$ through $d+L_0+60$ to be zero. Put
$$
       u=b^{-d}\lfloor b^d\tau\rfloor,\quad C=a+s(y)-s(i)-s(u),
                  \quad R_d=R/b^d .
$$
Start at $d\ge w+2$ and on repetition increase $d$ by at least $L_0+70$. We always take $d+L_0+100<M$. During the first $2b^4$ steps the number of nonzero time digits through $M$ is at most $4b^4$, by (6)–(7) and the addition of only one spatial unit per step. Trying disjoint groups of $L_0+70$ digits therefore fits, since
$$
        b^3+2+2b^4(4b^4+2)(L_0+70)+L_0+100<M.
$$
The spatial level $y'=y+b^{-d}$, with its own marker $\tau'$, stays inside the selected cell. We will show that $C$ must decrease by at least one at each step, starting at most at $b^4$. Throughout this argument $C\ge c_-$.

First $\tau'\ge\tau$ by the order of the two marker intervals. For $0\le m\le10$, if $\tau'\ge u+b^{-d-m}$, the descendant ratios summed from $u+b^{-d-L_0-50}$ to $u+b^{-d-m}$ give
$$
              \beta(1-D_r^{-L_0})\le
                                  D_r^m r^{C-a}(1+D_r^{-L_0}).      \tag{8}
$$
Indeed the output is covered by the full spatial increment $b^v R_d$ and a piece of length $H'$ in the next cell. Both excess mass allowances are smaller than the displayed ones. This is the calculation of DeepPassage, (10), with the corresponding normalization. If $\tau'\ge u+2b^{-d}$ the same calculation gives (8) at $m=0$ with $1-D_r^{-L_0}$ replaced by $1+r-D_r^{-L_0}$ since the $d$th digit was zero. This is impossible. For $v=0$ already (8) at $m=0$ is impossible by (3). For $v=1$ use $r^{C-a}<1.05$ and $r>0.95$ in the doubled-interval test.

Write $\delta=(\tau'-u)b^d$, so $0\le\delta<2$. We must have $\delta\ge b^{-10}$. Otherwise a passage of $b^v R_d$ is required through time $b^{-10}R_d$ after $u$, starting within $H'$ above $Y$ at or after $\tau$. Use the last nonnegative portion, subtracting $Y$ in space and $(i+u)R$ in time. All time digits add on the inputs, so the coefficient is at most $C$ and the ordered phase is preserved. The fast estimate (5) of DeepPassage would give $C>0.91 b^{v+10}>b^4$.

If the new marker has gained at most one unit in digit sum over the prefix $u$ by depth $d+L_0+40$, then
$$
          b^{-m}\le\delta\le b^{-m}+b^{-L_0-40}
                     \quad\text{for some }0\le m\le10.              \tag{9}
$$
This includes the possible single digit at position $d$, so no carry is lost. If $v+m\ge2$, use the same fast estimate up to the upper time in (9). This gives $C>0.91 b^{v+m}$. For $v=1$ we have $D_r^m r^{C-a}\le b^{m-1.15(0.91 b^{m-1}-a/b^2)}$, whose maximum is at $m=1$ and is below $0.9$. For $v=0$ we have $C\ge c-4+m(g-c-1)$, so $D_r^m r^{C-a}\le r^{c-4-a}$ by (4). Either case contradicts (8).

## 4. The return to a fast trial

The only cases left have $v+m=1$. Put $T=R_d/b^m=b^{p'}$, so $b^vR_d=bT$, and $h/2<p'<h$. By (8) the coefficients obey
$$
       C\le a\quad(v=1),\qquad C\le g-6\quad(v=0).
$$
In the first case $C\ge a+1$ would give a factor at most $r<1-2b^{-4}$. In the second, $C\ge g-5$ gives $D_r r^{C-a}\le r^{c-4-a}$. The numerical slack in each case absorbs both $D_r^{-L_0}$ errors. For $v=0$, $m=0$ was already excluded, as required.

In local coordinates from the same marker and prefixes as above, a passage of $bT$ is now required by $T+T b^{-L_0-30}$. For $v=1$ any actual portion above $Y$ after the marker has entry at most $H'=4bJ<H_{p'}$, at coefficient $C\le g-5$. Thus through clock $T$ the smaller-order induction rules out even $bT-T b^{-L_0}$. For $v=0$ subtract **one more spatial power** $b^{8s_0}$ above $Y$. Every crossing enters that excess within $J<H_{p'}$, at upper coefficient $C+1\le g-5$, and the marker is below that pivot. The new phase convention is exact modulo $D$. The fast theorem, already proved when using this row, applies through $T$. The extra spatial power is less than $T b^{-L_0}/2$. In either row the original target is still missed by at least $T b^{-L_0}/2$ at $T$, including if the needed portion has not yet entered.

It cannot be reached in the extra time either. Put $G=T b^{-L_0-1}$, $Z=T b^{-L_0-30}$. An excess above $Y+bT-G$ on $[T,T+Z]$ starts at most at $J<Z$ from a crossing. Subtract this spatial pivot and the full time origin of the extra interval. The time digits at $u$ have room for the added single one, and the extra spatial prefix above $Y$ has digit sum at most $D(L_0+2)$. Thus the coefficient is at most $2b^6$. By DeepPassage, (4), this gives peak at most
$$
                   b Z [100(b+2b^6)]^2<G .
$$
This contradicts (9). The use of the smaller-order induction concerned the actual upper trajectory, not the running maximum as a putative trajectory. All estimates on excesses can be stopped on a first attainment. If the state drops below a pivot, each later fresh portion satisfies the same upper estimates.

Hence the new clock prefix gains at least two units by depth $d+L_0+40$. All later prefixes include this gain. As $s(y')=s(y)+1$, the next $C$ decreases by at least one, which is impossible after $2b^4$ selections. This proves (5) and closes the strong induction for the theorem. $\square$

For the unit row of (3), the proof gives the following separate conclusion. Under (4), from height at most $S$, the mass ratio (5) at $v=0$ bounds the whole clock interval and each first-digit subinterval. In particular a strict mass test can exclude early attainment on a **specified finite range of orders starting at the cutoff in (4), as well as at every larger order**. See [UnitMesh](UnitMesh.md). The [checks](verify_fractional_tracking.py) include the two choices of marker, the decreasing order and the shifted time budget.

## 5. A finite interval of five integers without knowing the exact coefficient

There is a useful converse to the way we used the induction. For each $b^{40}\le h\le b^{b^{25}}$ test (1) from $H_h$ through clock $S$, for the thresholds
$$
             bS-\Delta_h(a),\qquad
             \Delta_h(a)=b^{h-L_0-2}+(a+b)b(h+2)^2,
             \qquad -b\le a\le\lfloor b/2\rfloor+1 .
$$
Let $f$ be the smallest successful coefficient or $\lfloor b/2\rfloor+2$ if none. Then on every orbit
$$
                 f\le g\le f+4,\qquad f_{i-1}\le f_i+1              \tag{10}
$$
where $i$ indexes the orbits in doubling order. All inputs for the finite search are specified by the base and the orbit.

The upper bound on $g$ follows from Section 1 since $\Delta_h(a)<S b^{-L_0}$ and $g\le\lfloor b/2\rfloor+3$. For the lower bound note that the induction in Sections 2–4 at $v=1$ uses only the absence of earlier trial successes through the tested coefficient, and its upper bound $\lfloor b/2\rfloor+1$. It applies to all coefficients below $f$, starting with the finite failures, using $\Delta_h$ in place of the old deficit. The initial mass loss only decreases. In the one recursive case the smaller trial leaves at least $T b^{-L_0-2}$ of gap. Use $G=T b^{-L_0-3}$ instead of $T b^{-L_0-1}$ in the extra-clock argument. The bound from (4) of DeepPassage is still strictly below $G$. Thus no such coefficient admits an exact speed-$b$ trajectory from a fixed floor, which would eventually pass every trial at its coefficient. [SupportedRecords](SupportedRecords.md) supplies just such a trajectory at $g$. This proves $g\ge f$.

The last inequality follows by delaying a witness by one and adding one to its coefficient. The increase in the allowed deficit pays for discarding one final step, and the normalized phase moves to the preceding orbit. At the upper end of the search one can use the fallback value. In particular $g_{i-1}\le g_i+5$ with an explicit lower cutoff on the base. This version does not require any unit-coefficient bounds.
