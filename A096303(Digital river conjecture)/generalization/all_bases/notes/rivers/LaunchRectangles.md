# Several necessary phases inside each exceptional block

**Status.** Conditional hand proof at a fixed base. We use the one common early exit of [WeightedBridge](WeightedBridge.md), without imposing an early exit at the individual thresholds. The two indices come from [PhaseRectangles](PhaseRectangles.md), with the rotation between blocks of [RecordRuns](RecordRuns.md). Here the reference coefficient is the exact finite-peak threshold, even if it admits no unit line. The explicit weight test sets both dimensions, and the necessary inputs lie in a fixed interval after scaling.

Let $b\ge11$, $D=b-1=2^\alpha m$, $m$ odd, $s=s_b$ and $F(x)=x+s(x)$. Take any nonzero doubling label $\mathcal R$ of period $\ell$ for $T_e=F+e$, $e\ge0$. Write $\mathcal P$ for the lift of $-\mathcal R$ modulo $D$ divisible by $2^\alpha$, and $\sigma$ for doubling on it. Write $\ell=Gu$, where $G$ divides a power of $b$ and $(u,b)=1$. Index the $\sigma^G$-orbits $\mathcal P_i$ in order of doubling.

Use the following coefficients on $\mathcal P_i$:

* $c_i=a_{\rm f}$, the first coefficient without a linear bound on exact peaks in [ExactFloor](../comparison/ExactFloor.md).
* $g_i$, the least coefficient of the line of slope $b$ in [FastLines](../comparison/FastLines.md).

Write $c=\min c_i$, $g=\min g_i$. Take an integer $\max c_i\le C\le\lceil b/3\rceil$ with the early exit property of WeightedBridge, Section 1, on the entire lift. The choice $C=\lceil b/3\rceil$ always has this property by [ThirdPassage](../comparison/ThirdPassage.md), since any height at least $C-1$ at clock two can be preceded by zero at clock one under its lower inequality. Put $\Delta=C-c$, $v_i=C-c_i$.

## 1. Rectangle criterion

Choose integers $N,W\ge1$, set $U=\Delta+N+1$, and assume
$$
 \begin{gathered}
         U+W+2\le b,\qquad c+D-1\ge A_1:=\lceil b/2\rceil+8,\\
 0<r<1,\qquad L=\sum_{j=0}^D r^j,\qquad Lr^{g-c}\le1,\qquad
                       r^{-U}+r^b<1+r^W .                           \tag{1}
 \end{gathered}
$$
In particular $g-c>U$ because $r^{-U}<1+r^W-r^b<L$. The speed comparisons below therefore have $g_i-c_i\ge3$.

For $p\in\mathcal P_i$ consider the ordinary rule
$$
         x(t+1)=F(x(t))+c_i-s(t),\qquad
                    x(t)-t+c_i-1\equiv 2^t p\pmod D .               \tag{2}
$$
An input at clock zero succeeds if the trajectory stays nonnegative and $x(t)/t\to1$. Mark $p$ if $v_i>0$ and there are arbitrarily large unsuccessful inputs at this phase. Denote this set by $\mathcal B$. Any proven superset of $\mathcal B$ can be used to test the criterion. In particular a phase with a stabilized unit-speed **miss** at $c_i$ is never marked, as proved in Section 2. If there is no unit line at $c_i<C$, allow the whole orbit.

For each residue $Q_0$ assumed infinitely often by $b^{h-1}\bmod\ell$, put
$$
        \Psi(p)=\sigma^{v_i Q_0}p\quad(p\in\mathcal P_i),\qquad
                \Phi=\Psi\,\sigma^{1+DQ_0}\,\Psi^{-1}.
$$
The map $\Psi$ preserves each orbit and commutes with $\sigma^{Q_0}$.

**Theorem.** If at some drift there are two disjoint trajectories on the label, then for **every** such $Q_0$ there is a $p\in\mathcal P$ with
$$
       \boxed{\quad \sigma^{k Q_0}\Phi^a(p)\in\mathcal B
               \qquad (0\le a<N,\ 0\le k<W).\quad}                  \tag{3}
$$
In fact the unsuccessful inputs for all these entries occur together at arbitrarily large powers $Q=b^{h-1}$ with $Q\equiv Q_0\bmod\ell$. Each input $z$ in orbit $i$ lies in the range
$$
                         Q/b^2<z<v_i Q.                            \tag{4}
$$
Thus the absence of one of these rectangles for just one residue proves meeting for the entire label at every drift. For $N=W=1$ the digit-weight test is exactly that of WeightedBridge. This version spends one additional unit in the fast passage allowance. It suffices that all sufficiently large **clock-zero** inputs succeed on the orbits with $c_i<C$.

For example, take $Q_0=1\bmod u$, $Q_0=0\bmod G$, which occurs on an arithmetic progression of heights. Then $\Phi$ is a single cycle, since $1+DQ_0$ equals $1\bmod G$ and $b\bmod u$. Each row in (3) visits $\min(W,u)$ phases within one orbit, and successive rows advance the orbit index by one. In particular
$$
              |\mathcal B|\ge
                 \max\{\min(N,\ell),\ \min(N,G)\min(W,u)\}.          \tag{5}
$$
For $N\ge G$ and $W\ge u$ one unmarked phase anywhere suffices for meeting.

## 2. The exact threshold at a fixed base

Fix orbit $i$, abbreviate $a=c_i$ and use (2). At $a$ every record limit $f$ has
$$
            V(f(t_2))-V(f(t_1))\le V(t_2)-V(t_1)                    \tag{6}
$$
for the cumulative digit mass $V=V_{-\log(2/3)}$ of [BernoulliLines](../comparison/BernoulliLines.md). Indeed at slope at most one the line coefficient is at least $a$ by ExactFloor. At slope $b$ use $g_i-a\ge3$ and $(2/3)^3\sum_{j=0}^D(2/3)^j<1$. At every higher slope use the estimate of WeightedBridge, Section 2, with $c_i,g_i$ in place of $c,g$. If a unit line exists at $a$, it is strictly supported since the same proof works for a neighborhood of $2/3$.

Put $Q=b^{h-1}$ and $R=Q/b$. A nonnegative portion at $a$ entering at any time from height at most $Q/b^2$ has the following property through clock $dQ$, $2\le d\le b$, if present there:
$$
          x(dQ)\le Q+O_b(h)\qquad\text{or}\qquad
                          x(dQ)\ge dQ-h^4 .                          \tag{7}
$$

First use cells of length $R$ with matching pivots $jR$ in both coordinates up to clock $Q$. In each such cell the next pivot cannot be reached by local time $(1/b+\epsilon)R$ for a fixed small $\epsilon>0$. In the first cell this follows from (6) and
$$
                2V(1/b)=2\big/\sum_{j=0}^D(2/3)^j<1 .
$$
For the next cells any inherited excess or fresh crossing has size $O_b(h)$, by the following estimate. Once above the next pivot, remove that pivot in space and remove $jR+R/b$ in time. The new coefficient is at most $a$ until the end of the cell or the first attainment of excess $R$. Every crossing is delayed by at least $\epsilon R$ on this clock, so ExactFloor, (2), gives excess $O_b(h)$ from the crossing height $O_b(h)$. Indeed the clock prefix costs $j+1$ on the remaining inputs. The position prefix costs $j+1$ except at the final carry, when it costs one and the strictly smaller coefficient has a linear bound even without a delay. This proves the induction. For an original entry in a later cell use the last portion above the pivot, whose crossing is fresh.

If there is a first hit of $Q$ by clock $Q$ or a miss of deficit at most $h^4$ there, its last nonnegative portion over $(b-1)R$ projects to an ordinary record at scale $R$, with entry $O_b(h)$. The same argument covers a hit before a later fall. Such records at unbounded orders give the unit line by (6) and compactness. Indeed in the scale $R$ a limit from zero with $f(1)\ge1$ must satisfy $V(f(t))=V(t)$ up to one. If this line is absent, these cases are impossible at all sufficiently large orders.

When the line exists, [SupportedRecords, Sections 3–4](../comparison/SupportedRecords.md) applies. The projected record at $R$ has miss allowance $(h-2)^5$ and gives the identical record at $Q$, with tag advanced to the actual deadline. The subsequent transfers at the cuts $Q,2Q,\ldots,dQ$ use the same signed formula, giving a bounded miss or a hit with bounded lead and overshoot at $dQ$. The latter leaves only $O_b(h)$ possible deficit by the deadline. Without a record at $Q$, every crossing of $Q$ after the cut is delayed by $\gg_b h^3$ clocks and enters at height $O_b(h)$ above it. This follows from the $O_b(h)$ gain below $Q$ and also holds for a later original entry. Subtract $Q$ in time and space until a proposed first attainment of $2Q$. The new coefficient is exactly $a$ and the delayed estimate in ExactFloor gives the small alternative of (7).

Two other facts will be useful.

1. **Uniformity over successful starts.** Every successful launch in (2), regardless of its original height, satisfies $x(dQ)\ge dQ-h^4$ for $1\le d<b$ at all sufficiently high orders with a common cutoff. Otherwise subtract $dQ$ in both coordinates on the delayed crossings up to $bQ$. As above every excess is $O_b(h)$, and $x(bQ)\le dQ+O_b(h)$. Repeat at the next order with multiplier one, and then at every later order. The resulting fractional gaps contradict success.
2. **A miss rules out a mark.** When the unit line exists, a miss $[e']$ of tag $p$ in the stabilized list gives heights $D n+a-2-F(e')$ at clock one in the transfer of order $n$. These exhaust the whole tail of the required progression and are successful. To justify the ordinary continuation, for a sufficiently large fixed $K$ it suffices to protect the launch to time $K n$. Use a power between $b K n$ and $b^2 K n$ and complement both position and clock below it. By [AnyStride, (2)](../comparison/AnyStride.md) the initial deficit increases by $o_b(n)$ at most, and any fall back from above the power starts with deficit $O_b(\log n)$. This excludes a negative output up to that time. For later fresh starts in the signed transfer the entry height is at most $Dn+O_b(1)$. Since the unit line implies $a=a_*$, [ExactAttainment, (4)](../comparison/ExactAttainment.md) excludes reaching the next record from any such entry, taking $K$ large. Hence the clock-one input is ordinary through that record and succeeds by SupportedRecords. Large clock-zero inputs feed large clock-one inputs with the same normalized parameter. Thus $p$ is unmarked. With the unit line each tag has a unique record by ThirdPassage and SupportedRecords. Only tags with a positive lead can remain marked.

## 3. Admissible entrances and the last hold

Use [FiniteBridge](FiniteBridge.md) at coefficient $C$, on an arithmetic progression of heights realizing $Q_0$. Put $P=b^h$, $H=Dh$. With (1), Sections 2 and 4 of WeightedBridge apply at $C$. In fact $U\ge\Delta+2$, $W\ge1$, and we have the following stronger exclusion. For each $1\le j\le N+1$, at coefficient $C+j$ from height at most $WQ+o(P)$ at any clock, a nonnegative portion cannot reach $P$ by clock
$$
                         (\Delta+j)Q+h^3 .                           \tag{8}
$$
Otherwise the weighted bound of WeightedBridge, (4), gives, using $V_r$ for the cumulative mass with weight $r$,
$$
        1\le V_r(W/b)+r^{-U}V_r(U/b)
           =\frac{1-r^W+r^{-U}-1}{1-r^b}<1 .
$$
The finite early table at $C$ needed by the placement also follows from that section.

Consider blocks $j=N+2,N+1,\ldots,0$ of width $P^2$ before the placement, with drift $P-H-C-j$. All these prefixes are available since $N+2<b$. As in WeightedBridge the local position is $(t+1)P-1-w$ and the tentative depth update is
$$
 \begin{cases}
       F(w)+C+j-s(t),&0\le w<P,\\
       w+H+C+j-s(t+1)-s(-1-w),&w<0 .
 \end{cases}
$$
A tentative value at least $P$ holds the clock and loses $P$ in depth. Resets and sign changes enter at size $O_b(h)$, negative magnitudes are at most $H+o_b(h)$, and a negative input on the last clock gives a small arrival in the next block.

For $2\le j\le N+1$ accept the entrance in block $j$ when its offset belongs to
$$
  [0,(\Delta+j+2)Q]\qquad\text{or}\qquad
                    [P-WQ-O_b(h),P+H+o_b(h)].                       \tag{9}
$$
The constant in the right allowance covers (7) and the reset estimates. Such entrances pass to the next acceptable entrance or, from block two, to the terminal table by the last two blocks of WeightedBridge. Here are the details with the new allowances.

* From the left use the pivot $P-(\Delta+j+2)Q$. The depth is above this pivot or one below. The excess comparison has coefficient $C+j+b-(\Delta+j+2)=c+D-1\ge A_1$. From a deficit of one the first update already suffices for a nonnegative excess or a hold. Thus [SpeedB, part 1](../comparison/SpeedB.md) gives a hold at input clock at most $(\Delta+j+2)R<Q$.
* From the right there is no hold by (8), and after any hold there is no second hold by (8). A last hold at or after (8) leaves only $O_b(h)$ positive depth by the delayed estimate at $c$ and the linear bound at the strictly smaller coefficients. More explicitly, from time $(\Delta+j)Q$ the coefficient on removing this prefix is $c$, and any fresh nonnegative portion there after the stated delay has the bound on its own orbit. A small or right arrival follows.
* If there is no hold after $jQ$, remove $jQ$ in time and use the common exit at $C$ and the waiting argument of WeightedBridge, Section 4, on the successive $Q$-cells. The next offset is at most $jQ+H+o_b(h)$. For $j=2$ use instead the delayed comparison of that section after removing $Q$, giving offset at most $Q+3H/2$ and then the prescribed terminal point. The other outcome for a late hold in block two is also exactly the right entrance required in block one.

In the last item for block two, when applying it to an accepted entrance, the only hold before (8) would be before $Q$ by the first two items. No implication from an arbitrary hold between $Q$ and $2Q$ in block two is needed.

Suppose there are two disjoint paths at some drift. At every sufficiently high placement at least one path fails to visit the table. Such a path gives unacceptable entrances all the way from block $N+1$ down to block two. For every $j=N+2,\ldots,3$ there must be a hold after $jQ$, since the common exit otherwise gives an acceptable arrival. In these blocks take the **last** hold and let $p_j$ be the normalized phase of the depth thereafter, so the phase at clock $t$ is $\sigma^t p_j$. Write $i$ for its orbit and put
$$
                 q=j+v_i,\qquad d=b-q\ge W+1 .
$$
If this hold occurs at or after $qQ$, subtract $qQ$ in time on the final nonnegative portion. It starts with height $O_b(h)$ at coefficient $c_i$ and (7) gives an acceptable arrival in block $j-1$. Indeed the right allowance covers $Q+O_b(h)$ in depth, and the left one covers $qQ+h^4$ in offset. The same conclusion holds after a sign change at a later clock. Consequently
$$
      jQ<t_{\rm last}<qQ,\qquad v_i>0,\qquad
                 w(t)\ge0\quad(qQ\le t\le P) .                     \tag{10}
$$
Except in the initial block $N+2$ there is just one hold. A second one by $qQ$ is forbidden by (8). There is no need for an upper estimate on the coefficient $C+N+2$ at the initial entrance.

## 4. Reading more than one phase per block

On the portion in (10) use clock $t$ starting at $qQ$, and put $X(t)=w(qQ+t)$. The coefficient is $c_i$ through time $dQ$. A failed path must stay below $dQ$ in depth. Indeed after a hit of $dQ$ every subsequent deficit below it starts at $O_b(h)$ and stays $O_b(h)$ by complementation below $dQ$ and AnyStride. This gives the left entrance in (9). Here $dQ$ is a simple multiple and the reverse rule on the last spatial strip of length $Q$ has fixed coefficient $-c_i$.

For each $0\le k<W$ put
$$
              z_k=X(kQ)-kQ,\qquad
              \pi_{j,k}=\sigma^{(q+k)Q}p_j .                       \tag{11}
$$
On the nonnegative excess over $kQ$ from that clock, removing the two prefixes gives exactly (2) with parameter $\pi_{j,k}$, up to the first loss of sign or the prescribed endpoint. Indeed the prefixes add on all inputs below $dQ$ in both coordinates.

If $z_k\le Q/b^2$ use (7) on the last nonnegative portion of this excess, with $d-k\ge2$. The entry is within the allowance or is a fresh crossing of size $O_b(h)$. If the excess ends negative, the small conclusion is immediate. Otherwise the terminal depth is at most $(k+1)Q+O_b(h)$ or at least $dQ-h^4$, either of which gives (9). The same proof rules out any later sign loss of the excess. A successful ordinary launch from $z_k$ would give the high conclusion by Section 2, part 1.

If $z_k\ge v_iQ$, the higher spatial pivot $(k+v_i)Q$ at clock $kQ$ gives coefficient $C$ instead. The case $k+v_i\ge d$ is excluded already. In the other case the common exit gives attainment of $dQ$ by the deadline, again using successive aligned cells of length $Q$. For clarity, negative excesses of small magnitude after subtracting a positive pivot use the signed digit $D(h-1)-1-s(-1-z)$ added to $C-s(t)$ on the first local cell. Thus a short sign loss at the start gives a large positive entry by clock $I$ in the common test. A waiting deficit at each further pivot is at most $D(h-1)+o_b(h)$, by the reverse argument in WeightedBridge. The first two local inputs repair it or leave a large positive entry at clock two. The prefixes add through the proposed first attainment. This proves the upper bound in (4).

It follows that every $\pi_{j,k}$ in (11) supplies the stated unsuccessful input. In chronological order the phases after the last holds obey $p_{j-1}=\sigma^{P+1}p_j$ by the single hold in the following block. Thus $\sigma^{jQ}p_j$ advances by $\sigma^{1+DQ}$, and (11) gives exactly (3). The parameters of the first row can be fixed on a subsequence since the label is finite. The lower bound in (4) tends to infinity, so these phases really are marked. This proves the theorem. $\square$

The [checks](verify_launch_rectangles.py) test the weight and digit identities, both bounds in (5), the signed pivot and the exact progression supplied by a miss. They do not decide the exceptional phase sets.
