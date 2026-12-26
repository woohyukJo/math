# The two blocks before the delayed-clock argument

Use the assumptions of [PhaseBridgeDelay](PhaseBridgeDelay.md) for sufficiently large $b$. In particular $A$ is the upper threshold for the full negative cycle and its exact exit hypothesis is assumed. Use the single placement of [PhaseBridge](PhaseBridge.md). Write $P=b^h$, $H=(b-1)h$, $Q=P/b$, $R=Q/b$ and $D=b-1$. The block of index $j$ is
$$
 [Y-(j+1)P^2,Y-jP^2).
$$
For the fixed indices used here the preceding prefix of $Y$ has enough final maximal digits, so the effective drift on block $j$ is $P-H-A-j$. In particular block $0$ is the terminal block.

We use arrivals with shifted phase on the prescribed nonzero cycle, stable modulo $D$. All older starts have the required stability by these arrivals for sufficiently large placements. We allow offsets in $[0,P+H+o(h)]$ at each entry. Indeed an incoming step in the preceding block costs at most its drift plus $2H$. A fixed finite collection of older orbits, for large enough heights, passes through that preceding block since the digit length through $Y$ is $O_b(P)$.

**Results.**

1. In block $2$, all arrivals at offsets in
$$
 [0,3Q+3H/2]\quad\text{or}\quad[P-MQ-o(P),P+H+o(h)] \tag{1}
$$
meet for each fixed positive integer $M$ and sufficiently large $b$ depending on $M$. The first range comes from three successive uses of the speed-$b$ comparison. In fact $3Q$ may be enlarged to $qQ$ for any $3\le q\le b+A+2-\lceil b/2\rceil-8$.
2. On block $3$, **any** arrival is covered unless the **first** repetition has input index strictly between $3Q$ and $3Q+h^3$. In fact this last reduction applies at every fixed index $j\ge3$, with $jQ$ in place of $3Q$, if the next block accepts the corresponding two ranges as specified in Section 4.

This leaves a short interval of possible first repetitions in block $3$. No exclusion of that interval is part of the result.

## 1. Common observations

In a block of index $j$ use local coordinates $(i+1)P-1-w$, starting at clock zero, with the update (3) of PhaseBridgeDelay using $A+j$ in place of $A+1$. A tentative output at least $P$ repeats the current index and resets the depth to the excess. On the negative side $y=-1-w$ obeys $y'=F(y)-A-j-s(P-2-i)$ before the last clock. The same reverse bound gives $y\le H+o(h)$, and an arrival from negative $w$ on the last clock is already small. We may stop there. Otherwise the final offset is $P-1-w_P$.

The following facts hold for any fixed $j\ge1$.

* A repetition at $i\ge jQ+h^3$ gives an offset either at most $H+o(h)$ or in $[P-O_b(h),P+H+o(h)]$. Indeed on $[jQ,(j+1)Q)$ the translated comparison has coefficient $A$ and the reset is late for the $O_b(h)$ floors. On each remaining length-$Q$ interval the coefficient is below $A$. The linear peaks of [FiniteBounds](../common/FiniteBounds.md) apply, exactly as in Section 5 of PhaseBridgeDelay.
* After **any** repetition there is no further repetition before $(j+1)Q$ for sufficiently large $b,h$. The reset and all fresh nonnegative entries are $O_b(h)$. A further hit of $P$ on such a portion is excluded by [PhaseBridgeGrid](PhaseBridgeGrid.md) with the coefficient increment $j$, $M=0$ and $N=j+1$, at the original clock. The same exclusion holds for a first repetition if $w_0\le MQ+o(P)$ with $M$ fixed. This includes negative entries by using each fresh nonnegative portion.

In these uses the threshold on the ordered stable cycle equals $A$ by Section 1 of [PhaseBridgeEntry](PhaseBridgeEntry.md).

## 2. The final clocks of block 2

Suppose there is no repetition on $[Q+R,P)$. The same statement below applies starting from a reset at $Q+R$ itself with no later repetition. On $i=Q+t$, $0\le t<P-Q$, the rule on $w\ge0$ is exactly the comparison at $A+1$ on $t$, since $s(Q+t)=1+s(t)$ in this range. The negative rule is the corresponding signed one through the input before the last clock. The residue $w-t+A$ equals $w-i+A+1\bmod D$.

Apply Sections 3 and 4 of PhaseBridgeDelay to this clock, beginning at $t=R$ with the shift $R$, and using $L=1$. All shift reductions fit before $t=P-Q$ since their times are bounded by $P/(b-1)$ plus $R$. The only change concerns the end of the last fixed shift $S$. Use the aligned target $E=P-Q-S$ on the shifted clock. In (7) of PhaseBridgeDelay the watched multiple $B$ can be any multiple of $S$ from $E$ to below $P$.

* If $B=E$, its order is $\nu_b(S)$, giving $w_P\ge P-Q-O_b(1)$.
* If $B=P-Q$, its order is $h-1$. The actual deficit here is at most $H+o(h)$. Indeed the proof of (7) uses $5D\nu_b(B)/4$ only as a convenient ceiling. For the deficit after a fall the floor is $D\nu_b(B)+|A|+2$ and [AnyStride, (2)](../comparison/AnyStride.md) gives the stated improvement.
* If $P-Q<B<P$, the distance $B-(P-Q)$ is a positive multiple of $b^{\nu_b(B)}$, so (7) gives $w_P\ge P-Q$ for large enough fixed $S$.

Thus in every case the offset in block $1$ is at most $Q+H+o(h)$. This is in the enlarged left interval of PhaseBridgeDelay. An earlier small arrival also suffices.

Consequently it suffices that a first repetition in block $2$, if any, occur at $i\le Q+R$ or $i\ge2Q+h^3$. In the first case Section 1 excludes a further repetition until the late range, where it too gives an admissible arrival. In the second case the late conclusion applies directly.

## 3. Bringing in the left interval of (1)

At an offset at most $3Q+3H/2$ the starting depth satisfies
$$
 w_0\ge P-3Q-1-3H/2 .
$$
For $w<P-3Q$ use deficit $r=P-3Q-1-w$ on the first steps. Since $s(P-3Q-1)=H-3$, it obeys
$$
 r'=F(r)-H+1-A+s(i).
$$
This decreases by $H-O_b(\log h)$ and reaches negative values within two steps. If there is no repetition already, we have reached $P-3Q$ by clock two.

Write $x=w-(P-3Q)$. As long as $0\le x<3Q$ its comparison coefficient is $A+D$ because $s(P-3Q)=D-2$ and the leading digits add without carry. In particular the ordered congruence for this coefficient is the original stable one. The aim is to hit $3Q$ by clock $3R$.

For $a=0,1,2$ consider the portion at $i=aR+t$ with $0\le t<R$. The excess $z=x-aQ$ while $0\le z<Q$ obeys the exact rule at $A+D$ on $t$, since $aQ$ and $aR$ have the same digit sum. From entry at $t=0,1$ or $2$, [SpeedB, part 2](../comparison/SpeedB.md) gives attainment of $Q$ by $R$. An entry already at or above $Q$ needs no comparison.

To justify the next entry let $a=1,2$ and suppose the level $aQ$ has been reached by $aR$ in the preceding portion. Stop at a hit of $3Q$. On a fall below $aQ$ before $aR$, put $u=aR-i$, $v=aQ-1-x$. The deficit starts at most at $D(h-2)+O_b(1)$ by complementation of $i$ below $aR$. While present below the level up to its clock it obeys
$$
 v'=F(v)-D-(A+D)-s(u-1).
$$
The reverse bound gives $v\le H+o(h)<Q$ and validates the formula. These estimates include every fresh fall. In particular $x$ remains nonnegative. If still below $aQ$ at $aR+t$, $t=0,1$, the deficit update is
$$
 v'=F(v)+1-D(h-1)-(A+D)+s(t).
$$
Thus the excess is nonnegative by $t=1$ or the deficit at $t=1$ is $o(h)$ and the excess becomes positive at $t=2$. This proves all three applications of SpeedB.

The resulting first repetition has index at most $3R<Q+R$. For the other interval of (1) the small-start exclusion of Section 1 applies. This proves (1).

### A larger left interval

For $3\le q\le b+A+2-\lceil b/2\rceil-8$ one has $q\le D$ by the bounds on $A$ in PhaseBridgeDelay. Replace the pivot by $P-qQ$. The deficit calculation now uses $s(P-qQ-1)=H-q$ and gives the same $H-O_b(\log h)$ decrease. Thus a nonnegative excess appears by clock two when the initial offset is at most $qQ+3H/2$. The coefficient on this excess is $c=A+2+b-q\ge\lceil b/2\rceil+8$.

Apply [SpeedB, Sections 1 and 2](../comparison/SpeedB.md) with target $qQ$. The barrier argument there gives attainment by clock $qR+1$. For clarity, even if the stated target there is a power, its proof applies to this single-digit multiple. A watched $B<qQ$ has order $k\le h-1$, hence $qQ-B\ge b^k$ and all the high-order recoveries finish before the deadline by the same margin. A surviving deficit $0\le r<8b$ at $qR$ gives $s(qQ-1-r)=q-1+D(h-1)-s(r)$ and $s(qR)=q$, so the next step crosses for large $h$. Since $qR+1<Q$ this again gives an admissible early repetition.

## 4. What remains one block earlier

Take a fixed $j\ge3$. Suppose there is no repetition at indices $jQ,\ldots,P-1$. We also allow a repetition at $jQ$ with none after it, using its reset as the new start. On $i=jQ+t$ the ordinary nonnegative comparison now has coefficient $A$ on $t$, through the remaining $E=P-jQ$ clocks. At $t=0$ a nonnegative input below $E$ uses the exit conclusion at every fixed sufficiently high aligned multiple, including $E$, from [FiniteExit, Section 2](../common/FiniteExit.md). Indeed the assumed exit for all sufficiently large powers supplies its finite test at a sufficiently high fixed power. If the input is negative, or there is a short lower loss, the physical signed formula gives the remaining cases at clock one or two or after the short loss, just as in Section 3 of PhaseBridgeDelay. Thus $w\ge E$ is attained by clock $E$.

On any later fall below $E$ before the end, take the deficit $v=E-1-w$. Its initial magnitude is at most $H+O_b(1)$. While below the level its update is $v'=F(v)-A-s(E-1-t)$, by complementing inside the last $Q$ digits in space and using $s(E-1-t)+s(t)=s(E-1)$ for $0\le t<E$. The identity follows since $E$ is a single digit times $Q$. The reverse estimate keeps the deficit at most $H+o(h)<Q$. Hence the offset delivered to block $j-1$ is at most $jQ+H+o(h)$.

If the first repetition occurred earlier than $jQ$, Section 1 excludes another until the late range. A late repetition gives either a small offset or an offset at least $P-O_b(h)$ by Section 1. It follows that unless the **first** repetition has $jQ<i<jQ+h^3$, the next block receives
$$
 [0,jQ+H+o(h)]\quad\text{or}\quad[P-O_b(h),P+H+o(h)] .
$$
For $j=3$ these are both contained in (1), as claimed. $\square$
