# Synchronization with a threshold at a digit times a power

Fix a sufficiently large base $b$, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$. Take a nonzero stable doubling cycle of length $\ell\ge b^{3/4}$ modulo $D$ and one minimal orbit $\mathcal P$ of size $u$ under $\sigma^{b^n}$ for every sufficiently large $n$, where $\sigma$ is doubling. Use $a_0$ for the ordered upper threshold on the full cycle. Write $g$ for the first exact coefficient at speed $b$ on $\mathcal P$ as in [FastRecords](../comparison/FastRecords.md). We reserve $g$ for this coefficient. We use
$$
       \Xi=1/2+o_b(1),\quad g/b=1/2+o_b(1),\quad a_0/b\ge-1/6-o_b(1).
$$
These follow from [GroupSpeed](../comparison/GroupSpeed.md), [PrefixCapture, Section 2](../comparison/PrefixCapture.md), FastRecords and [RaisedCoefficient](RaisedCoefficient.md).

The varying height will be $h$, with
$$
        M=b^h,\quad Q=M/b,\quad H=Dh,\quad
        0.76b\le k\le0.86b,\qquad Y=kM .
$$
Run one block of **$M$ clocks** at each integer coefficient $A$ from $\lfloor0.54b\rfloor$ down to $\lceil0.52b\rceil$. Use a fixed integer $\lambda$ with
$$
            0\le\lambda\le\delta_b M,\qquad \lambda+2k\equiv0\bmod D .
$$
During each block put $0\le t<M$ and set
$$
 w'=\begin{cases}
    w+H-1-s(-1-w)+A-s(t),&-M\le w<0,\\
    F(w)+A-s(t),&0\le w<Y,\\
    F(w-Y)+A-\lambda-s(t),&w\ge Y .
 \end{cases}                                                       \tag{1}
$$
Use the resulting value at the next clock, even on the last line. Carry the output unchanged from one block to the next. The phase $w-t+A-1\bmod D$ doubles, including at the last line by the condition on $\lambda$. At block origins the phases $p_A$ therefore satisfy $p_{A-1}=\sigma^M p_A$. We start on $\mathcal P$.

**Theorem (hand proof candidate).** One can fix $\delta_b>0$ such that, outside a set of heights of upper natural density
$$
                             O(1/b),                               \tag{2}
$$
the following holds simultaneously for all these $k,\lambda$ at all sufficiently large $h$. For each fixed pair of parameters, from the input range
$$
                       -2\delta_b M\le w\le Y+2H
$$
all trajectories with the same initial phase agree by the end of the blocks. More precisely, each visits the unique early hit of $M$ for its deadline phase at clock $Q$ of the final block. This table is that of [SignedFront](../comparison/SignedFront.md) at the final coefficient.

The constant in (2) is absolute, and the estimate is per minimal orbit. The result will be used on the much longer signed clock of [ShortHorizons](ShortHorizons.md). The reason for using a general leading digit $k$ is that a second passage to $Y$ then leaves a subcritical coefficient, although the ordinary part of (1) is initially above the threshold for speed $b$.

## 1. What happens after a hit

A hit is the first output at least $Y$ from below, with the output clock as its time. An initial input at least $Y$ counts as a hit at zero. One more update uses the final line of (1), which we call the wrap. Its positive part is $O_b(h)$ and its negative magnitude is at most $\lambda+H+O_b(1)$. At a fresh crossing from below the overshoot is at most $H+O_b(1)$ by the length of $Y$. The initial overshoot allowance also gives a wrap of the asserted size.

We use two estimates for negative states. Throughout the list their magnitude is less than $M/2$, and after any entrance they return to a nonnegative state within $Q/4$ inputs if that many remain inside a block. After a return and until the next wrap a later negative magnitude is at most $H+o_h(H)$. To verify these estimates use [WideWraps, Section 1](WideWraps.md). On a negative run the deficit $-1-w$ has decreasing clock $M-1-t$ and coefficient $1-A$, so [AnyStride, (2)](../comparison/AnyStride.md) gives the magnitude bounds, also across the fixed number of blocks. For the time estimate choose a fixed large $p$, put $W=b^{h-p}$ and take $\delta_b<b^{-p}/100$. The preceding magnitude bound from each wrap or initial state is then $<W/4$ for large $h$. Inside any $Q/4$ inputs there is an aligned word of length $b^{h-4}$. If the run continues, $W+w$ has ordinary coefficient $Dp-1+A-s(v)$ on that word with $v$ its prefix of at most four digits. For sufficiently large $p$ it must reach $W$ within $2W$ clocks by AnyStride, Section 2. These arguments can be stopped at a first failed bound.

Every block has a hit by $(k+1)Q+1$. For an initial state below $Y$ which is at least $-2H$, apply [FastBracket](../comparison/FastBracket.md) at $A$ with target $kM$. Its bounded miss is repaired at the next clock because the position just below $kM$ has unbounded digit sum while $s(kQ)=k$. For a larger negative magnitude, if there has been no hit by $Q$, remove $Q$ from time and use the same test at $A-1$. The negative part then fits the allowance and all shifted phases belong to $\mathcal P$. The chart below zero is precisely the signed chart of order $h$.

Call a block input small if $w\le0.01 bM$. From a small input no hit occurs before $0.73M$. Indeed its last nonnegative portion before a hit has initial height at most $0.01 bM+O_b(h)$, and [TightSpeed, (1)](../comparison/TightSpeed.md) at position scale $bM$ bounds the possible gain by $(0.73+o_b(1))bM$ through those clocks. This reasoning also shows that **every second or later hit** in a block requires at least $0.73M$ clocks after the preceding hit. In particular there are at most two. The first hit of a small input cannot be followed by another one there.

After a hit at or after $0.73M$, every fresh nonnegative run after its wrap has peak $O_b(h)$ through the end of the block. Remove $\lfloor0.73 b\rfloor Q$ from time, giving a coefficient below $a_0$. Apply [GrowthEquivalence](../comparison/GrowthEquivalence.md) to the $O_b(h)$ entry, on the full cycle. Thus the next input is small provided the wrap fits. A hit at the last output leaves the wrap for the next block, a case treated separately below. For a small initial input the first hit is by $(k+1)Q+1$, so the wrap and return both fit. Its endpoint has absolute size $O_b(h)$ by the two sign bounds. Hence after one small input every later block starts with this sharper bound. In the final block [SignedFront, case 3](../comparison/SignedFront.md) gives the specified early hit since the least high representative divided by $b$ tends to $1/2$.

We spell out the possible boundary hit to avoid using any exclusion of lead zero. If $w=Y+f$ at the start, the wrap at zero gives $O_b(h)$ positive part and the negative allowance above. If there is no further hit by $Q$, the lower test at $A-1$ forces one by $(k+1)Q+1$. This hit is late and therefore leaves a small endpoint. A further hit by $Q$ is excluded by the time lower bound from the wrap. Thus an input already at least $Y$ is followed by a small input as well.

## 2. The narrow time interval of a possible failure

Suppose that the specified final visit fails. At all coefficients except a fixed number at the lower end, consecutive inputs are strictly between $0.01 bM$ and $Y$. In particular there is exactly one hit, strictly before $0.73M$, and the wrap is completed. A second hit would give a small next input or a boundary hit treated in Section 1. The first portion stays positive until this hit, since a fresh crossing from below zero could only give a late hit.

Put $q=A-g$, so $0.01b\le q\le0.05b$ at large bases. We claim that $g$ has a hit on the stabilized list and that the hit time $T_A$ satisfies
$$
                         (q-2)Q<T_A<qQ .                           \tag{3}
$$
If the hit is at or after $qQ$, remove $qQ$ in time on the last nonnegative portion after the wrap. Its coefficient is $g$, its entry is polynomial and the deadline is $(b-q)Q$. By [FastPulse, (4)](FastPulse.md) at scale $M=bQ$ the endpoint is at most $\rho_b bM$ with $\rho_b\to0$, or $(b-q)M+O_b(h)$. Both are excluded.

If $g$ has no hit, consider the value at $qQ$ after the earlier hit. A nonpositive input that needs a fresh crossing, or a value at most $M/20$, gives the same contradiction by FastPulse, (4). A larger input has a miss tag at $g$. By FastRecords, Section 4, the ordinary start obtained on subtracting $qQ$ is successful at speed $b$. Continue it to local time $M$. From the actual endpoint below $Y$ at $(b-q)Q$, TightSpeed bounds the remaining gain by $(q/b+o_b(1))bM$. Even $bM-M$ is out of reach, in contradiction with the uniform bound for successful paths in FastRecords. This also justifies applying TightSpeed up to the end by first crossing.

There is therefore a hit at $g$, so [FastOneUnit](../comparison/FastOneUnit.md) is available. If $T_A\le(q-2)Q$, the state at $(q-1)Q$ is at least $-2H$ by the return estimate. The shifted signed test at $g+1$ forces a second hit by $(q-1+k)Q+1<M$. This proves (3).

It follows that the input $v_A$ at this block satisfies
$$
                      k-q-1<v_A/M<k-q+4 .                         \tag{4}
$$
For the upper inequality subtract $(k-q+4)M$ from position if it starts at or above this pivot. The new coefficient is $g+k+4$ before the hit and the target $(q-4)M$ is attained by $(q-4)Q+1$ by FastBracket. The negative part uses signed order $h$ at this pivot. This contradicts (3). For the lower inequality take the pivot $(k-q-1)M$. From below it, or from the pivot itself, each nonnegative excess enters at polynomial height. The coefficient $g+k-1$ belongs to the interior of the range in SignedFront. Its upper cell estimate at time length $Q$, position length $M$, gives at most one cell of progress plus $O_b(h)$ from polynomial entries. Apply it successively for $q$ cells with equal digit prefixes in the local time and position. The inherited excess at a matched cut is $O_b(h)$, and each later crossing from below enters at that size. Thus no hit of $(q+1)M$ is possible by $qQ$ in these coordinates. This proves (4).

## 3. The last high record

Take all consecutive $A$ for which Section 2 applies both at $A$ and at $A-1$. We get $\gg b$ occurrences. Set $d=b-q+1$. After removing $(q-1)Q$ from the time, the final nonnegative portion after the wrap now has coefficient $g+1$, horizon $dQ$ and entry of size $O_b(h)$. Indeed if a state in $[0,Y)$ is already present after the wrap at that shifted origin, FastOneUnit forces a second hit. Otherwise the entry is from the wrap or from a negative value. Call its endpoint $w_A=v_{A-1}$. By (4) we have
$$
                k-q<w_A/M<k-q+5,\qquad w_A<Y .                    \tag{5}
$$

Use the high records, partial function $G$ and loss $Z^f$ of FastPulse, Section 1, at exponent $h-1$. The tests at clock $iQ$ relative to the shifted origin use position $iM$. A high cut requires a first hit by the cut or current height at least $(i-1+1/20)M$. Test from index two. Let $l_A$ be the first low cut, counting a cut before entry as low. It occurs at the latest at $k+1<d$ since the path stays below $Y$. The required initial portion can be extended to $bQ$: the remaining time after $dQ$ is at most $0.05 M$, so TightSpeed excludes attaining $bM$ from the endpoint in (5), and the reverse bound on the complement below $bM$ excludes any fixed fractional drop. Thus the full-word convention for $G$ applies.

As in [FastPulse, Section 3](FastPulse.md), we have
$$
               l_A=k-q+o_b(b),\qquad
               w_A-(l_A-2)M\in[0,(1+\rho_b b)M] .                 \tag{6}
$$
Indeed from a low cut remove $l_A Q$ in time and $(l_A-1)M$ in space on the final nonnegative excess. Its coefficient is $g$ and its entry is at most $M/20$ or polynomial. The remaining horizon is at least three cells. FastPulse, (4), gives a small excess or endpoint $(d-1)M+O_b(h)$, the latter impossible. An endpoint below the prefix already satisfies the upper bound. Hence $l_A\ge k-q+1-\rho_b b$, proving there is a preceding high record. Its height at the cut is at least $(l_A-2+1/20)M$ or $(l_A-1)M-O_b(h)$ after a hit. Retention of this height up to $o_h(M)$ follows by complementation below $bM$ and AnyStride. Together with (5) this gives the other bounds in (6).

The record at cut $l_A-1$ has no high successor. In the component ending at this record there is a chain of length $\gg b$ by (6), so at least $\lfloor b/100\rfloor$ vertices are missing from the image of $G^{\lfloor b/100\rfloor}$ by the longest-chain argument of FastPulse. Distinct last high records give disjoint such components. We next prove that there must be $\gg u$ different last high records.

## 4. A common record fixes the remaining duration up to bounded error

Put
$$
               X_A=q+l_A-2,\qquad U_A=w_A-(l_A-2)M .
$$
In the full clock of (1) the last high record has deadline $X_A Q$. Its tag is $\sigma^{X_A Q}p_A$. By (5) and (6)
$$
            k-X_A<U_A/M<k-X_A+5,\qquad X_A=k+o_b(b).               \tag{7}
$$
From that deadline use time origin $X_A Q$ and position origin $(l_A-2)M$. The coefficient is
$$
                       A+(l_A-2)-X_A=g .
$$
Equal last high records give identical trajectories through the smaller of the two remaining durations $(b-X_A)Q$. To check this, an early hit of the recorded pivot gives identical relative states at the deadline by the signed transfer formula (5) of FastPulse. A miss gives the relative state immediately. The height stays strictly above the new origin by retention from the last high cut. The position prefixes then add exactly since all original positions are below $kM$, and the time prefixes add up to the last input of the block. Thus the trajectory at coefficient $g$ gives $U_A$ at its stated duration.

For two equal records let $n_*$ be the difference of their durations in units of $Q$, taken nonnegative. From (7) the later value exceeds the earlier by at least $(n_*-5)M$. The increase on that part is at most
$$
                           (1+n_*/4)M .                            \tag{8}
$$
Here is the estimate. The values throughout this part are at most $(1+\rho_b b)M+o_h(M)$ by (6) and retention up to the later endpoint. The time prefix in units of $Q$ is at least $0.12b$ by (7). Divide this part into groups of at most eight cells. In each group round the initial position up to a multiple of $M$. After crossing this pivot, remove it in space and the aligned prefix at the beginning of the group in time. The upper coefficient on the excess is at most $g+2+\rho_b b+o_h(1)-0.12b$, with the actual coefficient in the phase formula. It is below $(\Xi-0.1)b$ for sufficiently large bases. From the zero or $O_b(h)$ entry [SpeedFront, end of Section 5](../comparison/SpeedFront.md) excludes gain of any fixed positive fraction of $M$ in eight cells. Thus one full group costs at most $M+o_b(M)$ and any partial group has the same bound. When $n_*>0$, $\lceil n_*/8\rceil\le1+(n_*-1)/8$ gives (8) after taking the base large. Zero difference needs no estimate.

Consequently $n_*\le8$. For all occurrences of a fixed record the integers $X_A$ lie in an interval of length eight. At a fixed $X_A$, equality of the tags requires
$$
                           (A-A')M\equiv0\bmod\ell .
$$
As $\sigma^M$ has order $u$ on the orbit, there are at most $1+b/u$ such occurrences there. This gives at least a constant times $u$ distinct last high records, since $u\le b$.

It follows at **each** failing height that $Z^f_{\mathcal P,h-1}\gg bu$. Its upper mean is at most $4u$ by [FastPulse, (6)](FastPulse.md). This proves (2). All constants used for the charge are independent of $k,\lambda$, and the loss sequence does not involve these parameters. Thus a single failing choice suffices to charge a height. $\square$

[The checks](verify_fast_wraps.py) include the phase change at the wrap, the two time shifts, the final coordinate change, the count with a variable duration and the arithmetic of the longer signed clock. They do not test an asymptotic base cutoff.
