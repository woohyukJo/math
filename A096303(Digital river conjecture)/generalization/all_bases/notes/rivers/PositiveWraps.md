# Positive inputs after a wrap and two different terminal ranges

We use the large-base setting of [FastWraps](FastWraps.md), with $D=b-1$, $s=s_b$, $F(x)=x+s(x)$ and one minimal orbit $\mathcal P$ of size $u$ on a nonzero stable cycle of length $\ell\ge b^{3/4}$. Put $g$ equal to the first exact speed-$b$ coefficient on this orbit. In particular $g/b,\Xi\to1/2$, $a_0/b\ge-1/6-o_b(1)$ and $\beta=\Xi+\Lambda\in(1/2,2/3]$. Write
$$
                  M=b^h,\qquad Q=M/b,\qquad H=Dh,\qquad Y=kM .
$$
We give a variant of the construction in which the first input after reducing a position above $Y$ is **positive**. One choice of $k$ will merge a whole interval. A different choice will put every path into a range of positions suitable for that merger at a second scale.

Use a fixed integer $L$ and a flag $\xi\in\{0,1\}$:
$$
               0.008M\le L\le0.009M,\qquad L\equiv2k\bmod D .
$$
At each integer coefficient $A$ in a descending list run $M$ steps with $0\le t<M$. The rule is
$$
 \begin{array}{ll}
       w'=F(w)+A-s(t),&0\le w<Y,\\
       w'=F(w-Y)+A+L-s(t),& w\ge Y,\quad\xi=1,\\
       w'=F(w-Y)+A-1+L-s(t-1),& w\ge Y,\quad\xi=0,\ t>0,\\
       w'=F(w-Y)+A+L-H,& w\ge Y,\quad\xi=0,\ t=0 .
 \end{array}                                                       \tag{1}
$$
As in FastWraps each line advances time. Start from $0.006M\le w\le Y+2H$ in the prescribed orbit. The phase $w-t+A-1\bmod D$ doubles, with $p_{A-1}=\sigma^M p_A$ at the successive origins. The last two choices of wrap correspond to a physical clock that held **before** the present run of steps. Its index on a negative depth is displaced by one.

**Theorem (hand proof candidate).** At all sufficiently large heights outside a set of upper natural density $O(1/b)$, both assertions hold simultaneously with all allowed parameters. All thresholds are taken after the fixed base.

* For $0.76b\le k\le0.86b$ use the coefficients from $\lfloor0.54b\rfloor$ down to $\lceil0.52b\rceil$. For fixed $k,L,\xi$ the final position is the same on each initial phase.
* For $0.30b\le k\le0.31b$ take any integer interval of coefficients inside $[0.52b,0.72b]$ with at least $0.009b$ members, again in decreasing order. The output satisfies
$$
                      4M\le w(M)\le b^{1-1/50}M .                   \tag{2}
$$

We call these heights regular in this note. The exception is per orbit. The interval for $L/M$ has absolute width, improving the dependence on $b$ in [ShortHorizons](ShortHorizons.md). This will allow choosing regular heights on two scales.

## 1. One block

A hit denotes an output at least $Y$ from below or an input already there at zero. Its following update is a wrap. A fresh overshoot is at most $H+O_b(1)$ and every wrap output, including at an initial hit, belongs to
$$
                           [0.0075M,0.0095M]                       \tag{3}
$$
for large $h$. All positions stay positive. Indeed between wraps a decrease by any fixed fraction of $M$ is impossible by [AnyStride, (2)](../comparison/AnyStride.md) on the complement below $bM$, with the clock reversed below $M$. The coefficient on the complementary deficit is fixed at each base. Iterate through the bounded number of blocks at this base, applying retention also after the last wrap on each block.

The first hit occurs by $kQ+1$: apply [FastBracket](../comparison/FastBracket.md) to target $kM$, repairing a bounded miss by the next step. In the two ranges of $k$ respectively put
$$
                              \nu=0.73,\quad 0.28 .
$$
From an input $w\le0.01 bM$ no hit occurs before $\nu M$ by [TightSpeed, (1)](../comparison/TightSpeed.md) at position scale $bM$. The gain by that clock is at most $(\nu+o_b(1))bM$. A second hit also requires at least $\nu M$ steps after the first, using (3) and the same bound on a shorter interval.

Call a hit at or after $\nu M$ late. Consider its wrap when there is time to perform it. Remove $\lfloor\nu b\rfloor Q$ in time on the ordinary part after the wrap.

For the larger $k$, use the position pivot $\lceil0.010 b\rceil Q$. The wrap is below this pivot. The coefficient on its nonnegative excess is at most
$$
              A-\lfloor0.73 b\rfloor+\lceil0.010 b\rceil
                     \le-0.18b+2<a_0 .
$$
Use subadditivity in position, the actual adjusted phase and [GrowthEquivalence](../comparison/GrowthEquivalence.md) from each fresh crossing of height $O_b(h)$. Thus there is no further hit. After the wrap through the end we have
$$
                           0.007M\le w\le0.012M .                   \tag{4}
$$

For the smaller $k$, use pivot $M$ instead. On every excess above it the coefficient is at most $0.44 b+2$. Its peak through the remaining time is less than $b^{-1/40}bM$ for large bases. Here we apply the **one-period upper estimate** in [PassageExponent, Section 1](../comparison/PassageExponent.md) at spatial power $bM$, so the time period has length $M$. For clarity, at starting fraction zero the exponent $\gamma$ there is at least $0.07$ for large $b$, since $\Xi\to1/2$ and $\beta\le2/3$. Use $\delta=0.02$ and a fixed sufficiently small test distance in that proof. The total gain in units of $bM$ up to this distance is at most
$$
             O((\log b)^{60}/b)+O(b^{-\gamma+0.01})+o_h(1).
$$
The estimate allows arbitrary entry time and an upper inequality from a polynomial floor, as used here. It precludes the first attainment of the test distance. Adding the pivot gives the upper bound in (2). Thus in this case too a late hit has no further hit in the block.

In particular a small input $w\le0.01 bM$ gives a small output in either range, with exactly one hit and its wrap. There is room since $kQ+1<M-1$. An input already at least $Y$ gives a small output as well: after its wrap at zero use FastBracket from clock one with (3). The next hit is late and has its wrap before the end.

## 2. The two consequences of a small input

For the larger $k$, after a small input all later blocks begin in (4). In any one such later block all these inputs at a given phase meet. Apply [PrefixCapture, Section 1](../comparison/PrefixCapture.md) with spatial cell $M$, time cell $Q$, coefficient $A$ and **spatial prefix zero**. To check this variant, use its margin $\epsilon=0.001$, so the range (4) lies in $[2\epsilon M,(1+\Xi-A/b-2\epsilon)M]$. The coefficient lies in the required open range and exceeds the least high phase by more than $b^{9/10}+1$. Positivity in the first cell follows from retention since the initial height is at least $0.007M$ and (3) also stays away from zero. The argument there starts with this positivity and uses the signed digits only at the subsequent internal pivots $jM$, $1\le j\le\lceil\sqrt b\rceil$. In each cell the prefixes there add exactly. There is no wrap before the common hit: even the global gain in these $\lceil\sqrt b\rceil Q$ clocks is $o_b(bM)$ by TightSpeed up to any first wrap. The successive caps and the final common early hit of PrefixCapture therefore apply.

For the smaller $k$ we verify the lower bound of (2) on a block with a small input. By clock $kQ+2$ the late hit and wrap have occurred. No more wraps intervene and retention gives $w\ge0.007M$. For $j=0,\ldots,4$ put
$$
           t_j=\lfloor(0.33+0.02j)b\rfloor Q .
$$
Inductively attain $(j+1)M$ by $t_j+0.01 M$. At $t_0$ the height is positive. At $t_j$ for $j\ge1$ any deficit below the previously attained $jM$ is at most $H+o_h(H)$. Indeed a fall enters at depth at most $H+O_b(1)$, and on the deficit $jM-1-w$ the reverse coefficient is $1-j-A$ by complementation below $M$ in time. Use AnyStride, verifying the deficit range $<M$ by first crossing.

Remove $t_j$ in time and $jM$ in position. The new coefficient is $A+j-t_j/Q$, in $[0.10b,0.41b]$ for large bases. Below the pivot the signed order is $h$. Thus any initial deficit is recovered within two steps by the large negative-side increment $H-O_b(\log h)$ at bounded clocks. Unless the target is already attained, apply [Interpolation, (3)](../comparison/Interpolation.md) from the nonnegative local position at clock zero, one or two. Use $\epsilon=\eta=0.001$ there. The coefficient lies between the prescribed endpoints by $\Lambda>0$ on long cycles and $\Xi\to1/2$. The clock bound is at most $(\epsilon b/20+1)Q<0.01M$. This proves the induction. Retention after the fifth target proves (2).

## 3. A common exceptional set

It remains to show that every trajectory has a small input before the last block. We give the details that allow changing the width and the sign of the reset in FastWraps. Suppose a path has no such input. Discard a fixed number of terminal indices so that the next two inputs are also required to be large. At the remaining $\gg b$ indices there is exactly one hit, strictly before $\nu M$. Indeed an input at least $Y$ gives a small output. A late hit gives a small output, or leaves the wrap to the next block if the hit occurs at the last output. The latter also forces a small input within two blocks. Every second hit would be late.

With $q=A-g$ we have, simultaneously in the two cases,
$$
            q\ge0.01b,\qquad k-q\ge0.06b,\qquad k+q<0.93b .
$$
Exactly the proof of [FastWraps, Section 2](FastWraps.md) now gives
$$
        (q-2)Q<T_A<qQ,\qquad k-q-1<v_A/M<k-q+4                     \tag{5}
$$
for the hit time and the block input. The needed changes are as follows.

* On removing $qQ$ from time, a wrap output (3) fits the allowance $M/20$ of [FastPulse, (4)](FastPulse.md) at $g$. If $g$ has no hit, the alternative from a larger input at $qQ$ is excluded by the lower bound for a successful speed-$b$ path and TightSpeed on the remaining $qQ$ clocks, using $k+q<0.93b$. Thus there is a hit at $g$.
* An early enough wrap leaves a positive input for [FastOneUnit](../comparison/FastOneUnit.md) at the shifted clock $(q-1)Q$. The target $kM$ fits by $k+q<0.93b$. This gives the lower time bound.
* The two pivots for the bounds on $v_A$ are positive, since $k-q\ge0.06b$. The upper cap needed at $g+k-1$ is inside [SignedFront](../comparison/SignedFront.md) by a fixed margin in both ranges, and $g+k+4<2b$ for FastBracket.

Remove $(q-1)Q$ from time after the wrap. At $g+1$ we now allow entry **up to $M/20$** in the first cell. On a continuing path no nonnegative input can already have occurred after the wrap at that origin, since the second lower test would force another hit. The actual entry (3) is therefore within the new allowance, possibly at a later clock. The endpoint is $v_{A-1}$. A final extension from clock $(b-q+1)Q$ to $bQ$, when needed, is possible by $k+q<0.93b$, TightSpeed and retention.

Here is a precise loss convention for this enlargement. Keep the single-cell polynomial list $\mathcal H$ of FastPulse at exponent $h-1$. Include in its partial map $G$ all regular transitions between consecutive high cuts $i,i+1$ beginning at $i\ge2$ in words with entry at most $M/20$. The first cell still has peak at most $M+Q^{1/4}$ and endpoint at most $M+2b$ by [FastBracket, (5)](../comparison/FastBracket.md). For $i\ge2$ the same cap after prefix removal gives polynomial entry on the last nonnegative excess. Thus every high cut from index two on belongs to the original list. If entry is delayed beyond a cell, that cut is low. The deterministic signed rule (5) of FastPulse after a high cut is unchanged. In particular a low successor cannot also have a high realization, by the same retention argument as there. The map extends the one in FastPulse. Hence the loss
$$
             Z=|\mathcal H|-|\operatorname{im}G^{\lfloor b/100\rfloor}|
$$
still has upper mean at most $4u$. This enlarged map can be fixed using all such words, independently of the list in (1).

The first low cut $l_A$ from index two has $l_A=k-q+o_b(b)$ by [FastWraps, Section 3](FastWraps.md), since $k+q<0.93b$ leaves room for the low-cut comparison at $g$. There are at least $\lfloor b/100\rfloor$ regular transitions available before it. The estimate of Section 4 of that note applies without change: $X_A=q+l_A-2=k+o_b(b)$ leaves time prefix at least $0.12 b$ in units of $Q$ when comparing the ends of two trajectories from an equal record. The same endpoint interval of width $5M$ follows from (5). Consequently the occurrences of one final high record have $X_A$ of diameter at most eight, giving $\gg u$ different terminal records in all. Each costs $\lfloor b/100\rfloor$ in $Z$. Thus every failure implies $Z\gg bu$. This proves the common exceptional density bound. $\square$

## 4. A signed agreement range of absolute relative width

For a regular $h$ and an integer $k$ in the larger range take every $r$ with
$$
            0.008M\le L=Dh+k+kM-Dr\le0.009M .                      \tag{6}
$$
The congruence on $L$ is automatic. The conclusion of [ShortHorizons, Section 1](ShortHorizons.md) is valid with this new range in place of (1) there, for the same $a+Dj\le1.24b$. Indeed its calculation with $w=kM+z$ now gives (1) with $\xi=1$ and $L$ the negative of the earlier displacement. At the chosen initial clock the signed bound there gives
$$
                 w\ge kM-Dr-o_r(r)=L-Dh-k-o_r(r)\ge0.006M ,
$$
and its upper bound $w\le kM+2Dh$ is unchanged. Apply the agreement assertion just proved and continue to the required deadline. In particular the initial window of [MiddleLaunches, (4)](../comparison/MiddleLaunches.md) still works whenever $a<a_0$.

For each sufficiently large regular $h$ the union of (6) over the larger digits is a subset of $[0.75 M,0.88M]$ with at least $10^{-5} M$ integers. Indeed the intervals are disjoint and have length $0.001M/D$, with at least $0.09b$ choices of $k$. The lower bound is absolute even though the first usable height may depend on the base. This quantitative width will be used in [NestedHolds](NestedHolds.md).

[The checks](verify_positive_wraps.py) include the wrap signs and the count in (6). All assertions here concern the indicated auxiliary comparison.
