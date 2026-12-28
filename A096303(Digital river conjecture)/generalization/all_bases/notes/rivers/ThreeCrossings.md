# One and three crossings on a signed clock at speed $b$

Use [PositiveWraps](PositiveWraps.md) with $b$ sufficiently large, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$ and a minimal rotation orbit $\mathcal P$ of size $u$ on a nonzero stable cycle of length $\ell\ge b^{3/4}$. Let $g$ be the first exact speed-$b$ coefficient there. We use $g/b,\Xi\to1/2$ and $a_0/b\ge-0.084$ eventually by the estimates in [FastPhases](FastPhases.md).

Keep $M=b^h$, $Q=M/b$, $H=Dh$, $Y=kM$ and use only the flag $\xi=1$:
$$
   w'=\begin{cases}
      F(w)+A-s(t),&0\le w<Y,\\
      F(w-Y)+A+L-s(t),&w\ge Y ,
   \end{cases}
   \quad
      0.008M\le L\le0.009M,\qquad L\equiv2k\bmod D.                 \tag{1}
$$
Each block has clocks $0\le t<M$, and we use the same $k,L$ on the list. Start from $0.006M\le w\le Y+2H$ in the chosen orbit. Here we require the following **specific** coefficients in descending order:
$$
                   A=g+b-k+j,\qquad
                       \lfloor0.005 b\rfloor\ge j\ge0.             \tag{2}
$$
Writing $q=A-g$, we now have $k+q=b+j$. In particular the strict room $k+q<0.93b$ in PositiveWraps is no longer available.

**Theorem (hand proof candidate).** Outside a set of heights $h$ of upper natural density $O(1/b)$, uniformly in $k,L$ on this orbit at all sufficiently large $h$, the following holds.

* For $0.84b\le k\le0.85b$, the last block starts between $0.007M$ and $0.012M$. The positions agree by phase before the first hit of $Y$ there. That hit has output clock in $[(k-3)Q,kQ+1]$.
* For $0.30b\le k\le0.31b$, the last block has three hits of $Y$ and its output is in $[4M,b^{1-1/50}M]$.

A hit is an output at least $Y$ from below, or an input already there at clock zero. The next update is the wrap. Each step advances time. For the first assertion, agreement before the first hit also applies to **different** $L$ when the phase at the beginning of the last block is fixed. We use this inside [FastTransfer](FastTransfer.md).

## 1. Clock estimates up to the required number of hits

Use $d=1,3$ in the respective ranges of $k$. Put $\nu=0.81,0.88$ respectively, calling a hit at or after $\nu M$ late. As in PositiveWraps, all inputs stay positive, every wrap gives a value in $[0.0075M,0.0095M]$ and ordinary portions can lose only $o_h(M)$ by retention. A late hit leaves a small output, meaning at most $0.01 bM$, if the wrap fits. It cannot be followed by any further hit in the same block.

Here are the bounds for the last assertion. For $d=1$ we have $0.64b\le A\le0.68b$. On an excess over $\lceil0.010 b\rceil Q$ after the wrap remove $\lfloor0.81 b\rfloor Q$ from time. The adjusted upper coefficient is at most $-0.12b+2<a_0$, so the output is in $[0.007M,0.012M]$ by [GrowthEquivalence](../comparison/GrowthEquivalence.md) and retention. For $d=3$ we have $1.18b\le A\le1.22b$. Use pivot $M$ and clock shift $\lfloor0.88 b\rfloor Q$. The upper coefficient is at most $0.34b+2$. The one-period estimate in PositiveWraps, Section 1, gives the upper bound $b^{1-1/50}M$ on the remaining positions, just as there.

We detail the timing. Number the hits from one, with output clocks $T_i$ and initial value $v$.

1. The first hit occurs by $kQ+1$ by [FastBracket](../comparison/FastBracket.md). For $d=3$ the second and third occur by $2kQ+3Q$ and $3kQ+6Q$. Indeed round the clock after a wrap up to a multiple $tQ$ of $Q$. If another hit has not yet occurred, remove this time prefix. For these two steps $t\le 2k+5$, so $A-t\ge0.55 b$ eventually. FastBracket through $kQ$ further clocks, plus the single step for a bounded miss, proves the indicated bounds. The coefficient is above $g$ by a fixed fraction of $b$, and the target fits in the time left.
2. Any two consecutive hits are separated by at least $(k-3)Q$. To see this let $pQ$ be the multiple at or below the earlier hit. Remove it in time and $M$ in position on the final portion after the wrap above that pivot. The fresh entry is polynomial. When $A-p+1$ is below the open range of [SignedFront](../comparison/SignedFront.md), we can still use its upper bound by **raising** the coefficient as follows. Keep the actual coefficient $a=A-p+1$ if $a\ge0.60 b$. Otherwise translate the position *down* by an integer $\delta=\lceil0.60b\rceil-a$ on the last nonnegative portion after this translation. By $s(y+\delta)\le s(y)+\delta$ the new upper coefficient is $a+\delta$, the phase congruence is preserved and the new entry is polynomial. The new target is lower by $O_b(1)$. Thus the upper estimate is always available, since $a\le1.22b+1$. On successive time cells of length $Q$ and position cells of length $M$ it bounds the peak by one further cell plus $O_b(h)$ from polynomial entries, as in FastWraps, Section 2. Through clock $(p+k-2)Q$ this excludes a gain of $(k-1)M-O_b(1)$ on the excess. If the proposed comparison crosses the end of the block, use only the time available, including a last partial cell. This proves the separation.
3. If $v\ge(k-\lfloor0.02b\rfloor)M$, the first hit is by $\lfloor0.02b\rfloor Q+1$. Remove this position pivot, unless the input is already a hit. The coefficient is above $g+2$ and below $2b$ and FastBracket applies, with the signed order $h$ below the pivot. Starting from this earlier bound, the same rounding as in part 1 gives a hit numbered $d+1$ by $(d k+\lfloor0.02b\rfloor+3d)Q+1<M-1$. At each new launch the removed time prefix costs at most $(d-1)k+\lfloor0.02b\rfloor+3d$, so in the third restart for $d=3$ the new coefficient is at least $0.53b$ for sufficiently large bases. The last hit is late by part 2. Hence a large enough input of this kind has a small output.
4. If $v<(k-\lfloor0.02b\rfloor)M$, the first hit satisfies
$$
                   T_1/Q=k-v/M+O(1).
$$
   For the upper time bound subtract $\lfloor v/M\rfloor M$ in position and use FastBracket as in part 3. For a lower bound take the pivot $\lceil v/M\rceil M$. On an excess from the pivot or a crossing the coefficient is $A+\lceil v/M\rceil$. It is in the interior of SignedFront, since it is between $0.64b$ and $g+b-0.015b+1$ and $g/b=\Xi+o_b(1)$. As in part 2 apply its upper cap through the successive $Q$-cells. This proves the estimate including the case when $v/M$ is integral. Combined with parts 1 and 2 and the same rounding after wraps this yields
$$
                         T_d/Q=d k-v/M+O(1).                       \tag{3}
$$
   The constants in these errors are absolute.

Thus a small input gives exactly $d$ hits, of which the last is late, with room for its wrap. Every later input is small. For $d=1$ on a subsequent block use [PrefixCapture, Section 1](../comparison/PrefixCapture.md) from $[0.007M,0.012M]$ at spatial prefix zero, just as in PositiveWraps, Section 2. Its margins hold at $0.64b\le A\le0.68b$. This gives agreement before approaching $Y$, independent of $L$. The clock lower bound in the theorem follows by removing $M$ in position and using the cap for $(k-1)M$ from polynomial entry, and the upper one by FastBracket.

For $d=3$ the last hit from a small input occurs by $3kQ+6Q$. To obtain the lower bound $4M$ after the last wrap use the five aligned clocks
$$
                     \lfloor (0.94+0.01 i)b\rfloor Q,
                                 \qquad i=0,\ldots,4 .
$$
Remove $iM$ in position as in PositiveWraps, Section 2. The coefficients are in $[0.19b,0.30b]$ and the recovery and [Interpolation, (3)](../comparison/Interpolation.md) require less than $0.005M$ for each successive target. The five attainments and retention give the asserted lower bound.

## 2. The exceptional crossing

Suppose there is no small input before the final block. As in PositiveWraps, omit a bounded number of terminal indices. On the remaining $\gg b$ blocks, consecutive inputs are above $0.01 bM$ and below $(k-\lfloor0.02b\rfloor)M$. A late hit is impossible because even a hit on the final output would give a small input two blocks later by part 3. A hit numbered $d+1$ would be late. Thus there are exactly $d$ hits and (3) applies.

We claim
$$
                         (q-2)Q<T_d<qQ .                           \tag{4}
$$
From one of the retained blocks the endpoint lies between the same two bounds on the inputs. A wrap at or after $qQ$ would give the small or continuing alternative at $g$ after removing $qQ$ in time on the post-wrap portion. Indeed its entry (after the wrap) fits the first allowance $M/20$ in [FastPulse, (4)](FastPulse.md). The continuing endpoint would be $(b-q)M+O_b(h)=(k-j)M+O_b(h)$, too large since $j\le0.005b$. This proves the upper bound.

Just as in FastWraps, $g$ must have a hit in its stabilized list. Otherwise consider the positive input at $qQ$ after the wrap. An input up to $M/20$ is covered by the same dichotomy. A larger one gives a successful ordinary path on a miss tag. From the endpoint below $(k-\lfloor0.02b\rfloor)M$ the possible further gain in the remaining $qQ$ clocks is at most $(q+o_b(b))M$ by TightSpeed. Thus it cannot reach $bM-M$ at time $M$ on the shifted clock, contradicting [FastRecords](../comparison/FastRecords.md).

If $T_d\le(q-2)Q$, remove $(q-1)Q$ from time. At $g+1$ use [FastOneUnit](../comparison/FastOneUnit.md) with the **shorter** target $(k-j-1)M$. By its deadline, or one step later, the target has been reached. Retention then contradicts the same upper bound on the endpoint. This proves (4). The shorter target avoids needing $k+q<b$.

## 3. Counting at the last high cut

The argument now gives the loss of PositiveWraps with just a change of the integer at which the duration is centered. By (3)–(4) the input is $(d k-q+O(1))M$ and the next input $w_A$ is in the same range. After removing $(q-1)Q$ from time, use the ordinary trajectory at $g+1$ following the last wrap. It starts no earlier than that origin: if the wrap has already supplied an input there, the shorter target proof applies. Its entry is at most $M/20$. Its horizon is $(b-q+1)Q$. It may be extended to $bQ$ without a sign loss or an attainment of $bM$ by retention and TightSpeed, since its endpoint is at most $(d k-q+O(1))M$ and $d k\le0.93b$.

Test the high cuts at time mesh $Q$, space mesh $M$ as in [PositiveWraps, Section 3](PositiveWraps.md). Since $d k-q\ge0.17b$ and $b-d k\ge0.07b$ for large bases, the actual endpoint is a fixed fraction below the matched position and a fixed fraction above zero. The last cut must be low by retention. In fact the first low $l$ from cut two satisfies
$$
                      l=d k-q+o_b(b).
$$
For the upper bound, the preceding high cut if any gives endpoint at least $(l-2)M-o_h(M)$ by retention. Thus the remaining number of cells is at least $0.06b$. After removing $lQ$ in time and $(l-1)M$ in position the small alternative of FastPulse at $g$ gives the lower bound on $l$. An endpoint below the position pivot gives it directly. The continuing alternative would leave endpoint $(b-q)M+O_b(h)$ and is excluded as above.

In the comparison of the last high records the integer $X_A=q+l-2$ now satisfies
$$
        X_A=d k+o_b(b),\qquad
              (w_A-(l-2)M)/M=d k-X_A+O(1).
$$
The last record leaves a duration of $(b-X_A)Q$. At equal records the two shifted trajectories still agree up to the shorter duration, at coefficient $g$. In [FastWraps, Section 4](FastWraps.md) the time prefix of the remaining part is at least $0.06 b$ here. That is enough for the bound there by grouping eight cells: the upper coefficient is at most $(\Xi-0.04)b$ for large bases since $g/b=\Xi+o_b(1)$ and the positions in the shifted coordinates are $o_b(bM)$. Thus equality of records confines $X_A$ to an interval of bounded absolute length. For each fixed $X_A$, equal tags still require $A-A'$ divisible by $u$. We obtain $\gg u$ distinct terminating records with at least $\lfloor b/100\rfloor$ transitions leading to each. Their components charge $\gg bu$ in the same loss of upper mean at most $4u$ as in PositiveWraps. The loss does not depend on $k$ or $L$. This proves the theorem. $\square$

The [checks](verify_three_crossings.py) test the repeated time shifts, both digit ranges and the terminal margins. We will use the word regular for simultaneous validity of this result and PositiveWraps at the given orbit. The union of their exceptions has upper density $O(1/b)$.
