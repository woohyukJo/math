# Successive reductions of the depth at a single drift

Use the notation of [WideLinearRows](WideLinearRows.md), in particular $D=b-1=2^\alpha m$, $s=s_b$, $P=b^h$, $H=Dh$, $Q=P/b$, $R=Q/b$ and $d=P-H-A$. Fix one nonzero doubling label of $x+d\bmod m$. Use $U,\omega=1-U-a_0/b$ on its negative stable lift as in [LinearClasses](LinearClasses.md). Put
$$
                 L=\log b,\qquad \eta=400\,\omega\log L/L,\qquad
                 l=\lceil L\rceil+5 .
$$
Assume $b$ sufficiently large. Take integers $A$ such that
$$
          A\le (2-U-2\eta)b,\qquad A-l\ge\lceil b/2\rceil+10, \tag{1}
$$
and require that every string of $\lfloor b/2\rfloor$ phases on the negative lift contains at least sixteen occurrences in $[D/2,A-l-12)$.

**Theorem.** There is a constant $\epsilon_b>0$ such that for all sufficiently large $h$, simultaneously for all permitted inputs $(i,x)$ on the given label with
$$
 0\le i\le\epsilon_b P,\qquad
         -(2-U-A/b-\eta)P\le x-iP\le\epsilon_b P , \tag{2}
$$
we have, with $N=l(Q+1)$,
$$
        T_d^{\,N-i}(x)=T_d^{\,N-i'}(x')
            \quad\Longleftrightarrow\quad
             2^{-i}(x+d)\equiv2^{-i'}(x'+d)\pmod m . \tag{3}
$$
For long labels $\ell\ge b^{3/4}$, this applies to every integer
$$
             (1/2+2L^{-2})b\le A\le(3/2-3\eta)b
$$
by the interval estimate in [LinearRows, Section 1](LinearRows.md). In particular one can use a positive linear width for all but $O(b\log L/L)$ drift residues modulo $D$ on these labels. At $A=b+C$ the left width in (2) is $(1-o_b(1))\omega P$ on every nonzero label, since $(C-a_0)/b=o(\omega)$ and $\omega\gg L^{-2}$.

Compared with WideLinearRows the coefficient can be higher. The post-repetition trajectory may then have enough time for macroscopic growth in a single smaller cell. Instead of requiring immediate return to a polynomial entry height, we bound the number of smaller cells it can cross. The integer bound decreases under successive repetitions.

## 1. The estimates on a single speed-$b$ cell

Use the physical rule (4) of LinearRows in cells of $Q$ consecutive clocks. In the cell starting at $pQ$, $0\le p<l$, the coefficient is $a=A-p$. This translation is exact, including the negative update on the last input, since $p+1<b$. A tentative hit of $P$ holds the physical clock and resets the depth to the overshoot.

Every cell here has the positive-lead lower hit of WideLinearRows, Section 1, from any nonnegative height below $P$ at a sufficiently early clock, or from a negative depth within the small signed range there. This follows from the lower and phase requirements in (1) and the stated frequency condition. The first cell may begin at a positive clock at most $\epsilon_b P+O_b(1)$. As in LinearRows, take the first step separately at row zero and if needed spend at most $\alpha$ more steps stabilizing the phase. These corrections change the initial bounds on the clock and height by $O_b(1)$ and $O_b(h)$ respectively. All subsequent cells start at clock zero locally. Negative deficits from a sign change are $O_b(h)$ by the reverse argument of WideLinearRows.

We will also use the upper part of [SpeedBRecords](../comparison/SpeedBRecords.md) at any ordered coefficient $a'$ with $b/2\le a'\le(2-U-\eta/2)b$. Its proof works with allowance $\theta=L^{-4}$ instead of $L^{-3}$. Indeed the gap in the exponent of (3) there after the first crossing is at least $\eta/2-3\theta-2/b\ge\eta/3$, since $\omega\gg L^{-2}$. The resulting saving times $\theta$ exceeds $O(b^{-1/12})$ for large $b$, and $a'+1-2D\le-\lceil D/2\rceil-3$. Consequently the cell cap, its propagation and the bounded-lead projection apply. Combining with the lower hit argument also gives the canonical table at each of the actual coefficients $A-p$ and the small signed launch of LinearRows, Section 2. Only the upper estimates are needed at the other $a'$.

In particular a positive portion from height $O_b(h)$ at an arbitrary clock cannot hit $vQ$ by more than $O_b(1)$ clocks before $vR$, for $1\le v\le b$. To see this apply the cap successively in cells of time $R/b^2$ and target width $Q/b^2$ from clock zero through $vR$, allowing a late entry. This places every first hit of $jQ$, $j\le v$, in the last $R/b^2$ clocks before $jR$ if it occurs by that clock. The last two maximal clock digits then give $O_b(h)$ excess at $jR$, exactly as in SpeedBRecords, Section 2. Project the passage through $vQ$ to the cell starting at $(v-1)R$ and use the bounded first-hit pairs at target $Q$. For $v=1$ use those pairs directly.

## 2. From an allowance of $j$ smaller cells to the next allowance

Suppose the initial positive depth in one $Q$-cell is at most $jQ+O_b(h)$, $1\le j<b$, and
$$
                         U+a/b+j/b\le 2-3\eta/4 . \tag{4}
$$
For a negative start the same upper bound is available on every fresh positive entry. Subtract $jQ$ in space on any nonnegative portion above that level before the first hit. The coefficient is $a+j$, and the new spatial target is $(b-j)Q$. Every such portion has entry $O_b(h)$ and the input prefix adds exactly. Section 1 implies that the repetition is no earlier than local clock
$$
                            (b-j)R-O_b(1). \tag{5}
$$
The reset is $O_b(h)$, so if it comes before $(b-j)R$ the remaining depth there is still $O_b(h)$. There can be no second repetition during those boundedly many steps.

Put $T=\lceil L^{16}\rceil$. We claim that the endpoint of the cell has depth bounded above by
$$
                \begin{cases}
                  \lceil j/T\rceil Q+o_h(Q), &j>T,\\
                  L^{-6}Q,&1\le j\le T ,
                \end{cases} \tag{6}
$$
and that no second repetition occurs. Divide the last $jR$ inputs into at most $\lceil j/T\rceil$ groups of at most $T$ consecutive $R$-intervals. A first group may begin before the reset. Starting from the reset or the time in (5) without the error, whichever is later, use only the post-reset path.

For any spatial pivot $rQ$ with $0\le r\le\lceil j/T\rceil$, consider a fresh crossing of this pivot in a group. This includes a group beginning exactly on the pivot, and permits an initial excess $O_b(h)$ at $r=0$. Until the excess reaches $Q$, remove $rQ$ from position and the time prefix at the beginning of the group. Its coefficient is at most
$$
               a+r-(b-j),\qquad U+(a+r-b+j)/b\le1-\eta/2,
$$
by (4) and $1/T+1/b=o(\eta)$. The whole group is within the original clock cell so the clock prefix adds exactly. The phase remains on the same cycle with the new coefficient.

In such a group the excess cannot reach $L^{-6}Q$ from this entry. For a proof use [SpeedEnvelope, Sections 3 and 6](../comparison/SpeedEnvelope.md) in units of $R$ in time and $Q$ in position. Until that level, the next prefix removal adds at most $L^{-6}+O(1/b)$ to the normalized coefficient parameter. The short growth bound per time unit is therefore at most
$$
        2\exp(-\lambda_0\eta/3)+O(L^{60}/b)+o_h(1)
                                     \le L^{-50}+o_h(1),
               \qquad \lambda_0=(L-150\log L)/\omega .
$$
Indeed $\lambda_0\eta/3\sim(400/3)\log L$. The bound also holds for a subcritical coefficient. This is uniform over at most $T$ periods and any partial first or last period. Their total is less than $L^{-6}$ at large $b$ and then large $h$.

For the group numbered $r+1$ use pivot $rQ$. The first group ends below $L^{-6}Q$. If the preceding group ended below $rQ$, any crossing of $rQ$ in this group has just the small entry used above. Hence its endpoint is below $(r+L^{-6})Q$ or no crossing occurs. The same reasoning bounds all intermediate peaks. This proves (6), with its first line valid even without the error, and excludes a second repetition.

## 3. Termination of the reductions

For the first cell use $j=\lceil(2-U-A/b-\eta)b\rceil$, which is between one and $b-1$ for large $b$. This satisfies (4). While $j>T$, use $\lceil j/T\rceil$ next. Condition (4) persists since the new coefficient is smaller and the index does not increase. The number of cells through the first use of $j\le T$ is at most $2+\lceil\log b/\log T\rceil$.

The next cell now starts with depth at most $L^{-6}Q$ or a negative input of size $O_b(h)$. Apply the cap of Section 1 on its $b$ successive intervals of time $R$ and position $Q$, with initial allowance $L^{-4}Q$. The target $P$ can only be reached in the last such interval and within $2L^{-4}R$ clocks of its end by the one-period estimate (7) of [SpeedBCeiling](../comparison/SpeedBCeiling.md). On the remaining inputs remove the first two digits of the local clock, using intervals of length $R/b$. The prefix weight is at least $2D-2bL^{-4}-1$ for large $h$. The coefficient on every nonnegative portion after the repetition is below $-\lceil D/2\rceil-3$, by (1). This gives $O_b(h)$ terminal size on both sides and excludes a second repetition.

There are fewer than $l-1$ cells used so far. Repeat the same last argument from the small entries as many times as needed to reach cell $l$. Use the canonical table there for its first hit. Exactly $l-1$ physical repetitions have occurred previously. Thus a record $(\tau,w)$ on this last cell is read at position $(lQ-\tau)P-1-w$ after $lQ+l-i-\tau$ ordinary steps, counting the step at row zero if needed. The corrected phase and the extra $\tau$ steps give (3) exactly as in WideLinearRows. $\square$

The [finite checks](verify_successive_rows.py) cover the smaller cell counts and their prefix costs. The displayed interval depends on the coefficient. A positive width at many residues does not establish synchronization for every input.
