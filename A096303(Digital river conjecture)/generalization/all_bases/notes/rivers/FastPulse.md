# The last fast period before a delayed repetition

Write $D=b-1$, $s=s_b$, $P=b^h$, $Q=P/b$, $R=Q/b$. Use a nonzero stable doubling cycle divided by $D$, with $\Xi,\Lambda$ as in [UniformHarmonic](../comparison/UniformHarmonic.md), and assume for now that
$$
                            \beta=\Xi+\Lambda\ge\beta_0>0 .
$$
Write $a_0,C,\Delta$ for the full-cycle ordered threshold, raised coefficient and their difference as in [RaisedCoefficient](RaisedCoefficient.md). On a minimal rotation orbit $\mathcal P_r$ of size $u$ let $g=g_r$ be the first exact coefficient for speed $b$ of [FastRecords](../comparison/FastRecords.md). The order of limits is height first at each sufficiently large base. In particular $g/b=\Xi+o(1)$ uniformly and $C/b=-\Lambda+o(1)$.

Consider any integer $a_0\le a\le C+5$, put $J=g-a$, and use the ordinary exact rule
$$
               X'=X+s(X)+a-s(i),\quad X-i+a-1\equiv 2^i p\bmod D,
                          \qquad p\in\mathcal P_r.
$$
Take any $0\le X(0)<P$ with the prescribed phase. A fixed positive integer $M$ is an allowance in units of $Q$. Consider only paths satisfying
$$
    0\le X(i)<P\quad(0\le i\le Q),\qquad X(Q)\ge P-MQ.             \tag{1}
$$

**Theorem.** There is an absolute $\theta>0$ and an integer sequence of nonnegative losses $Z^f_{r,n}$, independent of $a$ and $M$, with upper mean at most $4u$ in $n$ at the given base. Every path in (1) requires
$$
 \begin{gathered}
            JQ+\theta Q < X(0)<(J+1)Q+2b,\qquad
                        Z^f_{r,h-2}\gg b .                         \tag{2}
 \end{gathered}
$$
In fact (2) holds on every nonzero cycle with constants independent of $\beta_0$. Formula (3) below assumes the indicated lower bound on $\beta$. The tag $p$ has no miss at $g$, and that coefficient has at least one hit. For a **fixed** $a$ the number of distinct values of $X(Q)$ in (1) is
$$
                   \boxed{\qquad O_{\beta_0,M}(Z^f_{r,h-2}/b) .\qquad} \tag{3}
$$
In particular the upper mean of this number is $O_{\beta_0,M}(u/b)$. The assertion about the loss in (2) applies even to the union over all $a$ in the indicated range.

This is a count of exact integers in the final interval of width $MQ$. In the application $M=4$. It is important that an undetermined input to this last period, of arbitrary size, is allowed.

## 1. A continuing record at speed $b$ and the alternative below it

Use $T=b^n$, $B=bT$. Both $g$ and $g+1$ satisfy the one-cell upper estimate (5) of [FastBracket](../comparison/FastBracket.md) with initial allowance $\theta B$, $\theta=1/20$. On later cells of time $T$, using the position pivots $jB$, the inherited excess is at most $2b$ and any fresh crossing enters at $O_b(n)$. A positive portion can begin at any clock. For the whole test with $b$ cells the digit prefixes add exactly up to the next target.

At coefficient $g$, for any $3\le d\le b$ the terminal height at $dT$ from entry at most $\theta B$ is either
$$
                \le \rho_b bB,\qquad\text{or}\qquad
            dB+O_b(n)\text{ from a continuing record},               \tag{4}
$$
where $\rho_b\to0$ uniformly with the base. Indeed, if above $B$ at the end, remove $B$ in space and $T$ in time on the last nonnegative excess portion starting at or after $T$. The entry is polynomial by the cap, and the prefixes add exactly while the height stays below $bB$. Apply (4) of FastRecords with $d-1$ cells. A hit of $bB$ at or before the endpoint can only be relevant at $d=b$. For this case stop the translated path on the first hit of its target $(b-1)B$. If it is attained by its clock, the delayed alternative following failure at the first cut in FastRecords cannot account for this hit. The continuing record supplies its bounded lead and specifies the remaining bounded steps. For $d<b$ all steps through $dT$ stay below $bB$ by the cell cap. In (4) we absorbed the cost of one cell into $\rho_b$.

Here are the details of the loss at $g+1$. Let $\mathcal H_n$ consist of the exact records at $B$ by clock $T$ from a nonnegative portion of entry height at most $n^{12}$ at any clock. Keep a first hit pair, or the deficit of an unhit target at the deadline if the height there is at least $\theta B$. In computations with up to $b$ cells, a cut $iT$ is high when $iB$ was hit by that clock or the position at the cut is at least $(i-1+\theta)B$. A cut before entry is low. At $i\ge2$ each high record projects into $\mathcal H_n$ by the cap and the final nonnegative portion above $(i-1)B$. When considering a terminal hit, we only need cuts before that hit, except for its own first-hit pair. No internal target can be reached before its preceding cell.

Let $G_n$ be the partial map of high successors on this list, taking all regular transitions realized between high cuts $i,i+1$ with $2\le i<b$. Use the paths from polynomial entry through $b$ cells, stopped on attaining $bB$ or at the deadline. A high record immediately before a low one cannot have a high successor elsewhere. In fact, relative to that high cut, the update up to the next hit or its clock is
$$
                    z'=z+\sigma_{n+1}(z)+g+1-\sigma_n(t),          \tag{5}
$$
with the signed digits of FastRecords. The lead of a hit is bounded at the fixed base by FiniteSpeedB, using the fixed upper margin as in FastRecords. For a high miss there is a margin of at least $\theta B$ over the preceding position pivot. A loss of that margin is impossible before the next test: the complement below $bB$ has decreasing coefficient $-g-1-D$ and its increase is $o_n(B)$ by [AnyStride](../comparison/AnyStride.md). This also handles the continuation after an early hit. The two prefixes give (5) for either sign throughout this range, including at negative local clocks. Consequently the rule is deterministic.

Put $K_f=\lfloor b/100\rfloor$ and define
$$
                 Z^f_{r,n}=|\mathcal H_n|-|\operatorname{im}G_n^{K_f}|.
$$
Then
$$
               |\mathcal H_{n+1}|
                   \le|\mathcal H_n|-Z^f_{r,n}+4u .                 \tag{6}
$$
Indeed test cuts two through $K_f+2$ in any witness at the larger order. If all are high, the last of these cuts gives an element of the indicated image and determines the continuation. Otherwise, at a low cut $i$ remove time $iT$ and position $(i-1)B$ on the last nonnegative portion above this position. The required terminal height at the larger order is at least $\theta bB$, so that portion is present. Its coefficient becomes $g$ and its entry is at most $\theta B$ by the low condition or a fresh crossing. If a hit of $bB$ were proposed, the successive cell caps from that entry would give peak at most $(b-1)B+o_n(B)$ after restoring the prefix, impossible. For a miss, (4) at $d=b-i$ gives either at most $(i-1)B+\rho_b bB<\theta bB$ or the continuing record at the translated target. Restored to the original coordinates the latter is at position pivot $(b-1)B$ and clock $bT$. Hence even for different $i$ its actual deadline outcome is determined by a single member of the list at $g$. Indeed the hit pair specifies the remaining steps at $g+1$ at their original absolute times. There are at most $4u$ members by FastRecords. This proves (6) and the claimed mean.

## 2. Locating the entry

We have $J/b=\beta+o(1)$ and $J\le0.7b$. Even without the lower bound on $\beta$, we have $J\to\infty$ uniformly. In fact at $a_0$ through $a_0+\lfloor K/2\rfloor$, with $K=\beta b/\log b$, [UniformHarmonic, Sections 1 and 3](../comparison/UniformHarmonic.md) excludes attainment of $P-o_h(P)$ by $Q$ from a fixed floor. As $g$ admits a trajectory of speed $b$, $g>a_0+\lfloor K/2\rfloor$. Now use $\Delta=o(K)$ and $K\to\infty$. If $X(0)\le (J+\theta)Q$, take the final nonnegative portion above $JQ$. Its coefficient is $g$, its entry is at most $\theta Q$, and its endpoint is between $(b-J-M)Q$ and $(b-J)Q$. Apply (4) with $T=R$, $B=Q$, $d=b$. Both alternatives are impossible. The same proof excludes any later crossing from below that begins the final nonnegative portion. Therefore the excess over $JQ$ is nonnegative throughout on every path under consideration.

If the starting tag $p$ has a miss at $g$, the resulting ordinary start $X(0)-JQ>\theta Q$ is successful by FastRecords. But its gap at the time $Q$ from the target $P$ is greater than $JQ$, contradicting the uniform exclusion for successful paths in that note. Thus this tag has no miss, so it has a hit. We may use [FastOneUnit](../comparison/FastOneUnit.md) at $g+1$.

Now suppose $X(0)\ge (J+1)Q+2b$. Remove $(J+1)Q$ in position. The coefficient becomes $g+1$ with signed order $h-1$ below this pivot, up to the first attainment of $P$. The target $(b-J-1)Q$ is forced by its clock $(b-J-1)R$ or missed by a bounded amount. All digit identities hold for the signed part since the last $Q$ places complement at this pivot, and the phase parameter is unchanged. The lower edge is protected by FastOneUnit. In case of a bounded miss the next step forces a hit: the digit sum just below the target grows without bound at fixed base, and the clock at that cut has only a single nonzero digit. This step fits before $Q$ and proves the upper bound in (2).

## 3. A long chain with a late first low cut

Remove $(J+1)Q$ in position on the last nonnegative portion at the end. Write $y$ for the resulting coordinate. Its entry height is at most $2b$ or $O_b(h)$, its coefficient is $g+1$ and
$$
           (b-J-1-M)Q\le y(Q)<(b-J-1)Q .
$$
The upper bound also holds before the deadline. Use the high cuts of Section 1 at $T=R$, $B=Q$ and let $l$ be the first low cut from index two. It exists and $l\le b-J$, since a high cut there would already exceed the upper bound. At this cut use (4) after removing $lR$ and $(l-1)Q$. The continuing outcome would give $(b-1)Q+O_b(h)$, impossible. If the endpoint is below the pivot, the next estimate is immediate. Otherwise the small outcome gives it. Thus
$$
            b-J-M-\rho_b b \ \le\ l\ \le\ b-J .                    \tag{7}
$$
The horizon $b-l$ is at least three. If a witness was not yet present at $lR$, the later crossing into the excess over the pivot gives the same conclusion. In particular $l\ge b/4$ for all large bases. The $l-2$ successive high records before the low cut end at a record with no high successor. As in [QuantitativeImages, Section 2](../comparison/QuantitativeImages.md), in this component take a longest chain leading to that last record. Its first $K_f$ vertices have backward lengths less than $K_f$. Thus each such component costs at least $K_f$ in $Z^f_{r,n}$ with $n=h-2$, proving the loss assertion in (2).

## 4. Only boundedly many cut indices per terminating component

For (3) assume $\beta\ge\beta_0>0$, so $J\ge\beta_0 b/2$. We need more than the $o(b)$ width in (7). Fix a terminating high record and compare two of its uses before first low cuts $l_1\le l_2$. Put the spatial origin at $(l_i-2)Q$ and the time origin at $(l_i-1)R$ for the two uses. In these coordinates the **same** trajectory supplies the two endpoints $w_i$, at clocks
$$
                  t_i=(b-l_i+1)R,\qquad
                  y_i(Q)=(l_i-2)Q+w_i .                            \tag{8}
$$
Indeed the high record specifies the initial time and value even for an early hit, with the two orders of signed clock and position as in (5). The trajectories stay above the spatial origin by the reverse bound and below $(b-J-1)Q$ in the unshifted coordinate. The clock prefixes add on every nonnegative local input up to the earlier deadline. In the coordinates of (8) the coefficient is $g$, so equality through the shorter time follows by determinism. The initial bounded interval at negative local clocks agrees by (5), or by direct subtraction with the last $n$ clock digits complemented.

Both $w_i$ lie in $[0,(2+M+\rho_b b)Q]$ by (7). On the intervening clocks the common trajectory cannot exceed this bound by more than $o_h(Q)$, by the reverse bound to its later endpoint. For clarity this uses the upper chart $P$ and the reversed clock $P-1-t$ in these coordinates, at fixed base, and the elementary bound below $P$ from the spatial translation. Moreover all intervening time prefixes in units of $R$ have weight at least $J$.

Let $n_*=l_2-l_1$ be the number of intervening periods of length $R$. We claim
$$
                          w_1-w_2\le Q+o_b(1)n_*Q .                 \tag{9}
$$
We use a single pivot for a group of periods so the cost of rounding up is shared.

Fix an arbitrary small $\epsilon>0$ and choose an integer $m$ with $1/m<\epsilon$. In a group of $m$ periods take the least multiple of $Q$ above or at the starting value. It costs at most $Q$ in height, and on its excess after a crossing remove the time prefix at the start of the group. The new coefficient is at most $g+o(b)-J$, since the pivot index is at most $3+M+\rho_b b$. The time prefix adds up to the end of the group and the space inequality follows by subadditivity. Each such portion starts in zero excess or at $O_b(h)$, and the cycle condition holds by the matching change in the coefficient. By [SpeedFront](../comparison/SpeedFront.md) in the final paragraph of its proof, there is at most $o_b(Q)$ further gain in this group. Indeed $g/b=\Xi+o(1)$ and $J/b\ge\beta_0/2$. The same argument applies in the last partial group. Choosing $m$ arbitrarily large, then taking the base and height limits, gives (9), or directly $w_1-w_2\le(1+2\epsilon n_*+o_b(1))Q$.

The two allowed terminal depths differ by at most $MQ$. Therefore (8) and the latter bound give $n_*\le M+1+2\epsilon n_*+o_b(1)$. For example at $\epsilon=1/8$ there are at most $2M+5$ indices per terminating component for all sufficiently large bases. At fixed index the terminal record determines the exact endpoint. By (7) and the loss bound the number of components is at most $Z^f_{r,h-2}/K_f$. This proves (3). $\square$

The [checks](verify_fast_pulse.py) include the moving prefixes of the last high records, the timing gap and the loss count. No assertion about the frequency of actual physical resets is inferred from a numerical model.
