# Ending the comparison at the first large carry

In [MovableClock](MovableClock.md) one can now stop the estimates on the original scale. Neither a signed starting calculation nor a descent on the size of its parameter is necessary. The arithmetic estimates on the increasing clock remain.

## 1. A direct ending

Use the notation and hypotheses of MovableClock, Sections 1–5, with the additional inequality
$$
 C=2D-2q+1-c-\delta\ge0 .
$$
Take any sufficiently large integer $h$ and put $P=b^h$. There is no restriction on the digits of $h$. Use the same $G,J,Y$ and the same residue $d\equiv G+1\bmod D$. Here $J\asymp_b P$ with the other data fixed.

**Proposition.** The starts with the given label up to the initial cutoff are covered by the $|A|$ representatives of MovableClock. In its alternating case the pairs still meet with exactly one extra step on the first member.

**Proof.** The proof through Section 5 uses only that $h$ is large. It brings every start to small signed coordinates in the retained phase set. On the subsequent long intervals, all coefficients are at most $c-1$. Thus the bounds on the two charts keep the negative magnitude polynomial in $h$ and the positive part at most $K+o(h)$, with $K=Dh+q-1$. There is no repetition or skip. At an interval change a negative coordinate in the final assigned row is advanced once using the old interval, as in Section 6 of MovableClock.

For the last interval, at remaining step count $t$ the update is
$$
 y'=\begin{cases}
 F(y)+C-\rho(t-1),&y\ge0,\\
 y+K+C-s(-1-y)-\rho(t),&y<0 ,
 \end{cases}
 \qquad \rho(t)=s_b(qt).
$$
Use only a final polynomial number of steps, taking their number larger than $h$ times the polynomial bound on the negative magnitude. Both clock costs and the digit sums of the negative magnitudes are $O_b(\log h)$ on these steps, with constants allowed to depend on the fixed tests. A negative coordinate gains at least $Dh-O_b(\log h)$, so an old negative run must end. Any new negative entry has magnitude $O_b(\log h)$ and returns immediately. At $t=1$ a nonnegative input gives $F(y)+C\ge0$. This proves that the actual positions at the terminal boundary are
$$
 Y+y,\qquad 0\le y\le K+o(h),\qquad y+d\bmod m\in A .
$$
For the residue use $s_b(Y)+e=d$ and the phase rotation at the end of the long interval. In particular we may cover all these offsets by $[0,2Dh]$, uniformly over the choice of $d$.

Since $2Dh<J^{1/16384}$ for large $h$, choose $d$ by [PowerDrift](../rivers/PowerDrift.md). It merges each residue modulo $m$ in this whole interval at one time at most $2J^{1/4096}$. The new suffix at $Y$ has width at least $P^2$ and within it $T_e(Y+x)=Y+T_d(x)$. The required displacement fits, since
$$
 2Dh+2J^{1/4096}(2J+2Dh)=o(P^2).
$$
This estimate is valid by first crossing, using the digit bound below $P^2$. Thus there are at most $|A|$ meeting classes on the initial range. Its cutoff tends to infinity, giving the same bound for all starts.

For the alternating representatives use Section 7 of MovableClock. At the start of the interval of coefficient $c$, an offset with shifted residue in $B$ repeats a row exactly once and the paired offset with doubled residue in $A$ does not repeat. Their terminal offsets belong to the displayed interval and are congruent modulo $m$. The last common step count preserves the one-step difference. For the single-coefficient case one may take all small row-zero representatives of $\mathcal R$ at the first long interval. Their early repeats rotate the whole set, so their terminal residues exhaust it. $\square$

## 2. The current applications

The table of [TwoDescents](TwoDescents.md), Section 1, supplies the input estimates for the three alternating rows. For base seven use the even shifted residues modulo 6 in [SevenHand](../../../base07/notes/SevenHand.md). On that subgroup the corresponding residues modulo 3 are distinct, so the same final choice works.

| Base and label | $q$ | $c$ | $\delta$ | $C$ | Remaining representatives |
|---|---:|---:|---:|---:|---:|
| Six, nonzero |1|1|1|7|2|
| Seven, nonzero |1|1|0|10|2|
| Ten, $3,6$ |1|0|1|16|1|
| Ten, units |2|2|1|12|3|

Together with the [zero-label theorem](../../../zero_cycle/notes/AlignedZero.md), the results for every fixed external drift $e$ are
$$
 2\le R_6(e)\le3,\qquad
 2\le R_7(e)\le3,\qquad
 3\le R_{10}(e)\le5 .
$$
The proof uses the definitions of the increasing-clock estimates in Section 1 of [TerminalOffsets](TerminalOffsets.md). Its localization lemma, the density theorem for random drifts and the earlier signed seeds can all be omitted from this route. The remaining distinction between phases within a single label is a separate question.
