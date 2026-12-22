# From a limiting speed to a logarithmic error at finite times

Let $b\ge2$, $s=s_b$, $F(x)=x+s(x)$ and $D=b-1$. Take a positive integer $q$ dividing a power of $b$, and consider nonnegative trajectories
$$
 x'=F(x)+a-s(t),\qquad t=qi,\quad t'=t+q. \tag{1}
$$
One may also choose the upper inequality throughout. Fix a phase set as in Section 5 of [CriticalSpeed](CriticalSpeed.md), with the phase restriction imposed at every input and output. All phases are allowed if desired.

**Theorem.** Let $a_*$ and $V=b^{j_*}$ be the critical coefficient and fastest critical speed for this choice of rule and phases. At $a=a_*$ every path starting at any clock with height at most $H$, including paths with such restarts, satisfies
$$
 x_i\le Vt_i+C\big(1+H+\log(2+t_i)\big) . \tag{2}
$$
Here $t_i$ denotes the current clock, and the initial clock can be positive. The constant depends on the fixed comparison parameters. A variant below gives the same estimate at speed 6 for selected comparisons **above** the critical coefficient in base six.

The proof uses two facts on a single large block. There is a delay before reaching its upper edge, and after that delay the high digits of the clock lower the coefficient of the excess. The second fact keeps the error from accumulating over arbitrarily many blocks.

## 1. Block criterion

More generally take any fixed coefficient $a$ and speed $V=b^j$ with $j$ an integer of either sign. Suppose for some $0<\beta<1$ terminating in base $b$ that the following hold.

1. On clocks in $[0,S]$, $S=b^k\to\infty$, entries of size $o(S)$ at arbitrary starting clocks cannot reach $VS$ by clock $\beta S$ along an unbounded sequence of scales.
2. For some fixed $r$ with $\beta b^r$ integral, every $d=\beta b^r,\ldots,b^r-1$ satisfies
   $$
   a+1-s(d)<a_* . \tag{3}
   $$

Then (2) holds with this $a,V$. At the critical coefficient take $\beta=1-b^{-2}$, $r=2$. Condition 1 follows from the limiting speed bound by stopping at the first attainment and taking a record limit. Condition 2 follows since $s(b^2-1)=2D$.

Two uniform consequences of the definitions will be used. First, Condition 1 applies to all sufficiently large $S$ from any entry at most $\epsilon S$ for some fixed $0<\epsilon<V/2$. Otherwise take a counterexample sequence with the relative entry sizes tending to zero. Second, at coefficients strictly below $a_*$, inputs $o(S)$ cannot produce a peak comparable to $S$ on the clock interval $[0,S]$. This holds even for varying coefficients and restarts. For coefficients below a fixed low threshold use the unrestricted linear peak from the proof of the first lemma of CriticalSpeed. The remaining coefficients are a finite set, and a failing portion would witness membership in the growth set below its minimum.

## 2. Propagation

Fix a horizon $T$ and consider an aligned clock block $[jS,(j+1)S]$. Its lower and upper position levels are $L=jVS$ and $U=(j+1)VS$. Suppose the initial input in the block, if any, is at most $L+\epsilon S$. We allow it to be the actual first entry into the path at a positive local clock. Restarts have the same upper bound. We will show that the upper bound $U+\epsilon S$ holds throughout the block if $S$ is sufficiently large and $\log(2+T)/S$ is sufficiently small. The two thresholds are independent of the number $j$ of the block.

We impose $H\le\epsilon S$. A crossing of either position level from below then has excess $O(1+\log(2+T+S))$, since $U\le V(T+S)$ for the blocks needed. Choose $S$ so that this is within $\epsilon S$.

Until a crossing of $U$, on all portions at or above $L$ subtract $L$ from the position and $jS$ from the clock. The prefix sums cancel exactly since $s(jVS)=s(jS)=s(j)$ and the suffixes are below their respective powers. The phase is allowed: the two subtracted numbers agree modulo the odd part of $D$, and index translation by $jS/q$ preserves the phase set for large $S$. Condition 1 prevents attainment of $U$ by local clock $\beta S$.

On the remaining subblocks of length $S/b^r$, subtract $U$ from the position on nonnegative excess portions and translate the clock to a subblock starting at zero. For subblock $d$ the exact coefficient is
$$
 a+s(j+1)-s(j)-s(d)\le a+1-s(d)<a_* . \tag{4}
$$
It suffices to use this formula until the excess reaches $VS$, so there is no carry in the position prefix. The coefficient change preserves the residue calculation since digit sums equal their arguments modulo $D$. The index shifts again preserve the phase set.

For clarity, if the claimed block bound failed at arbitrarily large $S$ with $\log(2+T)/S\to0$, all crossings into the excess would have size $o(S)$. On the first of the remaining subblocks the second uniform consequence of Section 1 gives peak $o(S)$. In particular the first crossing of $VS$ in the excess cannot occur. Repeat on the fixed number of subblocks, using each preceding end bound as part of the next entry bound. Thus the peak in the whole excess is $o(S)$, contradicting the violation of $\epsilon S$. This gives the two fixed thresholds asserted above. This argument only uses the bound on the sizes of the new crossings, so the thresholds require no preassigned upper multiple for $S$.

At the next block the former upper level becomes the lower level. The argument therefore iterates. Choose $S$ the least sufficiently high power above a large fixed multiple of $1+H+\log(2+T)$, so the initial and crossing requirements and both thresholds hold. We have $x_i\le Vt_i+(V+\epsilon)S$ up to $T$. Take $T$ equal to the desired final clock to get (2). $\square$

## 3. A matching lower bound for paths with exits

Suppose (2) holds and the path uses equality in (1) with no restarts. Start at clock zero. Assume that for every sufficiently large multiple $C$ of a fixed power of $b$ a position at least $VC$ occurs by clock $C+J$ for some fixed $J\ge0$. Then
$$
 x_i=Vt_i+O\big(1+H+\log(2+t_i)\big). \tag{5}
$$
The lower bound can depend on the exit threshold and $J$. In the applications the path continues indefinitely, since it is nonnegative up to exits through arbitrarily large targets.

To prove this fix clock $T$ and take a power $Q$ of $b$ just above a sufficiently large fixed multiple of $1+H+\log(2+T)$, also divisible by $q$ and by the power required in the exit condition. Write $C=Q\lfloor T/Q\rfloor$. The bound is immediate from nonnegativity for $C=0$, and a fixed finite initial range can be absorbed in the constant. An attainment of $VC$ by clock $C+J$ cannot be earlier than $C-Q$ by (2). If the attainment used is after $T$, there are only a bounded number of steps to it, each of size at most $O(1+\log(2+T+H))$ from above by (2). This suffices for (5).

Otherwise, after this attainment and up to $T$ use $r=VC-1-x$ whenever it is nonnegative. Every fresh entry has magnitude $O(1+\log(2+T))$ since losses in (1) have this bound. Write $j=\log_b V$. For clocks $t<C$ in this range and $0\le r<VQ$, complementation gives
$$
 r'=F(r)-a-Dj-s(C-1-t).
$$
The identity uses $\nu_b(VC)=\nu_b(C)+j$ and the fact that $VC$ and $C$ have the same digit sum. For $C\le t<C+Q$ we similarly obtain
$$
 r'=F(r)+1-a-D\nu_b(VC)+s(t-C)
 \le F(r)+1-a-Dj-s(Q-1-(t-C)).
$$
The costs in each part use a decreasing clock with step $q$. By [AnyStride](AnyStride.md) both parts keep $r$ within $O(1+\log(2+T))$, taking the end bound of the first as part of the next floor. Choosing the fixed multiple in $Q$ large enough validates $r<VQ$ by first crossing. It follows that $x\ge VC-O(1+\log(2+T))\ge VT-O(Q)$, as required. $\square$

## 4. Consequences

1. At all six comparisons of [CrossingCost](CrossingCost.md) the upper bound (2) holds at $V=1$ for the exact rule. For the paths in that table starting at clock zero with an eligible fixed input we have
   $$
      x_i=t_i+O(1+\log(2+t_i)).
   $$
   Indeed the early exits propagate to all sufficiently aligned multiples by [FiniteExit](../common/FiniteExit.md), Section 2. The early hypotheses in bases six and ten are checked in [TwoDescents](../common/TwoDescents.md), Section 1, including the two positive even-clock coefficients. For base seven use [SevenHand](../../../base07/notes/SevenHand.md), Section 1. In the latter case the aligned subgroup is entered after at most one step. A permitted clock-zero input for the exit can be chosen in that subgroup. These uses of FiniteExit allow $J=0$.
2. In base six use $q=1$ and $V=6$. Take either $a=4$ in phases $2,3$ or $a=3$ in any nonzero phase. For the first case the coefficient below which all phases in the set are bounded is 2. For the second case the corresponding coefficient for the union is 1. Take $\beta=19/36$ and $r=2$. Section 5 of CrossingCost gives Condition 1. Every $19\le d<36$ has digit sum at least 4 in base six, so (3) holds in both cases. We conclude
   $$
     x_i\le 6i+O(1+H+\log(2+i)).
   $$
   The proof also works for the upper comparison, since the needed strict lower-coefficient bounds in [SixForward](../../../base06/notes/SixForward.md) are bounds for inequalities. In the coefficient-four case with equality and clock-zero start, [SixFast](../../../base06/notes/SixFast.md) provides the required exits with $J=2$. Hence
   $$
     x_i=6i+O(1+H+\log(2+i)).
   $$
   In particular the first crossing of $P=6^h$ from $H=O(h)$ on those phases occurs at $P/6+O(h)$, with the earlier upper time bound $P/6+1$ still available. The estimate does not decide how the two phases continue after the crossing.
