# Approaching the first exact unit coefficient from below

Fix a sufficiently large base $b$ and the data of [FiniteUnitBracket](FiniteUnitBracket.md) on one nonzero minimal rotation orbit $\mathcal P_r$. In particular $D=b-1$, $F(x)=x+s_b(x)$, $k=\lfloor b/\lceil\log_2 b\rceil^8\rfloor$, and the finite test there gives $d=d_r$ with
$$
                              d\le c_r\le d+2 .                     \tag{1}
$$
Here $c_r$ is the first coefficient admitting an infinite exact path of unit speed, with normalized phase in $\mathcal P_r$. It is not given to the algorithm.

**Theorem.** There is a nondecreasing computable sequence $a(n)$ which starts at $d$, changes at most twice, and is eventually $c_r$. It can be accompanied by finite sets of records which eventually give the exact stabilized table at $c_r$. At each fixed base the output through stage $n$ can be computed in a polynomial number of bit operations in $n$. In particular the assertion
$$
                   c_r\le A\quad\Longleftrightarrow\quad
                         (\forall n)\ a(n)\le A                     \tag{2}
$$
has a universal test with decidable finite instances. This applies for all sufficiently large $b$ with no specified onset. The initial calculation of $d$ itself uses $b^{o(b)}$ clocks as $b$ increases. The polynomial claim in the height is at fixed base, and there is no bound here on the last change.

The statement concerns an auxiliary comparison. It does **not** reduce the full generalized digital river conjecture to a universal decidable test. In particular the question of whether a given pair has a common visit is ordinarily witnessed by two finite iteration counts. The quantifiers in (2) arise from a different problem.

## 1. Trial and update

At coefficient $a$ use only
$$
       x(t+1)=F(x(t))+a-s_b(t),\qquad
             x(t)-t+a-1\equiv2^t p\bmod D,\quad p\in\mathcal P_r .    \tag{3}
$$
Stop at a negative output. At order $n$ put $P=b^n$ and use entries at any clock through $P$ of height at most $n^{12}$. The test $\mathcal T_n(a)$ retains

* the lead and overshoot of a first hit of $P$ by $P$,
* the deficit $P-1-x(P)$ of an unhit target when $x(P)\ge P-n^8$.

The tag is uniquely determined by these data. The allowance in the second test is chosen for the descent below. Use $\mathcal D_n(a)$ for the same list with deficit at most $n^5$ in the second item, as in [FirstUnitCoefficient](FirstUnitCoefficient.md).

Begin at $a=d$, $m=2k$. At stage $n$ do nothing for $n<b^m$. For $n\ge b^m$, compute $\mathcal T_n(a)$. If it is empty, increase $a$ by one and replace $m$ by $n$. Use the updated value as $a(n)$. Otherwise report $a(n)=a$ together with $\mathcal D_n(a)$. At a stage without a list the provisional record output may be empty. For a total algorithm on all inputs one can cap the increase at $d+2$. The proof below shows this cap is never needed in the asserted range of bases.

## 2. What a previous exclusion supplies

Write $c_-,C$ for the two margins of FiniteUnitBracket, with $C-c_-=o(k)$, and let $H_0$ be the finite order in [FasterMargin](FasterMargin.md). The invariant of a trial with coefficient $a$ and order bound $m$ is as follows.

* We have $c_-<a\le c_r\le C$.
* If $a-1>c_-$ then, at every $l\ge m$, an exact nonnegative portion at coefficient $a-1$ from height at most $kT/b$, $T=b^l$, at any clock through $bT$ has peak at most $[2(a-1-c_-)+1]T$ through $bT$.

Initially these follow from (1) and Section 3 of FiniteUnitBracket. Put $I_n=D(n+2)+2b$. The following delay estimate is uniform for $n\ge b^m$. In a local interval of clocks $[0,bS]$ with $S$ any power of $b$, take an exact portion at coefficient $a$ which enters at height at most $I_n$ and clock at least
$$
                               n^8/I_n .
$$
Then its peak is at most
$$
                        [2(a-1-c_-)+1]S<Sb/4 .                      \tag{4}
$$
If only clocks through $S$ are used, the bound improves to
$$
                         \max(I_n,[2(a-1-c_-)+1]S/b)                \tag{5}
$$
when $a-1>c_-$. In the other case one may use $b^{3p_n}$ in place of (5), where $p_n=\max(H_0,\lceil\log_b I_n\rceil)$.

To verify this take the power $T=b^l$ at or immediately below the entrance clock. For an entry strictly before the last clock, $T\ge n^8/(bI_n)$ and
$$
                   l\ge m,\qquad l\ge6p_n+5,\qquad I_n\le kT/b.
$$
Indeed $I_n\le2bn$ for the very large $n$ here, $\log_b n\ge m\ge2k$ and $H_0=o(k)$. Remove $T$ from time on $[T,bT)$, giving coefficient $a-1$ with the phase rotated within $\mathcal P_r$. Apply the invariant and repeat at the next power if necessary, since $2(a-1-c_-)+1<k$. In this procedure $T\le S$ on clocks strictly below $bS$, and $T\le S/b$ below $S$. At $a-1=c_-$ instead use blocks of length $T$ starting at its positive multiples, with the initial floor $b^{p_n}$. The peak is below $b^{3p_n}$ and every completed block returns to the floor, as in Section 3 of FiniteUnitBracket. An entry at the final output alone costs at most $I_n$, which is below $S$ in (4) by the assumed delay. This proves the estimates.

## 3. A failed trial persists

Suppose $\mathcal T_n(a)$ is empty at one tested order. Then for **every** $l\ge n$,
$$
 \begin{split}
   &\mathcal T_l(a)=\varnothing,\\
   &\text{peak through } bS\ \le [2(a-c_-)+1]S,\qquad S=b^l,          \tag{6}
 \end{split}
$$
in the second line from any exact entry of height at most $kS/b$ through this clock range. We prove this by induction, starting from the given emptiness.

In the first cell of length $S$ apply (5) of FiniteUnitBracket, giving peak at most $S+S^{1/4}$ and endpoint at most $S+2b$. In the second cell consider nonnegative excesses over $S$ after subtracting the same prefix in both variables. Entries are at most $I_l<l^{12}$ by the preceding endpoint or a fresh crossing. The rule until a hit of $2S$ is still exact. Thus emptiness of $\mathcal T_l(a)$ excludes a hit of $2S$ by $2S$ and gives
$$
                                x(2S)<2S-l^8
$$
if the path is present. If a portion ends before $2S$ its peak is already bounded by $2S$. A new start below $kS/b$ after this clock has an even larger gap.

Remove $2S$ in time and position on every later nonnegative excess above that pivot. The entry is at most $I_l$ and delayed by at least $l^8/I_l$ by the gap or the later start. Up to first attainment of $bS$ the spatial prefix adds exactly, since the excess is below $(b-2)S$. Thus (4) applies with $l$ in place of $n$. This proves the second line of (6) and excludes $bS$. Since $(l+1)^{12}<kS/b$ and the peak bound is below $bS-(l+1)^8$, it proves the next emptiness too.

Consequently there is no fixed exact unit-speed path at $a$ on the orbit. It follows that $a<c_r$. Formula (6) is exactly the invariant needed for the next trial, which justifies the update. Conversely, for any trial with $a<c_r$, every sufficiently high order must give emptiness. Below the full ordered threshold use the linear bound in the entry height of [GrowthEquivalence](GrowthEquivalence.md). From that threshold through $c_r-1$ use [FirstUnitCoefficient, (6)](FirstUnitCoefficient.md) at mesh $P/b$. The entry $n^{12}$ fits the allowance, and the peak is bounded away from $P$ by a fixed fraction. Hence a trial can stay forever only at $c_r$. At this coefficient the $\mathcal D_n$ stabilize by FirstUnitCoefficient, proving the assertions about eventual values.

## 4. The work of one trial

Use the least power $S=b^l$ at least $n^{14}$, and the strip
$$
                             |x(t)-t|\le 2S .                       \tag{7}
$$
At the orders used in the algorithm $S<P$, $l\ge k$ and $n^{12}+I_n\le kS/b$. We claim that ignoring paths outside (7), with a first hit checked before the strip test, computes **both** lists exactly.

For the upper side, in each aligned cell with clock $[iS,(i+1)S]$, use (5) of FiniteUnitBracket on the nonnegative excess over $iS$ with the same clock prefix removed. Its initial height is bounded by the original entry allowance, $2b$ from the preceding cell, or $I_n$ from a fresh crossing. Subadditivity in space suffices since the estimate is an ordered upper one. It gives a peak at most $S+S^{1/4}$ above $iS$ and an endpoint at most $2b$ above $(i+1)S$. Iterating proves the upper strip bound.

For the lower side, a violation leaves a gap greater than $S$ below the current pivot $iS$. Any later crossing in this cell is delayed by at least $n^8/I_n$ and enters at height at most $I_n$. Apply (5) of the present note on the exact translated portion while below the next pivot. Each bound there is below $S/2$ since $b^{3p_n}<n^{14}/2$ and $C-c_-=o(k)$. Thus a gap of at least $S/2>n^8$ holds at the next pivot. This is enough to repeat the argument on subsequent cells. At the last clock there is neither a hit nor a qualifying miss. This proves the strip claim.

Now use the exact aligned-word tables in [ExactLiftAlgorithm, Section 3](ExactLiftAlgorithm.md) at $V=1$. The proof of that section uses only the strip and the digit identities, so its upper-threshold certificate is unnecessary once (7) has been proved. There are at most $n^{12}+2S+1$ initial clocks to test, with at most $n^{12}+1$ heights each. In a word starting at time $jU$, $U$ a power above $2S+I_n$, keep $U$, the input relative to $jU$, and $\nu_b(j),\nu_b(j+1)$ with flags for the global ends. The relative input lies in $[-2S,2S]$. The three possible position prefixes throughout the word are $j-1,j,j+1$ before stopping. Their digit weights relative to $s(j)$ are fixed by those data. At most $O_b(n^3 S)$ different keys are needed and the shortest words cost $O_b(S+I_n)$ steps. Higher words use $b$ child evaluations and exact reuse. Initial partial words and the start tests still cost only polynomial time. All integers have polynomial bit length in $n$ at fixed $b$. The comparison $n\ge b^m$ can be made by the digit length of $n$. There is no need to iterate through all clocks at a skipped stage. This proves the stated complexity. $\square$

The [implementation and checks](verify_unit_trials.py) include the finite ordered bracket, the stage rule and the two lists in the strip. The small comparisons with full enumeration test the arithmetic and reuse, not a lower cutoff for the asymptotic theorem.
