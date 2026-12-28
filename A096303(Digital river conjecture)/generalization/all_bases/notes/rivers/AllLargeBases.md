# The generalized digital river criterion for every sufficiently large base

**Status.** Hand proof candidate. Its inputs are mathematical arguments in the linked notes. The bounds on the base are asymptotic. No numerical cutoff or Lean verification of this theorem is available. [BaseScales](../common/BaseScales.md) quantifies individual restrictions and improves one of them.

Let $b\ge2$ be an integer, write $D=b-1=2^\alpha m$ with $m$ odd, and let $s_b(x)$ denote the sum of the base-$b$ digits of $x$. For each integer $e\ge0$ put
$$
           T_e(x)=x+s_b(x)+e,\qquad x\ge0,\qquad x+e>0 .
$$
The label of $x$ is the cycle of the residue $x+e\bmod m$ under doubling. The period of this cycle is denoted by $\ell$. We use different iteration counts at a meeting.

**Theorem.** There exists an absolute $b_0$ such that for every integer $b\ge b_0$, every $e\ge0$ and all permitted starts $x,y$,
$$
 \boxed{\qquad
     \exists i,j\ge0:\ T_e^i(x)=T_e^j(y)
          \quad\Longleftrightarrow\quad
     \exists k\ge0:\ x+e\equiv 2^k(y+e)\pmod m .
           \qquad}                                                 \tag{1}
$$
In particular the assertion is simultaneous over all drifts, and the number of permanent meeting classes is the number of doubling cycles on $\mathbb Z/m\mathbb Z$.

The decisive step is [ReverseFastTransfer](ReverseFastTransfer.md). At a first coefficient for fast motion, a single large unsuccessful input would force a whole interval of unsuccessful inputs at a much larger scale. Repetition controls the change of phase and contradicts the existence of just one usable terminal record on the orbit. Below we show why at least one such orbit is unavoidable in a physical counterexample.

## 1. The reduction at a physical boundary

Necessity follows from $s_b(x)\equiv x\bmod D$ and invertibility of doubling modulo $m$. Use [AlignedZero](../../../zero_cycle/notes/AlignedZero.md) for the zero label, and [CoefficientSweep, (1)](CoefficientSweep.md) for $\ell<b^{3/4}$ since $b^{3/4}=o(b/\log b)$.

Fix a remaining label and its negative stable lift $\mathcal P$ modulo $D$, the representatives of the negative cycle that are divisible by $2^\alpha$. Write $\sigma$ for doubling and $\ell=Gu$, with $\gcd(u,b)=1$ and every prime divisor of $G$ dividing $b$. The orbits $\mathcal P_i$ under $\sigma^G$ have size $u$ and their indices advance by one under $\sigma$. Write $g_i$ for the first exact coefficient at speed $b$ on $\mathcal P_i$. In the ordinary rule
$$
        X(t+1)=X(t)+s_b(X(t))+g_i-s_b(t),\qquad
                   X(t)-t+g_i-1\equiv2^t p\bmod D,\quad p\in\mathcal P_i ,
                                                                    \tag{2}
$$
success means infinite nonnegative continuation with $X(t)/t\to b$.

We recall the exact part of the physical reduction needed here. Let $C$ be the raised coefficient on $\mathcal P$ and $K=(\Xi+\Lambda)b/\log b\asymp b/\log b$. At outer exponent $r$ put $P=b^r,Q=P/b,R=P/b^2$. Use the intervals (3) of [NestedHolds](NestedHolds.md). For each sufficiently large inner height supplied there, consider **every** $r$ in its interval. For a path on the prescribed label entering the consecutive blocks of [TwoSlopes](TwoSlopes.md) at an allowed stable entrance, suppose the path does not visit the listed early point of the terminal block with coefficient $C$.

On $[0.73K,0.77K]$ there is one hold per block, and the rotation orbit **before** the hold advances by one per block in chronological order. By NestedHolds, at all but $O(1)$ indices the hold must lie in one of the two windows (2) there. When $G\le0.02K$ there are no exceptions for sufficiently large $b$, since the excluded orbit count is $O(G/b)$. Each window gives the following test on the orbit $\mathcal P_i$ before that hold. With $a$ equal to the next orbit's first unit coefficient plus two or three, a nonnegative portion $Y$ at coefficient $a$ satisfies
$$
 \begin{gathered}
        Y(t+1)=Y(t)+s_b(Y(t))+a-s_b(t),\quad 0\le t<(b-s_0)R,\\
        0\le Y(t)<P\quad(0\le t\le(b-s_0)R),\\
        Y((b-s_0)R)\ge P-m_0Q,\qquad
                      s_0=0\text{ or }1,\quad m_0=o_b(b).
 \end{gathered}                                                     \tag{3}
$$
See [FastReduction, (3)](FastReduction.md) for the two clock origins. The position has not yet reached the point of the hold. This is why no change to the ordinary update is made in (3).

Put $J=g_i-a$. We have $J/b=\Xi+\Lambda+o_b(1)$, which lies in $[0.49,0.68]$ for large bases. Remove the spatial prefix $JQ$. On the last nonnegative excess the coefficient is exactly $g_i$, and the required endpoint is between $(b-J-m_0)Q$ and $(b-J)Q$. An entry at most $Q/20$, including a fresh crossing, is impossible by [FastPulse, (4)](FastPulse.md): the small bound is $o_b(bQ)$ and the continuing value is $(b-s_0)Q+O_b(r)$. Thus the excess starts at time zero above $Q/20$ and stays nonnegative. It must be unsuccessful in (2). Indeed continue a putative success to clock $Q$. The additional $s_0R$ clocks permit gain only $O(Q)$ by [TightSpeed, (1)](../comparison/TightSpeed.md), contradicting the uniform exclusion of a gap of at least $Q$ at $(Q,P)$ in [FastRecords](../comparison/FastRecords.md). This argument only uses the initial phase in the longer test of [FastPhases, Section 1](FastPhases.md).

## 2. A required orbit

Call $\mathcal P_i$ eligible if at least one tag on its stabilized fast list has a miss or a hit of positive lead. By [ReverseFastTransfer](ReverseFastTransfer.md), **every** sufficiently large clock-zero input on an eligible orbit succeeds. This contradicts (3) whenever its pre-hold orbit is eligible, since the input to (2) exceeds $Q/20$. The threshold is uniform over the finitely many tags and orbits at this base. We check that the physical run necessarily includes such an index.

As in [FullFastIntervals, Section 1](FullFastIntervals.md), a representative $d$ immediately preceding a tag and lying in $[0.56D,0.65D]$ excludes a hit of lead zero at that tag. Indeed a last input $bS-1-v$ with deadline $S$ a power would have
$$
        v\equiv g_i-1-d\bmod D,\qquad v+s_b(v)\le D+g_i-1 .
$$
Since $g_i/b\to1/2$, the least possible $v$ lies between $0.84D$ and $0.95D$. Neither it nor a larger possibility satisfies the inequality. There is a record at every tag by FastRecords. Thus the tag belongs to an eligible orbit.

If $G\le0.02K$, the tested indices cover all orbits. There is an eligible one by convergence of the normalized cycle measures to length measure for $\ell\ge b^{3/4}$, as in [GroupSpeed](../comparison/GroupSpeed.md).

If $G>0.02K$, after deleting $O(1)$ indices there is a string of $\gg K$ successive retained indices of length at most $G$. Take a representative in the orbit preceding the first required one and follow consecutive doublings through this string. If all required orbits were ineligible these representatives would avoid $[0.56D,0.65D]$. Their fractions divided by $D$ could never begin with the binary word $1001$. For $m'=\lceil\log_2 D\rceil$, the first $m'$ bits distinguish all representatives. All but at most the last $m'$ of them avoid this word in each disjoint four-bit group among the first $m'$ digits. Thus their number is
$$
             O\big(15^{m'/4}+m'\big)=o(b/\log b)=o(K),
$$
a contradiction. We have now ruled out every failing entrance in Section 1 at every sufficiently large exponent on the indicated intervals.

## 3. Merging the early table

The placement argument in [FastReduction, Section 3](FastReduction.md) uses [GrowingTargets, Section 5](GrowingTargets.md). It applies on arbitrarily large intervals just used, with the given external drift $e$ and the whole finite early list at $C$. To recall the parameters, choose $d_0>e$, $d_0\equiv2-C\bmod D$. Use the interior cutoff there to choose $r$ in the interval such that all the listed points
$$
              Y-\tau P-1-w,\qquad
              Y=\frac{b^{d_0-e}-1}{D}\,b^{(P+Dr-C+1-d_0)/D}
$$
meet by ordinary iteration at $e$. Here $(\tau,w)$ runs over the early table, with strictly positive leads. The local computations at $d_0$ implement actual visits at $e$ by [PhaseBridge, Section 4](PhaseBridge.md). The blocks immediately before this boundary have the required coefficients $C+j$. The initial block is eventually above both prescribed starts. The preceding jump bound and stabilization of the phases give the allowed entrances, as in [RecordRuns, Section 2](RecordRuns.md). Sections 1–2 force both paths to visit members of the list. They meet, proving sufficiency in (1). $\square$

## 4. Scope and ingredients

The argument uses just the larger digit case in ThreeCrossings for the reverse transfer. The two different widths of PositiveWraps enter the physical reduction through NestedHolds. The linear-range theorem of PersistentFastLoss, the character sum estimate in LastLowBit, and the odd-base argument of AdjacentDigits can all be omitted from this proof. In particular (1) has no hypothesis on primitive roots or on the distribution of primes.

The argument has not verified the finitely many bases below its unspecified threshold. A result for **every** $b\ge2$ still requires a further argument. The [checks](verify_reverse_fast.py) are for the local identities, integer choices and phase coverage, and do not certify the asymptotic hypotheses.
