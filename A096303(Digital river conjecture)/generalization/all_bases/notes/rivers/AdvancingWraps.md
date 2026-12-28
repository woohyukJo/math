# A comparison clock that advances even when the position wraps

Let $b$ be sufficiently large, $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$ and $F(x)=x+s(x)$. On the stable lift $\mathcal P$ of the negative of a nonzero physical label use the parameters $C,a_0,\Delta,\beta=\Xi+\Lambda$ of [TwoSlopes](TwoSlopes.md). Write
$$
  L=\log b,\quad K=\beta b/L,\quad
  \epsilon=\exp(-(\log L)^{3/2}),\quad j_*=\lfloor0.88K\rfloor .
$$
As there $\Delta=C-a_0=o(K)$, $K\gg b/L^3$, $K=o(b)$, and $\sigma$ denotes doubling. Split the period $\ell=gu$ with $g$ supported on the prime factors of $b$ and $(u,b)=1$. Fix **one** orbit $\mathcal P_0$ of $\sigma^g$ on $\mathcal P$. It has size $u$ and is preserved by $\sigma^{b^h}$ for all large $h$.

The following clock occurs *inside* ordinary iteration at a much larger power in [InnerRows](InnerRows.md). Time advances by one on every update, including the update at a wrap. In particular there is no extra doubling due to a held clock.

## 1. The rule and the claim

Use $M=b^h$, $Q=M/b$, $R=Q/b$, $H=Dh$. Pick one integer $0\le l\le h/10$ and keep it throughout. Run blocks of exactly $M$ steps in order $j=j_*,\ldots,1$. In block $j$ put $A=C+j$. For clocks $t=0,\ldots,M-1$ use the following rule, with state $w$:
$$
 w'=\begin{cases}
        w+H-1-s(-1-w)+A-s(t),&w<0,\\
        F(w)+A-s(t),&0\le w<M,\\
        F(w-M)+A+1-Dl-s(t-1),&w\ge M,\quad t>0,\\
        F(w-M)+A+2-Dl-H,&w\ge M,\quad t=0.
       \end{cases}                                                 \tag{1}
$$
Pass the output at $M$ unchanged to clock zero of the next block. The phase $w-t+A-1\bmod D$ doubles throughout, including the last two rules. The change to $A-1$ at the new clock zero has the same effect on this expression as keeping $A$ at clock $M$, since $M\equiv1\bmod D$. Consequently the initial phase $p_j$ of each block satisfies
$$
                       p_{j-1}=\sigma^M p_j.                        \tag{2}
$$
In particular all block origins use the same $\mathcal P_0$.

Allow any input with $-5H/4\le w\le M+2H$ and $p_{j_*}\in\mathcal P_0$. Call a height regular if in the last block **every** allowed path, for every $l$, has a visit
$$
             w=M+w_*,\qquad t=M-\tau,\qquad
                      (\tau,w_*)\in E_{C+1},                       \tag{3}
$$
where $E_{C+1}$ is the early table of TwoSlopes. Thus at a regular height all inputs with the same phase, at the same $l$, agree by a common clock. Indeed the tag at the deadline determines the pair, and the time remaining after (3) is fixed by that pair.

**Theorem (hand proof candidate).** The upper natural density in $h$ of the irregular heights for this orbit is
$$
 \boxed{\quad
      O(u/K)\quad\text{on every label},\qquad
      O\big(\epsilon\max(1,u/K)\big)\quad
                                  \text{if }\ell\ge b^{3/4}.
       \quad}                                                      \tag{4}
$$
The constants are absolute. Thus the upper density on any individual orbit tends to zero uniformly as $b$ grows. For a simultaneous conclusion on a whole label we may sum over the $g$ orbits. In particular the density cost is $o_b(1)$ whenever $\ell<b^{3/4}$ or $g\le\epsilon^{-1/2}$. There is no assertion that the union cost is always small for larger $g$.

## 2. At the ends of the input range

A hit means the first nonnegative update from below $M$ to a value at least $M$, recorded at its **output** clock. A state already at or above $M$ at clock zero is also counted as a hit at zero. A wrap uses the next update in (1). Its output has size $O_b(h)$ and if negative has magnitude at most $1.1H+O_b(1)$ because $F(w-M)\ge0$. For a hit from below we have $0\le w-M\le H+O_b(1)$. For a new fall below zero the same bound $H+O_b(1)$ holds for its magnitude. On any consecutive negative inputs the deficit $-1-w$ has reverse rule with coefficient $1-A$ and clock $M-1-t$. By [AnyStride, (2)](../comparison/AnyStride.md) the negative magnitude stays at most $5H/4+o_h(H)$ within a block. All later blocks use this same allowance up to $o_h(H)$ by taking the finitely many blocks at fixed base, or by taking the sharper fresh-entry bound. In particular all signed digits in (1) are in range.

There is no first hit at the final output clock $M$, even after an earlier wrap. For $A\le1$ use the last step and the nonzero phase. For $2\le A\le1+b/5$ apply the last $O_b(1)$ inverse equations of [PhaseBridgeEntry, Section 2](PhaseBridgeEntry.md). The requisite number of inputs below $M$ is present because after a wrap or a new crossing from negative the starting size is $O_b(h)$, too small to give another hit in bounded time. These arguments use the nonnegative rule up to a proposed hit.

Put $J'=\lfloor0.02K\rfloor$ and $m_0=\lfloor b+C+2-\lceil b/2\rceil-8\rfloor$. An entrance will be called acceptable if
$$
                       w\le J'Q\quad\text{or}\quad w\ge M-m_0Q.
                                                                    \tag{5}
$$
We spell out the entrance argument of [RecordRuns](RecordRuns.md) with the changed wrap.

* The fresh-entry exclusion of TwoSlopes, Section 1, applies through clock $(j_*+\Delta+6)Q$ from height $J'Q+o_h(M)$ or less, also at smaller powers. A hit at or after $(j+\Delta+1)Q$ gives only $O_b(h)$ terminal magnitude. Indeed its wrap is at the following clock and every subsequent positive portion on each $Q$-cell has upper coefficient below $a_0$ after removing the clock prefix. The entry and restart bounds and [GrowthEquivalence](../comparison/GrowthEquivalence.md) give the claim through the bounded number of cells. A second hit, if present, is always late by the fresh-entry exclusion.
* With no hit, or one hit by $jQ$ and no later hit, subtract $jQ$ in time. If the hit was exactly at $jQ$, use the wrap output at local clock one. On the signed part from this origin the coefficient is $C$. Negative starts at clock zero or one recover by two further clocks at most, by the first line of (1) since the cost of these clocks is bounded. The proof of [RaisedCoefficient, Section 2](RaisedCoefficient.md) then supplies a nonnegative count, with a possible short loss and immediate recovery. In detail a negative input of depth at most $1.3H$ gives an increment $H-O_b(\log h)$ at bounded clocks. A fresh loss of bounded size therefore yields a large positive input in one update, and the first few clocks needed for the count test still fit below $\sqrt b$. Thus $(b-j)Q$ is reached by its clock, or the path has already stopped at a further hit. A fall below that pivot has reversed coefficient $-C$ on the remaining clocks through its deadline, so the endpoint in the absence of a further hit is at least $M-jQ-H-o_h(H)$.
* From $w\ge M-m_0Q$ there is a hit by $Q$ for $j\ge2$. Subtract $M-m_0Q$ in space, until the hit. The coefficient is at least $\lceil b/2\rceil+8$ as in RaisedCoefficient, so [SpeedB, part 1](../comparison/SpeedB.md) gives the assertion with room to spare. A start at or above $M$ needs only its wrap. From $w\le J'Q$ the first exclusion applies.

Consequently for $j\ge4$ an acceptable entrance gives an acceptable next entrance. In fact it gives either $O_b(h)$ in magnitude or the large end of (5). The conclusion from the no-hit case uses $jQ+H+o_h(H)<m_0Q$.

We check the final three blocks, since the time convention matters here. At block 3 a hit by $Q$ or no early hit gives either small terminal magnitude or at least $M-Q-H-o_h(H)$, by the same argument with $Q$ subtracted in time and coefficient $C+2$. This covers the small side of (5) as well, since it can only hit late. At block 2 a large input of this sort first hits by $R$: apply [PhaseBridgeDelay, Section 5](PhaseBridgeDelay.md) at pivot $M-Q$. The initial deficit there is at most $H+o_h(H)$, the translated speed coefficient is $C+2+D$, and [SpeedB, part 2](../comparison/SpeedB.md) applies. An actual hit by $R$ is followed by its wrap by $R+1\le2R$.

If no later hit occurs, use the shift $2R$ at coefficient $C+2$ as in [PhaseBridgeSeveral, Section 3](PhaseBridgeSeveral.md), with reference $C$ and two shift units. This gives terminal height at least $M-O_b(1)$. To verify the signed convention, the argument on nonnegative inputs uses only the early lower bound at $C$ and the boosted one at $C+D$, exactly as in RaisedCoefficient. While negative at the shifted origin, the first line of (1) gives the same recovery in at most two clocks, since $s(2R+t)=2+s(t)$ there. After a short loss recovery is again immediate. At positive matched pivots the actual inputs are positive and use ordinary digit sums on both sides of the pivot. Thus the changes of shift and waits in that proof are unaffected by (1). There is no further wrap on the segment in question. Any later hit would instead be late and give $O_b(h)$ magnitude at the end. The small entrance case at block 2 likewise has only a late hit or the same delayed bound.

Block 1 now begins at magnitude $O_b(h)$ or within $O_b(1)$ below $M$. In the latter case there is a hit on the first step by complementation at $M$ and a wrap at clock two. A start at or above $M$ can already wrap on the first step. In every case a polynomial input at a bounded clock reaches the early table at $C+1$ by the stable count argument above and [RankIntervals, Section 1](RankIntervals.md) with the coefficient choice of TwoSlopes. This proves (3) from an acceptable entrance at any block $j\ge3$.

## 3. A failure at a fixed height

Choose a witness to failure, including one specific $l$. For every $4\le j\le j_*$ the terminal value $w_j$ is the entrance to the next block and is outside (5). In particular it lies between $J'Q$ and $0.8M$. The previous estimates force exactly one hit, with no prior fall, and
$$
            (q-k_0)Q<T_j<qQ,\quad
        q=j+v,\quad v=C-c>0,\quad k_0=\min(2,v),                    \tag{6}
$$
where $c$ is the first exact unit coefficient on $\mathcal P_0$ and $T_j$ is the output time of the hit. To see the upper bound, if $T_j\ge qQ$ subtract $qQ$ in time and use the last nonnegative portion after the wrap. It has coefficient $c$ and polynomial entry, so [FirstUnitCoefficient, (2)](../comparison/FirstUnitCoefficient.md) gives an endpoint below $J'Q$ or above $0.8M$. For the lower bound up through $jQ$ use Section 2. If $v>2$, a hit by $(q-2)Q$ permits the signed bound at $c+2$ of [FiniteUnitBracket](../comparison/FiniteUnitBracket.md) from clock zero, or from one in the equality case. Indeed the wrap output is at least $-1.1H-O_b(1)$ and the rule thereafter has no further wrap. Retention at the translated target gives the contradiction. A fall before the hit in (6) would give a fresh entry too late to attain $M$ in this window.

For the two intervals $0.73K\le j\le0.77K$ and $0.43K\le j\le0.47K$, respectively indexed by $k=1,2$, [HarmonicRuns, (2)](HarmonicRuns.md) in block $j-1$ gives $w_j\asymp KQ$. It uses just positivity through the first hit and its time window. In the long-cycle case the inversion of [SharpPassage](../comparison/SharpPassage.md) in TwoSlopes gives
$$
               w_j/Q=(1+H_k)K'-(k+1)(j-1)+O(\epsilon K)              \tag{7}
$$
with its corrected scale $K'$ and harmonic numbers $H_k$.

We detail the two charges of TwoSlopes. Take the same $J=\lfloor b\bar\omega/100\rfloor$ as in its Section 2. The following two alternatives suffice:

1. If the hit is at or after $(q-1)Q$, or the value already after the wrap there is at most $JR$, use the final nonnegative portion from that cut or after the wrap. It has entry at most $JR$ at $c+1$, with final height $w_j$ through $(b-q+1)Q$ clocks. The proof of TwoSlopes, (4)–(5), gives a first low cut $a_j$ with
$$
            a_j=w_j/Q+O(1+\Delta),\qquad tK\ll Z^s_{h-1},
                            \quad\langle Z^s\rangle\le u,           \tag{8}
$$
   where $t$ counts the different last high tags in this alternative across both intervals and brackets denote upper mean in the order. The cut count uses (7) only for the more precise location. Even the coarse bound $w_j\asymp KQ$ gives a chain of length $\gg K$ in each terminating component. These are the high records at $c+1$ on $\mathcal P_0$. The post-wrap update is completed before this ordinary portion, and subsequent negative steps merely give fresh small entries.
2. Otherwise $v\ge2$ and $(q-2)Q<T_j<(q-2)Q+3R$. Indeed a later hit would bound the positive height through $(q-1)Q$ using the small case at $c-1$ after removing $(q-2)Q+3R$ in time. The value at $(q-2)Q$ is therefore in $[M-4Q,M)$ by [TightSpeed](../comparison/TightSpeed.md). Its preceding full period has coefficient $c+3$ on **this same orbit**. By [FastPulse](FastPulse.md) such an event requires $Z^f_{h-2}\gg b$, $\langle Z^f\rangle\le4u$. If $\ell\ge b^{3/4}$, the number $f$ of distinct values at this cut has upper mean $O(u/b)$.

Thus the first bound of (4) follows already. To use the second bound in (4) we check repeated data. Equality of the last high tag, given by $\sigma^{(q+a_j-2)Q}p_j$, now implies
$$
                      a_j-a_{j'}\equiv D(j-j')\pmod u .              \tag{9}
$$
This is because $p_{j-1}=\sigma^M p_j$ and $(Q,u)=1$. In the second alternative equality of the recorded values implies $D(j-j')\equiv0\bmod u$. It also implies $|w_j-w_{j'}|\le Q+o_h(Q)$. Indeed translate the two clocks by $(q-2)Q$ and $(q'-2)Q$. At the same value the common coefficient and rule agree until the earlier endpoint. In the wrap rule this uses $s(t-1)$ at a **positive** translated time, and $l$ is common on this witness. In the remaining time a loss of a fixed fraction of $Q$ is excluded by complementation below $M$ and AnyStride. The leading clock digit is $b-O(K)$ while the terminal position is $O(KQ)$. The excess over the least multiple of $Q$ above or at the earlier endpoint therefore has upper coefficient below $-\lceil D/2\rceil-3$ and peak $O_b(h)$ by the ceiling in SpeedB. This is the short-terminal-interval argument of [PeriodBound, Section 4](PeriodBound.md).

For $u>\epsilon K$ use the first $N\gg K$ consecutive indices in each interval, with the same $N$. By (7)–(9), each of the two rotations with steps
$$
                      (D+k+1)/u,\quad k=1,2,
$$
lies on these indices in at most $t+f$ arcs of radius $O(\epsilon K/u)$ on the unit circle. For the second alternative this uses the bound on $|w_j-w_{j'}|$ just proved. The two steps differ by $1/u$. The elementary argument of [TwoSlopes, Section 3](TwoSlopes.md) applies verbatim with spacing one: either the arcs already have substantial total length, or one finds a common denominator at most $(t+f)^2$ and follows both rotations on its multiples. Subtraction of the two signed steps gives
$$
                    t+f\gg\frac{\min(K,u)}{\epsilon K}.
$$
Here $(1/\epsilon)^2=o(N)$ and $(1/\epsilon)^2=o(u)$ as required. Averaging (8) and the second alternative gives upper mean $O(u/K)$ for $t+f$, taken as zero without a failure. This proves (4) in this range. For $u\le\epsilon K$ use its first estimate. No union over the growing range of $l$ was taken, since one witness suffices at each order. Summing the bounds for the orbits proves the last assertions. $\square$

The [checks](verify_inner_rows.py) include the exceptional update at a wrap, the rotation in (9) and the passage into the next block. They test the changes of coordinates and do not certify the asymptotic estimates.
