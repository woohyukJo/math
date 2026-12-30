# Varying the physical height after the last reset

**Status.** Conditional hand proof at $b\ge128$. This removes the separate residual event of [BothSpeeds](BothSpeeds.md) under the hypotheses below. The width and run length now share the same digit-weight test. The coefficient difference $C-c$ need not be bounded by an absolute constant. Only a fast passage test **before** a hold is used.

Let $D=b-1=2^\alpha m_0$, $m_0$ odd, $s=s_b$, $F(x)=x+s(x)$ and $T_e=F+e$ on nonnegative integers with $x+e>0$. For a fixed nonzero label under doubling of $x+e\bmod m_0$ take its negative stable lift modulo $D$. Write $\sigma$ for doubling and $\ell=Gu$ for the period, $G\mid b^\infty$, $\gcd(u,b)=1$. Index the orbits $\mathcal P_i$ of $\sigma^G$ in doubling order. Let $c_i$ be the exact finite-peak threshold and $g_i$ the first coefficient for speed $b$ on orbit $i$ as in [LaunchRectangles](LaunchRectangles.md). Use
$$
               c=\min_i c_i,\qquad g_*=\min_i g_i,\qquad
                 \Delta=C-c,\quad U=\Delta+N+1 .
$$

## 1. Conclusion

Assume
$$
 \begin{gathered}
 b\ge128,\qquad g_i-c\le0.60b\ \text{for all }i,\qquad
      \max_i c_i\le C\le\lceil b/3\rceil ,
       \qquad \text{common early exit at } C,\\
 N,W\ge1,\quad U+W+2\le b,\qquad
 0<r_0<1,\quad L_{r_0}r_0^{g_*-c}\le1,\qquad
      r_0^{-U}+r_0^b<1+r_0^W,\qquad L_z=\sum_{a=0}^D z^a .          \tag{1}
 \end{gathered}
$$
The common test is [WeightedBridge, Section 1](WeightedBridge.md). Only its condition at $C$ is assumed. The other fast margin $c+D-1\ge\lceil b/2\rceil+8$ follows from UpperDigit. By [UnitWeights](../comparison/UnitWeights.md) the first actual unit coefficient $a_i\in[c_i,C]$ exists. Require $W\ge1+L_i$, where
$$
               L_i=0\quad(a_i=c_i),\qquad
               L_i=a_i-c_i+1\quad(a_i>c_i).
$$
In particular **one may take $W=\Delta+2$** in (1) without knowing the $a_i$.

**Theorem.** If every $N$ consecutive indices contain an $i$ with
$$
        a_i=C\qquad\text{or}\qquad
         \text{the passage test holds at }g_{i-1}
                        \text{ on }\mathcal P_{i-1},                    \tag{2}
$$
then all starts of the label meet for each drift $e\ge0$, with unequal iteration counts allowed. The second test in [LastReset](../comparison/LastReset.md) is attainment of $jV$ by $(j+1)V/b$ for every $1\le j<b$ from all sufficiently large clock-zero heights at all sufficiently large powers $V$, without prior loss of sign. In particular it holds if
$$
          \mathcal P_{i-2}\cap[g_{i-1}+1,(D+g_{i-1}-1)/2)
                                  \ne\varnothing                  \tag{3}
$$
by [FixedBaseWindows](FixedBaseWindows.md). If $G\le N$, a single eligible index suffices.

In fact, a failure of meeting gives $N$ successive indices for which, writing $j=i-2$, $\gamma_j=g_{j+1}$ and $L_{\rm low}$ for the largest representative of the lift below $D/2$,
$$
 \begin{gathered}
   a_{j+2}<C,\qquad 6\le\gamma_j\le L_{\rm low}+2,\qquad
        \gamma_{j+1}\ge\gamma_j-1\ \ \text{when both occur},\\
   x\le\gamma_j\qquad\text{or}\qquad
             2x-D+1\ge\gamma_j\qquad(x\in\mathcal P_j).             \tag{4}
 \end{gathered}
$$
These are exactly the arithmetic tests of [BinaryReturns, (3)](BinaryReturns.md), now available with (1) and the width allowance. We do not infer any given length $N$ at an untested weight.

Here are two consequences of (1) used below. The case $\Delta=0$ already follows by LaunchRectangles. Otherwise $U\ge3$ and
$$
                  U<0.139 b,\qquad g_*-c>2U,\qquad g_*-C\ge6.       \tag{5}
$$
Indeed $r_0<e^{-5/b}$ because $L_{\exp(-5/b)}\ge b(1-e^{-5})/5>e^3$. Also $r_0^{-U}<2$, proving the first bound. We have $r_0>2^{-1/3}>0.79$, so $L_{r_0}>4>r_0^{-2U}$ from the first eleven terms. This proves (5).

## 2. Lifting almost every starting height

Fix an orbit $i$ and use any integer $0\le m\le\Delta$. At coefficient $a_i+m$ take ordinary clock-zero starts $v$ on this orbit. Except on a set of $o(T)$ integers on **every** sequence of intervals $I$ of length $T$ with $\log(2+\max I)=o(T)$, they stay nonnegative. At every power $V=b^n\ge C_1(1+v)$ simultaneously, for $m<d\le b$ they satisfy
$$
                           x(dV)\ge(d-m)V-O_b(n^4).                 \tag{6}
$$
Constants may depend on the fixed base and coefficient data.

For precision, we explain the fixed-base inputs to [PowerLift](../comparison/PowerLift.md). At $a_i$ strict support, the permutation on records with one per tag, the exclusion of zero lead and the miss launches are given by UnitWeights, Sections 1–2. The ordinary continuation at clock two after a positive-lead record in [RecordLaunches, Sections 1 and 3](../comparison/RecordLaunches.md) uses just the same protection as for a miss. Namely an input $Dn+O_b(\log n)$ stays positive through $K n$ for any fixed $K$ by AnyStride. A later sign loss before the next record needs a fresh positive entry of height at most $Dn+O_b(1)$ to supply that record. The delayed fractional gap of [TwoWeights](../comparison/TwoWeights.md) excludes this for large $K$. The ordinary record now gives indefinite continuation by [SupportedRecords](../comparison/SupportedRecords.md). A transfer from a miss or from an early hit is available at **every** large order, as required for this argument.

Thus [LocalLaunches, Sections 1–4](../comparison/LocalLaunches.md) gives negligible failure at $m=0$. The local digit and image estimates there work at each fixed base here. For $m>0$ use exactly Section 1 of PowerLift, with $k=m$, $Y=mV$. On an early tag its auxiliary variable $X$ runs through $X\equiv-m\bmod D$, the signed order being $(mV+X)/D$. Removing the high prefix gives the same clock-two offset in (4) there for **all** allowed $V$. For a miss tag the image of the clock-one progression has the same property. The bounded-gap-in-density and nearby-start estimates of LocalLaunches apply to the offsets alone, followed by the two ordinary preimages. This proves simultaneous success of the prefixed inputs $mV+v$ at $a_i$, outside $o(T)$ exceptions on $I$.

The uniform lower bound at $dV$ for these successes is in UnitWeights, Section 4. At $d=b$ use the first cut of the next power. The prefix adds exactly until the unprefixed height reaches $(b-m)V$. After this attainment any deficit below it stays $O_b(n)$ through $bV$ by the reverse comparison of [IntervalLift, Section 5](../comparison/IntervalLift.md), with coefficient $-a_i$. Thus (6) holds as long as positivity is known. At the first allowed power $V\asymp_b v$ protect the path through $bV$ by retention from $v$ using AnyStride. Its terminal height is now a fixed positive fraction of $bV$ or larger. Repeat at consecutive powers, discarding bounded $v$. This proves the assertion for every indicated $m$.

## 3. A short interval with many usable placements

Take any sufficiently large $h$ from (3) of [LastReset](../comparison/LastReset.md). Use
$$
              M=b^h,\quad B=M/b,\quad k=b-4,\qquad
               P=b^r,\quad Q=P/b,\quad R=Q/b .
$$
We need an interval $I_h$ of integers $r$ with length $T$ satisfying $h=o(T)$, on which
$$
       r\asymp_b M,\qquad M-0.8B\le L=Dh+k+kM-Dr\le M-0.3B .        \tag{7}
$$
For a fixed positive proportion of its elements the early list at $C$ must meet at the prescribed drift $e$ under a placement with local drift $P-Dr-C$ on the preceding block of width $P^2$. The list is finite by LaunchRectangles, Section 3.

We give a modification of [NestedPlacements](NestedPlacements.md). Fix $d>e$ with $d\equiv2-C\bmod D$. Use [FiniteBridge](FiniteBridge.md) at external drift $d$ and coefficient $C$ to merge the same list at an inner boundary $X$, with height $n$ satisfying
$$
             0.65\log_b h\le n\le0.80\log_b h,\qquad
                         S=b^n,\quad Q_0=S/b .
$$
Choose its auxiliary drift $d'>d$ with $d'\equiv2-C\bmod D$, sufficiently large but fixed.

There are two independent prefix choices in Section 5 of FiniteBridge. First, its formula (15) is $Dn=U_1 b^\Lambda-E_0$. After choosing the final drift $d''\equiv1\bmod D$ sufficiently large in that construction, the constants $\Lambda,E_0$ are fixed. The integer $U_1$ must have nonzero units digit and digit sum $d''-d'$. This realizes an $n$ in the stated interval for **each** large $h$. Indeed start with $\lfloor0.72 D\log_b h / b^{\Lambda+t}\rfloor b^t$ where $t=\lfloor\log_b(D\log_b h)\rfloor-\Lambda-3$. There are at most four leading digits. Fill in the remaining prescribed sum with fixed low digits including a units digit one. For $d''-d'>4D+1$ this fits for all large $h$. The leading rounding error is at most $0.001D\log_b h$, and the congruence for $Dn$ is automatic. The inequalities $U_1 b^\Lambda=O_b(n)$ and $U_1 b^\Lambda+b^\Lambda<S$ hold.

Second, take the outer boundary of this inner placement to be
$$
            X=U_2 b^\theta S^2,\qquad D\theta=S-Dn-C+1-d'.
$$
The prefix $U_2$ only needs nonzero units digit and digit sum $d'-d$. Since $\theta+2n=o(h)$, start $U_2$ with $z b^{h-\theta-2n}$ for a fixed terminating base-$b$ number $z$ strictly between $k-1+0.45/b$ and $k-1+0.55/b$. Take $d'-d$ large enough for this digit sum and a nonzero units digit, and add the remaining digit sum in fixed low positions including a units digit one. Thus $X=zM+o_b(B)$. The effective drifts and the inner meetings within the allowed width after $X$ are unchanged.

Put $Z=X-4S^2$. Take $I_h$ defined by
$$
                       Z+0.16 S^2\le Dr<Z+0.18 S^2 .               \tag{8}
$$
This gives (7) and $T\asymp_b S^2\gg_b h^{1.30}$. Keep the integers with $Dr=Z+iS+x$, $0.02S\le x\le0.04S$. They constitute a positive fraction by counting in each full row with step $D$. For these $r$ choose the physical boundary
$$
                Y_0=V b^\lambda P^2,\qquad D\lambda=P-Dr-C+1-d,
$$
where $V$ is the repunit of length $d-e$. The following interval of width $b^\lambda P^2$ has drift $d$ in offset coordinates. By the carry calculation (7)–(8) of NestedPlacements, the first offsets beyond $Y_0$ of all the points $Y_0-\tau P-1-w$ in the finite early list are
$$
                         Dr+(\tau-1)S+O_b(n) .
$$
Indeed the intermediate arguments stay inside $[Z,Z+S^2)$ where the digit sum is $S+O_b(n)$, since there are only boundedly many steps. All offsets lie in rows $i'\in[0.15S,0.19S]$ with low digit block $x'\in[0.01S,0.05S]$ and physical label as prescribed at drift $d$.

They necessarily join the inner table. In the block at $Z$ the depth starts at $S-1-x'$ and the coefficient is $C+3$. Unless already held, at $jQ_0$ for $j=\lceil(i'+\alpha)/Q_0\rceil$ the depth is at least $0.94 S$ by retention. There have been at least $\alpha$ steps, so the phase is stable. Remove $jQ_0$ in time and $\lfloor0.90 b\rfloor Q_0$ in position. Since $j\le0.20b$, the coefficient is at least $g_i+4$ on every possible orbit by (1). The lower test in LastReset, Section 2, applies also at these larger coefficients by the translation in FractionalTracking or NextFastTable. It forces a hold well before the block ends. The hold is later than $(\Delta+3)Q_0+n^3$ by (5), so the translated delayed bound at $c$ of LaunchRectangles, Section 3, gives an acceptable arrival in block two. This argument uses only the late-hold case there, including if $N=1$. Thus the inner list is reached and merges. These meetings fit inside the prescribed width after $Y_0$ since the constructed offsets are $O_b(X)=O_b(r)$. This proves the placement assertion.

## 4. Where a failed path must hold

Suppose two paths at drift $e$ never meet. At any of the usable placements at least one path misses the list. Read the blocks $j=N+2,\ldots,3$ on that path. Exactly as in UnitWeights, Section 4, in each such block its last hold must occur at an input clock $t_*$ satisfying
$$
                    jQ<t_*<(j+C-a_i)Q ,                             \tag{9}
$$
where $i$ indexes the orbit on the unheld portion after that hold. Indeed $W-L_i\ge1$ covers the first delayed comparison at $a_i$. The indices $i$ advance by one in chronological order since the next block has a single hold. No particular residue of $Q\bmod\ell$ is needed here. In particular no such index has $a_i=C$.

Suppose some such row has the passage test at $g=g_{i-1}$. Put
$$
 \begin{gathered}
           t_*=s_0 Q+\tau,\quad 0\le\tau<Q,\qquad
           A=C+j-s_0=a_i+m+1,\quad 0\le m<\Delta ,\\
                  1\le A-c\le\Delta,\qquad
                  d_*=g-A-4\in[0,\lfloor0.60 b\rfloor-4] .
 \end{gathered}
$$
We claim
$$
                       (A-c+1)R<\tau<Q-R .                         \tag{10}
$$

First observe the depth at clock $s_0Q$, taking the pre-hold value if necessary. Remove time $(s_0-1)Q$ and position $JQ$ with $J=g-A-1$ on the last nonnegative excess through that observation, after any earlier hold. As in [EarlyRelease, Section 3](EarlyRelease.md) this gives coefficient $g$ and orbit $\mathcal P_{i-1}$. The removed clocks are multiples of $Q$. The time available in this chart is $bR$ and the translated target is $(b-J)Q$. By (5), $J\ge5$, so the target's allowed deadline $(b-J+1)R$ is strictly before the observation. If already present at this translated origin with excess greater than $Q/20$, the passage test forces an earlier hold on this very portion, impossible. A fresh crossing or smaller entry gives the small case of FastDelay, since the high alternative at $bR$ is above the target. If there has been another hold, use just the last portion after its reset. Consequently the depth is at most $(J+2+0.30 b)Q$.

At $(s_0+1)Q-R$, if the last hold is still pending, remove time $s_0Q$ and take $J=g-A$. There are $b-1$ fast cells. The identical argument gives the same bound with the new $J$. In either case the gap to $P$ is at least $(0.10 b+A-c-2)Q$. It cannot be closed even in $(A-c+1)R+1$ further steps. On a nonnegative portion after removing $s_0Q$ in time the coefficient is $A\le g$. Use the weak weight of FastDelay on that $Q$-interval for positions in units of $P$. The required mass in first-digit units is at least $0.959\lfloor0.10 b+A-c-2\rfloor$, while the available mass is at most $A-c+3+o(1)$. The former is strictly larger by (5). At the right end use just the remaining $R$ clocks. A fresh crossing or reset only lowers the available starting height. This proves (10), including the update from an input exactly at the observation.

## 5. A bounded list of possible translations

After the hold take clock origin $s_0Q$. As in EarlyRelease, (6), the exact depth up to $Q$ obeys
$$
 \begin{array}{ll}
              z'=F(z)+A-s(t)&(z\ge0),\\
              z'=z+Dr+A-s(-1-z)-s(t+1)&(z<0).
 \end{array}                                                       \tag{11}
$$
The post-hold depth is $O_b(r)$. On each nonnegative run removing $(A-c+1)R$ in time gives coefficient $c-1$, so every positive height is $O_b(r)$ by ExactFloor. Each deficit through $Q-1$ is at most $Dr+o_b(r)$ by complementation at $Q-1$ as in [NestedHolds, Section 3](NestedHolds.md).

Use the last $d_*+3$ words of length $M$ on clock $t+1$, ending with the input $t=Q-2$. By (10) these all fit, with at least $r^2$ earlier inputs. More explicitly put
$$
              t+1=U'M+i',\quad U'=b^{r-1-h}-1-v,\quad
                   v=d_*+2,d_*+1,\ldots,0,\quad 0\le i'<M .
$$
Write $w=kM+z$. The ordinary coefficient in these words is
$$
          Dr-Dh-k+1+A-s(U')=b-k+A+v=g-d,\qquad d=d_*-v .
$$
Here $0\le v<b-1$, so $b\nmid U'$. Thus (11) gives precisely [LastReset, (2)](../comparison/LastReset.md) including the clock-zero reset, using $s(U'M-1)=s(U')-1+Dh$ and (7). The phase $w-i'+g-d-1$ agrees with $z-t+A-1$ on the stable cycle. The shift by $U'M-1$ places it on the **preceding** orbit. At the first word $L/2\le w\le kM+2Dh$. For the lower bound use the deficit bound and $r\asymp_b M$. For the upper bound, over the preceding $r$ clocks the costs in (11) are $Dr-O_b(h)$, ending any inherited nonnegative string from height $O_b(r)$ in bounded time. Fresh nonnegative heights immediately fall, and for the last fixed number of inputs the costs are at least $Dr-Dh-O_b(1)$ by complementation. These estimates are uniform over (8).

Consequently for fixed $h$, over all usable $r$ and all the possible failing rows under consideration,
$$
          W'=kM+z(Q-1)\ \in\ \mathcal W_h,\qquad
        |\mathcal W_h|=O_b(1),\qquad M-o_b(M)\le W'<kM .
$$
Take the union of the sets in LastReset over all the passing orbits and indices. This set is defined **before** choosing a good $r$. The last input of (11) is negative. Using $s(Q)=1$ gives exactly
$$
                   v'=z(Q)=F(W')-L+A
                             =Dr+F(W')-Dh-k-kM+A .                  \tag{12}
$$
In particular $0.2B<v'<bM$ for all sufficiently large $h$. At the original clock $(s_0+1)Q$ the phase is back on orbit $i$, with coefficient $A-1=a_i+m$ on the remaining ordinary segment.

## 6. One height works for every candidate

Over $I_h$ each translation in (12) with $W',A$ fixed is an arithmetic progression of step $D$ in an interval of length $O_b(T)$ with logarithm of its upper endpoint $O_b(h)=o(T)$. All values are positive, by (7) and the bounds on $\mathcal W_h$. By Section 2, at most $o(T)$ of the integers $r$ can give an exceptional start for any fixed translation and admissible orbit and $m$. This remains true when the translation depends on $h$ because the local estimate holds on **every** sequence of such intervals. There are boundedly many choices, so their union still costs $o(T)$. Section 3 leaves a usable $r$ avoiding every exception. At that height the earlier failure argument applies to either of the two paths that may miss the table.

For a row with the passage test, use (6) from (12) at $V=Q$, $d=b-s_0-1>m$. The height is much smaller than $Q$, and the comparison remains nonnegative. The physical path has no later hold, so it obeys this comparison through the endpoint. Its final depth is at least
$$
                  (d-m)Q-O_b(r^4)=(b-j-C+a_i)Q-O_b(r^4).
$$
This gives an offset at most $(j+\Delta)Q+O_b(r^4)$ in block $j-1$, strictly inside the accepted left entrance of LaunchRectangles, (9). This contradiction proves the theorem.

Finally each failing preceding orbit must have a hit at its first speed-$b$ coefficient, since otherwise FastDelay gives uniform success. Its coefficient is at least six by PhaseCharge and at most $L_{\rm low}+2$ by [AdjacentFast, Section 1](../comparison/AdjacentFast.md). Condition (3) is impossible. If $\gamma_j\ge\gamma_{j+1}+2$ for two occurring indices, then $\gamma_{j+1}\le L_{\rm low}$ and the actual hit there supplies the passage test at $\gamma_j$ by AdjacentFast, Section 2. This proves (4), including the closing edge when all orbits occur. $\square$

The [checks](verify_last_reset.py) test the constants, word translations, choice of prefixes and endpoint correction. They do not assert the coefficient or common exit hypotheses in (1).
