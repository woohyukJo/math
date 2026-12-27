# Testing all attainable time differences on one set of exits

Use any base $b\ge2$, $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$, $F(x)=x+s(x)$ and $T_e=F+e$. Fix a nonzero doubling label $\mathcal R$ modulo $m$ of length $\ell$. We allow different numbers of steps at a meeting.

For a fixed integer $A$ take a finite list $E$ of early records $(\tau,w)$, $\tau\ge1$, $w\ge0$, and put
$$
            \chi(\tau,w)=2^\tau(1-A-\tau-w)\bmod m .
$$
Assume these phases lie on $\mathcal R$ and are distinct. In sufficiently large bases the main example is the table of [RankIntervals, Section 1](RankIntervals.md) at $A=C$. We will only need a general finite list.

Join vertices $i,j$ by an edge if, after ordering them by $\tau_i<\tau_j$, some integer $k$ satisfies
$$
         \boxed{\quad 1\le k\le\tau_j-\tau_i,\qquad
                             2^k\chi_i=\chi_j\bmod m .\quad} \tag{1}
$$
Write $\alpha(E)$ for the largest size of a subset containing no edge. We include the **endpoint** $k=\tau_j-\tau_i$.

**Theorem.** Fix any positive $a_*\equiv1-A\bmod D$. Put
$$
 P=b^h,\quad H=Dh,\quad J_h=P+H-A,\qquad
         S_h=A_{\mathcal R}(a_*,(J_h-a_*)/D)
$$
using the natural exit sets of [NaturalRanks](NaturalRanks.md). Let $B=b^{(J_h-a_*)/D}$. For a natural density-one set of heights $h$, the members of $S_h$ whose paths have visited a listed point
$$
                                B-\tau_i P-1-w_i \tag{2}
$$
come from an independent set of the graph, and hence number at most $\alpha(E)$.

Suppose $q$ pairwise disjoint orbits exist at drift $e<a_*$ on this label. Then for a density-one set of heights at least $q-\alpha(E)$ different members of $S_h$ have **no** listed predecessor (2) in the natural test. Thus if the heights on which the list covers every natural input have **positive upper density**,
$$
                                 q\le\alpha(E). \tag{3}
$$
It suffices for coverage to hold at unbounded choices of fixed $a_*$ in the specified residue, with positive upper density for each, to bound the number of classes at every drift by (3). The choices of $h$ may depend on $a_*$. In particular a complete graph gives coalescence under this coverage condition.

This replaces the sum of interval lengths in RankIntervals by one graph on the **same** vertices. A separate drift may be used to exclude each edge. No hypothesis of positive density is needed for the density-one restriction on the listed part of $S_h$.

## 1. Disjointness for a growing family of drifts

Fix any $C_1>0$. For all but a density-zero set of $h$, distinct members of $S_h$ stay disjoint, through their respective first exits at $b^{(J_h-d+1)/D}$, for **every**
$$
    a_*+1\le d\le C_1\log(2+h),\qquad d\equiv 2-A\bmod D . \tag{4}
$$
Indeed take $N\le h\le 2N$ and $X=\lfloor b^N/2\rfloor$. All these $J_h$ lie in $[X,b^{\lfloor X/(3D)\rfloor}]$ for large $N$, and are strictly increasing. For sufficiently large bases the last assertion of [LinearExits](LinearExits.md) with $\gamma=1/2$ applies. Each drift in (4) costs $O(m)$ exceptions in this whole interval, and their union costs $O_{b,C_1}(\log N)$. Summing over dyadic intervals proves the claim, even with $O_{b,C_1,a_*,A}(1+\log^2 H_0)$ exceptions through height $H_0$.

For an arbitrary fixed base use the same fixed-domain proof with initial domain bound $b^{3N}$, larger than all $J_h$ in the interval. At drift $d-1$ the first child gives natural inputs for the second child, of drift $d$. The first exponent $k=(J_N-d+1)/D$ has $k\asymp_b b^N$. To bound the natural rank at $(d,k-1)$ take $P'=b^l$ the least power above $(2C_1+10)\log(2+2N)$, $d'=P'-Dl-30D$, $u=2l+2$. By [SparseClocks](SparseClocks.md), $R(d',u)\ll_b l^{57D}\log(2+l)$. Now $d'-d\ge3$ for all large $N$, $u+d'-d<k-1$ and $\psi^3(u)>k$ with $\psi$ of NaturalRanks, since $b^u\ge(\log N)^2$. Propagation gives the same rank bound at $(d,k-1)$. Hence the total exceptional count in the dyadic interval is at most
$$
             O_{b,C_1,A}(\log N\,(1+\log\log N)^{57D}
                                 \log(2+\log\log N))=o(N) .
$$
This proves the stated density in every base.

The use of one fixed domain for the long range is essential. A separate exceptional set for each dyadic interval **in $J$** would give no information on this exponentially spaced sequence.

## 2. The endpoint of the lag interval

We isolate a fact at any fixed radix. Suppose
$$
 V_0(X)=X+v_0,\qquad V_{i+1}=F(V_i)+v_{i+1}
$$
with fixed integer shifts, and similarly for $W_i$. Take the same fixed number $q$ of updates in the two computations. The differences $W_q(X)-V_q(X)$ are tight for uniform $X\in[1,M]$ as $M\to\infty$. Here tight means that the upper limiting fraction outside $[-K,K]$ tends to zero as $K$ increases. Moreover if the two values agree modulo $m$ throughout a fixed positive-density progression, then at any fixed nonnegative drift $d$ they meet at equal times for relative density one on that progression. One may require the additional number of steps to be at most $\log(2+X)$.

For tightness use induction. Initially the difference is constant. If the current difference is bounded by $K$, the difference at the next step is bounded outside the event that $V_i$ is within $K$ of a multiple of $b^l$ for a chosen fixed $l$. Indeed on the complement only the last $l$ digits can change and their contribution to the difference is at most $Dl$, plus the bounded shifts. The event has limiting upper proportion at most $(2K+1)/b^l$ by [TypicalLaunches, Section 1](../comparison/TypicalLaunches.md) for a fixed number of updates. First choose $K$ for the required tail and then take $l$ large. The bounds pass to any fixed progression. Finitely many initial inputs where an update is undefined are immaterial.

For each bounded difference divisible by $m$, the equal-time meeting from $v$ and $v$ plus that difference holds on a density-one set of $v$ by the nearby-start argument there, applied to the constant shift $d$. For fixed time budget $n$ the limiting failure bound there tends to zero as $n$ increases. Thus the exceptional set with a growing budget, for example $\tfrac12\log(2+v)$, has density zero. Its preimage under $V_q$ has density zero by TypicalLaunches, Section 2. Since $V_q=X+O_b(\log(2+X))$ for fixed shifts, the new time budget fits for large $X$. Take the finite union over the bounded differences and then let their bound increase. This proves the fact. It does not condition the low digits on the value of the gap.

## 3. Applying every edge

The last block in the test for $S_h$ has width $P^2$ and drift $P-H-A$ in its own coordinates. For a listed point (2) the first offset beyond $B$ is obtained from
$$
                      H-1-A-F(w_i)-s(\tau_i)
$$
by $\tau_i-1$ updates $x\mapsto F(x)-A-s(u-1)$ for $u=\tau_i-1,\ldots,1$. This is [IntermediateLag, Section 5](IntermediateLag.md). All the offsets are $H+O_b(\log(2+h))$ for the fixed data and have phase $\chi_i$ at every drift in (4). Thus they are distinct.

Write $q_0=\tau_j-\tau_i>0$ at an edge. If $k<q_0$, IntermediateLag supplies, for density one of the heights, some $d$ in (4) giving a meeting with lag $k$ within $O_b(\log(2+h))$ steps. Here $C_1$ is chosen sufficiently large for the finite list, and the drifts tend to infinity on the successful sets in the formulation with a height interval. If $k=q_0$, take the single fixed drift $d=a_*+1$ and append $k$ such updates to the shorter computation. Both lists now have $\tau_j-1$ updates and have equal final phase by (1). Section 2 applied on $X=Dh$ gives the meeting for density one of the heights, with lag $k$.

In both cases the positions remain far below the boundary of Section 1. Taking a finite intersection over all edges and using Section 1 shows that two endpoints of any edge cannot both occur in $S_h$. This proves the first assertion. The lower bound $|S_h|\ge q$ holds for all sufficiently large $h$ by [ExitCertificate, Section 1](ExitCertificate.md), even with $a_*$ fixed since the test width tends to infinity. The remaining conclusions follow. $\square$

## 4. Reading the graph around the cycle

For a full early table, enumerate the phases by $\chi_{j+1}=2\chi_j$ and extend the leads periodically by $\tau_{j+\ell}=\tau_j$. Put
$$
                    f(j)=j-\tau_j,\qquad f(j+\ell)=f(j)+\ell .
$$
For $i<j<i+\ell$ there is **no edge** precisely when
$$
                             0<f(j)-f(i)<\ell . \tag{5}
$$
Indeed the two possible directions in (1) use the least positive lags $j-i$ and $\ell-(j-i)$. Thus an independent set is a subsequence in one turn on which $f$ is strictly increasing with total span less than $\ell$. In particular
$$
 \alpha(E)\le
   \min\left(
      |\{j-\tau_j\bmod\ell:0\le j<\ell\}|,
      \ \max_v\#\{0\le j<\ell:v\le\tau_j\le v+\ell-2\}
       \right).
$$
The first term counts phases at the **early positions**, before passing from (2) to their exits. The second follows since any lead gap at least $\ell-1$ gives an edge. One has $\alpha(E)=\ell$ only for constant leads, by summing the $\ell$ positive integer successive differences in (5) around the circle. For a nonzero label $\ell\ge2$.

Whenever the density hypotheses of [TableIntervals](TableIntervals.md) hold, one can take the **minimum** of $\alpha(E_A)$ over all its coefficients. In particular unequal leads suffice for a table of length two under the coverage hypothesis. In general the test still depends on the actual tables, and the coverage assertion has not been proved for arbitrary bases.

The [integer checks](verify_drift_tests.py) compare both descriptions of the graph, enumerate its independent sets in small examples and check the offset formulas including the endpoint lag.
