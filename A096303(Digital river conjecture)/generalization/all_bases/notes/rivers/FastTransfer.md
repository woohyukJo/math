# Moving a successful interval to another phase at speed $b$

Fix a sufficiently large $b$, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$. Fix one minimal orbit $\mathcal P$ of size $u$ in a stable nonzero cycle of length $\ell\ge b^{3/4}$, and its first exact coefficient $g$ at speed $b$ as in [FastRecords](../comparison/FastRecords.md). Write $\sigma$ for doubling.

A launch at $g$ is the ordinary rule $x'=F(x)+g-s(t)$ with $x-t+g-1\equiv2^t p\bmod D$, $p\in\mathcal P$. Success means an infinite nonnegative continuation with $x(t)/t\to b$. At a power $P=b^n$, $T=P/b$, our desired interval is
$$
                    3T\le x(t_0)\le0.01P,\qquad t_0=0,1,2 .         \tag{1}
$$
Let $\mathcal S_n$ be the set of parameters $p$ for which **every** such launch succeeds. Define $\mathcal E\subseteq\mathcal P$ by the stabilized list at $g$: include every tag with a miss or a hit of strictly positive lead. The unaccounted possibility is a tag with only hits of lead zero.

Call $h$ regular if [ThreeCrossings](ThreeCrossings.md) and [PositiveWraps](PositiveWraps.md) hold at that height on this orbit. Put $M=b^h$, $Q=M/b$, $H=Dh$. We require that $h-1$ is itself in (6) of PositiveWraps at a regular height; it suffices that the signed agreement of Section 4 there hold at $h-1$.

**Theorem (hand proof candidate).** For all sufficiently large such $h$ which are also regular, there is a set $\mathcal N_h$ in $[0.83 M,0.86 M]$ of at least $\delta M$ integers, with an absolute constant $\delta>0$, such that
$$
           \boxed{\qquad
                \sigma^{-T}(\mathcal S_{h-1}\cup\mathcal E)
                       \ \subseteq\ \mathcal S_n,\qquad
                 T=b^{n-1},\quad n\in\mathcal N_h .
                   \qquad}                                         \tag{2}
$$
Before removing $o_h(M)$ exceptions the set of choices consists of at most $b^2$ integer intervals independent of the orbit. Every $n$ is also in (6) of PositiveWraps at $h$. In particular any fixed progression of $n$ gets its proportional share up to $o_h(M)$, where $b$ is fixed for this limit. The same choices work for any fixed collection of orbits satisfying the hypotheses at the same $h$, using the coefficient $g$ of each orbit.

The mechanism is a controllable output at clock one of a new ordinary launch. We will also give a version without the shift of parameters, for a launch starting late relative to a position pivot.

## 1. An ordinary continuation from a fixed record

First, every $p\in\mathcal E$ has successful starts of density one on its progression at clock one. For a miss this is [FastRecords, Section 4](../comparison/FastRecords.md). For a positive lead $(\tau,w_*)$ apply the signed transfer of that note with spatial order $N$, clock order $N-1$. The step following the hit and the remaining negative inputs to the deadline have deficits
$$
 \begin{split}
       V_0&=X-D-2-g-F(w_*)-s(\tau-1),\qquad X=DN,\\
       V_{j+1}&=F(V_j)-D-g-s(\tau-2-j)\quad(0\le j<\tau-1).
 \end{split}
$$
These are $X+O_b(\log N)$ by the fixed lead. At clock one the position is $-1-W$ with $W=F(V_{\tau-1})-X+1-g$. When $W\ge0$, at clock two the position is $X+g-3-F(W)$. It is an ordinary successful input at that clock. Indeed this height is $X+O_b(\log N)$, and the proof in FastRecords, Section 4, protects it against any negative output through clock $C_b N$ by the reverse bound. A later new entry would have height $O_b(N)$ and be excluded from the required next record by the first property in Section 1 there. The stabilized transfer supplies that record at every sufficiently large order. The ordinary launch thus reaches it with polynomial entry and continues successfully.

The two changes of variable in [LocalLaunches, Section 1](../comparison/LocalLaunches.md) now apply with $V_\tau=F(V_{\tau-1})$, $u_0=1-g$ and $u_1=g-3$. They allow any fixed additive terms in the finite updates. The discarded set $W<0$ has density zero. The image-gap argument of that note followed by agreement of nearby inputs at clock two gives density one for successful clock-two starts. The preimage under $F(x)+g-1$ gives the claim at clock one. These steps use the digit and meeting estimates for finite initial runs only. The criterion for success after a meeting is supplied by the speed-$b$ continuation just proved.

We will also use a uniform implication at $(T,P)$. A successful ordinary launch at $g$ from clock one with height $\le n^{12}$ gives a stabilized record at $(T,P)$ when $n$ is sufficiently large, even if the launch varies with $n$. Indeed otherwise a gap larger than $(n-1)^5$ gives delayed crossings in the next period, and the argument of FastRecords, Section 3, leaves a fixed fractional gap by $bT$. One can use a fixed multiple of $(n-1)^{12}$ in the entry for this purpose: the first cell cap applies since the entry is smaller than $P/20$, and the last-cell projection then has the prescribed polynomial entry. Alternatively all uses below have entry $O_b(n)$, which already fits the original cutoff.

## 2. A late crossing at the larger scale

Fix an integer $k$ in either range of ThreeCrossings, and $n$ satisfying
$$
                  0.008M\le L=H+k+kM-Dn\le0.009M .                 \tag{3}
$$
In particular $M\asymp_b n$. Take an ordinary trajectory at $g$ at the larger scale. Suppose it first attains $P$ at a clock in
$$
                            [0.62T,T-T/b]                           \tag{4}
$$
from below, with the prescribed phase, without a preceding sign loss. Every launch in (1) satisfies (4). Indeed its first attainment cannot be earlier by [TightSpeed, (1)](../comparison/TightSpeed.md). For the upper bound remove $2T$ in space until the hit. The comparison has coefficient $g+2$ with signed order $n-1$ below this pivot. By [FastBracket](../comparison/FastBracket.md) at target $(b-2)T$ it hits by $(b-2)T/b+1$, with no lower chart exit. This uses $g\ge f$ there and includes initial clock two.

Write $z=x-P$ after the first attainment. This is the signed comparison of order $n$ at coefficient $g+1$. The positive parts remain $O_b(n)$ through $T$: remove $\lfloor0.62 b\rfloor T/b$ from the clock, giving coefficient below $a_0$, and use [GrowthEquivalence](../comparison/GrowthEquivalence.md) from each fresh crossing. The negative parts have magnitude at most $Dn+o_n(n)$ by the reverse estimate of [AnyStride](../comparison/AnyStride.md) with clock $T-1-t$. These estimates also validate the digit chart. The final $n^2$ inputs fit after the hit.

On the last $1+\lfloor0.005 b\rfloor$ blocks of length $M$ set $w=kM+z$. These are clocks $t=UM+i$ with
$$
                U=b^{n-1-h}-1-j,\qquad 0\le i<M .
$$
By the computation in [ShortHorizons, (7)](ShortHorizons.md),
$$
                 Dn-H-k+g+1-s(U)=g+b-k+j .
$$
Thus we have exactly (1)–(2) of ThreeCrossings, with the required phase, and the initial input is in $[0.006M,kM+2H]$ by [PositiveWraps, Section 4](PositiveWraps.md). This use needs no bound $g+b\le1.24b$: the consecutive coefficients are supplied directly by the displayed equality. The bounds just before these blocks used to verify the initial chart require only fixed coefficients at fixed $b$.

For the final value $W=w(T)$ we have $0<W<kM$ in both cases. In particular $z(T)<0$. At the next clock there is the exact identity
$$
                   x(T+1)-P=F(W)-L+g .                             \tag{5}
$$
Indeed $s(P+z)=Dn-s(-1-z)$ on negative $z$, $s(kM-1-W)=k-1+H-s(W)$ and $s(T)=1$.

If (5) is a successful ordinary launch at **clock one** at $g$ and is $O_b(n)$, then the original launch succeeds. On $[T,2T)$ subtract $P$ in position and $T$ in time starting at $T+1$. The ordinary comparison is exact up to the first attainment of the next spatial target or the deadline, since both prefixes add. The record at $(T,P)$ in these coordinates gives the correct record at $(2T,2P)$ globally. Its tag is in the same orbit and the signed continuation at subsequent aligned cuts is precisely the one in FastRecords, Section 3. Thus it yields an infinite continuation at speed $b$ in the original coordinates. This applies equally to an early hit, a hit of lead zero or a miss. There could have been no previous hit of $2P$ by the bounds after the first hit in (4).

## 3. Varying the transfer by an integer translation

Use $0.84b\le k\le0.85b$. Take
$$
     Z=jQ,\quad 0.0083 b\le j\le0.0087 b,\qquad
     L=Z-X,\qquad 0.001Q\le X\le0.002Q,\qquad X\equiv j-2k\bmod D .
                                                                    \tag{6}
$$
All parameters here are integers. These data give an integer $n$ by (3). Fix $k,j,h$ and vary $X$. We claim that for a given phase $\pi=\sigma^T p$ at clock $T$ the position $W$ in (5) has **a single value $W_\pi$ independent of $X$**, and
$$
                W_\pi=Z+O_b(h),\qquad
                x(T+1)-P=X+c_\pi,\quad
                     c_\pi=F(W_\pi)-Z+g=O_b(h).                    \tag{7}
$$
For the asserted independence we fix the phase at the cut, allowing the earlier normalized parameter to vary with $T$.

In the last $M$ clocks of Section 2 the coefficient in (1) of ThreeCrossings is $A=g+b-k$. A hit of $kM$ occurs between $(k-3)Q$ and $kQ+1$ and there is only one wrap. Immediately after the wrap the input is $L+O_b(h)=Z-X+O_b(h)$. In the rest of this paragraph use clocks local to that block. Above $Z$ remove $(k-3)Q$ in time and $Z$ in position, obtaining upper coefficient
$$
                  A-(k-3)+j=g+b-2k+3+j<a_0
$$
by a fixed fraction of $b$ at these digits. The entry is polynomial, so every nonnegative excess remains $O_b(h)$ by GrowthEquivalence.

We check that $Z$ is indeed attained by $(k+3)Q$. If not yet attained by $(k+2)Q$, retention on the complement below $bM$ gives position at least $Z-0.003Q$ there. With $V=Q/b$ remove the spatial pivot $Z-\lfloor0.04b\rfloor V$ and clock prefix $(k+2)Q$. Up to attainment, the new coefficient is
$$
       A+j-1+b-\lfloor0.04b\rfloor-(k+2) .
$$
The remaining target is $\lfloor0.04b\rfloor V$. The initial excess is nonnegative and the spatial digit addition before this target is exact. On falling slightly below the pivot the local signed order is $\log_b V$ as its multiplier has nonzero units digit. The coefficient lies between $0.72b$ and $0.85b$, so the signed lower test of FastBracket forces the target by its own fast deadline or at most one clock later. This fits before $(k+3)Q$. On any later fall below $Z$, a deficit $Z-1-w$ is $O_b(h)$ by AnyStride: the entry has that size and the reverse coefficient, complementing below $M$ in time, is $1+D-j-A$ while the deficit is below $Q$.

On the last $Q$ clocks remove $Z$ from position and $M-Q$ from time. The coefficient is $A+j-D=g+1-k+j<a_0$. The signed order and the clock length exponent are both $h-1$. The input has magnitude $O_b(h)$. The normalized phase for this last comparison is determined by $\pi,k,j,h$, since $W-T+g-1+P-kM$ gives the phase at $T$ and $P\equiv T\equiv1\bmod D$. Equivalently, at the final cut the phase is $W-k+g-1\bmod D$. All time translations are by powers or multiples of powers preserving $\mathcal P$. By the assumption on $h-1$ and PositiveWraps, Section 4, the signed endpoints agree at each such phase. This proves (7).

## 4. Passing all the phases in (2)

For each $\pi$ the value in (7) has precisely its prescribed progression at clock one:
$$
                            X+c_\pi+g-2\equiv2\pi\bmod D .
$$
At every $\pi\in\mathcal S_{h-1}$ it is in the successful interval (1) of the smaller order, since $3Q/b<0.001Q-O_b(h)$ and $0.002Q+O_b(h)<0.01Q$. At every $\pi\in\mathcal E$ it is successful by Section 1 except for $o_h(Q)$ choices of $X$ in the specified progression. The constants $c_\pi$ may depend on the smaller height but are $o_h(Q)$. The negligible count follows by counting all exceptions up to $Q$ at this fixed base. There are only finitely many phases and digit choices, and we first take $h$ to infinity. The successful inputs are $O_b(n)$ by $M\asymp_b n$, so Section 2 proves (2).

It remains to check the size and distribution of the set of orders. For each $k,j$, (6) gives consecutive $n$ in an interval of length $0.001Q/D+O(1)$. At different $j$ these are disjoint by the spacing $Q$ in $Z$, and at different $k$ by the spacing $M+1$ in (3). There are at least $0.009 b$ choices of $k$ and $0.0003 b$ of $j$ at large $b$. Thus one may take, for example, $\delta=10^{-10}$ after the deletions. These intervals lie in $[0.83M,0.86M]$ and in (6) of PositiveWraps. This proves the theorem. $\square$

## 5. The shorter digit

If $\mathcal S_{h+1}=\mathcal P$ and $h$ is regular, take $0.30b\le k\le0.31b$ with (3). Then at every sufficiently large such $h$ **every** ordinary trajectory obeying (4) succeeds. Indeed the three-hit assertion gives
$$
             4M\le W\le b^{1-1/50}M,
             \qquad 3M\le F(W)-L+g\le0.01bM
$$
for sufficiently large bases, then large heights. Thus (5) is covered by $\mathcal S_{h+1}$ and the last step of Section 2 applies. This part does not require $h-1$ to lie in any interval of exponents.

The [checks](verify_three_crossings.py) include the dependence on the phase at the later cut, the last signed order, the variation in $X$, and the ordinary prefix extension. For iteration of (2) see [FullFastIntervals](FullFastIntervals.md).
