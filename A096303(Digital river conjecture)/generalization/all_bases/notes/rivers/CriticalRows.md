# At most two repeated rows at the critical upper coefficient

Fix $b\ge3$, $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$ and a physical doubling label $\mathcal R\bmod m$. For the comparison use the **negative** of its stable lift modulo $D$, with all rotations, and take unit stride. Let $a$ and $V=b^v$ be the upper critical coefficient and fastest upper speed from [GrowthEquivalence](../comparison/GrowthEquivalence.md) and [CertifiedSpeed](../comparison/CertifiedSpeed.md).

Fix $0<\gamma<\sqrt{2/D}$ and $D\gamma^2/2<\xi<1$. For large $h$ put
$$
 P=b^h,\quad B=b^{h-v},\quad u=\lfloor\gamma\sqrt h\rfloor,\quad
 N=P b^u,\quad Q=NP,\quad d=P-Dh-a .
$$
Use the **ordinary** rule $T_d(X)=X+s(X)+d$. Enter at
$$
 0\le X_0\le P+C h,\qquad X_0+d\text{ on the indicated stable cycle}, \tag{1}
$$
where $C$ is fixed. Give every input in (1) assigned row one. The convention for later rows is defined below.

## 1. Statement

There are constants $C_b',K$ such that, with
$$
 U=\left\lceil h\exp\left(C_b'\sqrt{\log\log h\ \log\log\log h}\right)\right\rceil,
$$
the following hold for all sufficiently large $h$. Constants can depend on the fixed data.

* On the way to assigned row $N$ there are no skips and at most **two** repetitions. A second repetition requires $X_0\le C_1 hU$ for a fixed $C_1$.
* If there are two, the first is before row $U$ and the second is at or after $B-K$. In particular the two cannot both occur in the long middle range. From $|X_0-P|=O(h)$ even a first repetition must be at or after $B-K$.
* A repetition from a fresh small depth that occurs by row $B$ has a pair of lead and reset depth from the fixed finite set of [CriticalPassages](../comparison/CriticalPassages.md). This applies in particular to any second repetition by that deadline.
* Suppose a path has a repetition at some row $U\le i<N$, or a nonnegative signed offset at any row $U\le i\le N$. Then its first exit through $Q$ is at step $N-1+R$ with offset in $[0,P^\xi]$, where $R$ is its total number of repetitions.

Section 4 gives one physical placement for all these exits. At most $|\mathcal R|$ points suffice there, with an explicit correction of the phase by $R$. Paths that do not qualify for the last assertion must follow a single uninterrupted negative comparison on the remaining rows. We give a lower bound on their depths in Section 3.

## 2. Timing the repetitions

Write $X=iP+y$ with $-P\le y<P$ and use the next tentative row $i+1$. The two formulas are
$$
 \begin{aligned}
 y'&=F(y)+Du-a-s(N-1-i) &&(0\le y<P),\\
 w'&=F(w)+a-s(i-1),\qquad w=-1-y,\quad w'=-1-y' &&(-P\le y<0).
 \end{aligned} \tag{2}
$$
If $w'\ge P$ keep row $i$ and set its new depth to $w'-P$. This is a repetition. A tentative $y'\ge P$ would give a skip. Sign changes give entries of magnitude $O(h)$, as does each reset. Positive portions start at $O(h)$ and stay below $P^\xi$ by the decreasing estimate [AnyStride, (9)](../comparison/AnyStride.md) as in [BroadRows, Section 3](BroadRows.md). A negative input cannot skip a row, so the rules remain valid up to row $N$. Each step advances the physical position by more than $P/2$ for large $h$, ensuring eventual progress through the rows.

On a negative portion set $t=i-1$. The invariant is
$$
 w-t+a-1\equiv-(X+d)\pmod D .
$$
It follows directly from the coordinates, including after a repetition. On consecutive negative inputs with the usual row advance this is exactly the phase condition for the comparison. A repetition has tentative output at comparison clock $i$.

After any entry of depth $O(h)$ at a clock $t\ge U-1$, the depth stays $O(h)$ on that portion by [GrowthEquivalence, (3)](../comparison/GrowthEquivalence.md), taking $C_b'$ sufficiently large. We choose the implied entry constant to include all sign changes and resets. Thus a repetition in row $i\ge U$ precludes every later repetition.

A fresh negative portion entering at depth $O(h)$ at any earlier clock that leads to a repetition by $B$ gives a first passage of $P$ by $B$. Its lead $B-i$ and reset $w'-P$ belong to the fixed finite bound of CriticalPassages. Consequently every such repetition from a fresh depth is at or after $B-K$, also if it occurs later than $B$. We have $U\ll B-K<N$. A repetition before $U$ can only be on the initial negative portion with arbitrary inherited depth. There can be just one of these. Moreover to have such a repetition the initial depth $P-1-X_0$ must be within $O(hU)$ of $P$ by the one-step digit bound. This proves all the time and number assertions.

## 3. Exits and the remaining uninterrupted portion

After a nonnegative offset at a row $i\ge U$, or after a repetition there, all subsequent negative portions have depth $O(h)$ by Section 2. In the last $h^4$ input rows,
$$
 s(i-1)=D(h+u)-s(N-i),\qquad s(N-1-i)=O(\log h).
$$
Since $Du-a\gg\log h$, no negative input, even of arbitrary depth below $P$, can repeat there. Every nonnegative offset stays nonnegative, and every negative depth of size $O(h)$ decreases by at least $Dh/2$ while nonnegative as a depth. This proves $0\le y_N\le P^\xi$ under the stated alternatives, including when the first nonnegative offset occurs very late. Earlier assigned rows have positions below $Q$. Counting the ordinary advances and the repetitions proves the first exit assertion.

Here is a further restriction on an orbit missing both alternatives. Put
$$
 W=b^{h-\lceil C_2\sqrt{h\log(2+h)}\rceil},
 \qquad T=\lceil W\exp(C_3\sqrt{\log h\ \log\log h})\rceil
$$
with sufficiently large fixed constants. On every row
$$
 T\le i\le N-P \tag{3}
$$
its depth is greater than $W$. Indeed the portion from $U$ to $N$ is uninterrupted and negative. At an input in (3) with depth at most $W$, the late estimate (3) of GrowthEquivalence would confine the remainder to $O(W)$ since $i-1\ge U_0(W)$. Take a power ceiling strictly above that bound. By [SquareRootReturn, Section 4](../comparison/SquareRootReturn.md) the increasing comparison below this ceiling cannot survive a complete terminal word ending at a multiple of the required clock power. Both that power and the word length are at most $P/b$ for large $C_2$. Choose the first such multiple at least one word length after clock $i-1$. It is no later than $N-1$ since $2P/b<P$. This contradiction proves (3).

## 4. Realizing one meeting test at a fixed external drift

Fix $e\ge0$. Choose $d_*\in[P/3,P/2]$, $d_*\equiv d+1\bmod D$, by [SingleDrift](SingleDrift.md) as in [BroadRows, Section 5](BroadRows.md). There is one time $n_*\le P$ at which inputs in $[0,P^\xi]$ at drift $d_*$ coincide precisely for equal initial phases modulo $m$. Use
$$
 l=(d+1-d_*)/D,\qquad
 Y=(A b^l-1)Q,\qquad Z=Y+Q
$$
with $A$ a repunit of length $d_*-e$. Then the effective drifts in the blocks starting at $Y,Z$ of widths $Q,b^l Q$ are $d,d_*$. All the steps of the second comparison fit there by digit length. Thus for any two entries satisfying the last assertion in Section 1,
$$
 \begin{aligned}
 &T_e^{\,N-1+R+n_*}(Y+X_0)
   =T_e^{\,N-1+\widetilde R+n_*}(Y+\widetilde X_0)\\
 &\hspace{13mm}\Longleftrightarrow\quad
 2^R(X_0+d)\equiv 2^{\widetilde R}(\widetilde X_0+d)\pmod m .
 \end{aligned} \tag{4}
$$
This controls the actual lag by at most two for these meetings. Failure of the congruence excludes only the indicated times.

Every fixed finite collection of earlier starts on the label enters the first block in the range (1) for all large $h$ when $C$ is sufficiently large. Indeed the total digit length is $O(P)$, so no earlier step can skip the preceding block of width $Q$. Its prefix has digit sum one less than the prefix at $Y$, yielding entrance offsets at most $d+D(2h+u)=P+O(h)$. The phases are stable by then. A failure to reach the at most $|\mathcal R|$ targets from (4) forces the uninterrupted portion in Section 3. This argument leaves open how to exclude those portions and how to identify distinct corrected phases. $\square$

The [finite examples](verify_critical_rows.py) check the row bookkeeping, sign, lag and entry into the second block. They use illustrative parameters without asserting that the finite scales or coefficients realize the asymptotic thresholds.
