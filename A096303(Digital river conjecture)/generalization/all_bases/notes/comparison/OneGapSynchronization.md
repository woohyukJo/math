# Synchronization after a delayed release at speed $b$

Let $D=b-1$, $s=s_b$ and fix a nonzero stable doubling cycle on the comparison side. Use $a_0,C,\omega$ from [SpeedEnvelope](SpeedEnvelope.md) and [RaisedCoefficient](../rivers/RaisedCoefficient.md). In particular
$$
 \omega=1-U-a_0/b\gg(\log b)^{-2},\qquad
 (C-a_0)/b=o(\omega),\qquad |c|\le b/5 \quad(a_0\le c\le C).
$$
Write $A=b+c$, $E=b^k$, $Q=E/b$. Each assertion holds for sufficiently large $b$ and then all sufficiently large $k$ at that base. The [speed-$b$ table](SpeedBRecords.md) accepts a polynomial initial height. We will reach that table from a **positive fraction of the spatial period** in four periods.

**Theorem.** Consider the exact comparison
$$
 y'=y+\sigma_n(y)+A-s(t),\qquad
 y-t+A-1\equiv 2^t p\pmod D,\qquad n\ge k+1,                        \tag{1}
$$
where $\sigma_n(x)=s(x)$ for $0\le x<b^n$ and $Dn-1-s(-1-x)$ for $-b^n\le x<0$. The initial phase $p$ belongs to the cycle. If $y(Q)<0$, assume also $Dn\le\omega E/32$. Suppose that at clock $Q$,
$$
                        -5Dk/4\le y(Q)\le\omega E/16.              \tag{2}
$$
From this clock take the first hit of $4E$. It occurs at $5Q-\tau$ with height $4E+w$, where $(\tau,w)$ is precisely the unique positive-lead record at coefficient $A-1$ and tag $2^{5Q}p$. Thus any two realizations of (2) with the same phase at the same scale meet by $5Q$. The bound is uniform in this range of signed orders, including $n=k+m$ for every fixed $m\ge1$ at the given base.

The result also holds if only the ordinary rule is used and $y(Q)\ge0$. For a release from below zero before clock $Q$, a fall back below zero after the first release satisfies the lower bound in (2) automatically. Indeed a fresh deficit $r=-1-y$ enters at most at $D(k-1)+O_b(1)$ and then satisfies
$$
           r'=F(r)+1-A-D(n-k+1)-s(Q-1-t),\qquad F(r)=r+s(r).
$$
The fixed-base reverse estimate of [AnyStride, (2)](AnyStride.md) gives the assertion, uniformly in $n\ge k+1$ by using the largest coefficient. In particular, on a family with $\omega$ bounded below, the theorem applies as soon as the upper estimate $y(Q)=o_b(E)$ and a release by $Q$ are available. The order of limits for this estimate is first $k\to\infty$ at fixed $b$ and then $b\to\infty$.

## 1. Two upper estimates on the excess

Use $A'=A-1$ and a nonnegative upper comparison
$$
                  x'\le F(x)+A'-s(i),\qquad 0\le i<Q,               \tag{3}
$$
with the prescribed cycle in doubling order. An entry is allowed at any clock in the period. We claim that the following upper bounds hold for the **whole peak** through the deadline:
$$
\begin{array}{c|c}
 \text{entry bound}&\text{peak bound}\\ \hline
 \omega E/16&E+b^{-1/4}E\\
 b^{-1/4}E&E+\omega Q/16 .
\end{array}                                                         \tag{4}
$$
If there is a hit of $E$, the first one in the first row is no earlier than $(1-\omega/8)Q$, by [SpeedBCeiling, (7)](SpeedBCeiling.md). The error $O(b^{-1/12})+o_k(1)$ there is smaller than $\omega/16$. Choose $d=\lfloor (1-\omega/8)b\rfloor$. Above $E$ after the hit, remove $E$ from space and $dQ/b$ from the clock. Each nonnegative excess starts at height $O_b(k)$ and has upper coefficient
$$
                       a'=A'+1-d\le c+\omega b/8+1 .
$$
The new phase is in the same cycle, by the matching changes of residues of the prefixes and coefficient.

Apply the one-period estimate in the proof of [SpeedEnvelope, Section 6](SpeedEnvelope.md) with spatial scale $E$, time unit $Q$ and initial fraction zero. Here $1-U-a'/b\ge 3\omega/4$. For clarity, up to the first crossing of $b^{-1/4}E$ the position prefix removed from the excess in that proof has cost at most $b^{3/4}+1$. The resulting parameter $\xi'$ is therefore at most $1-\omega/2$. The bound (2) there, with zero limiting growth below the threshold, gives an increase in units of $E$ over one period of at most
$$
             2\big((\log b)^{150}/b\big)^{1/2}
                  +O((\log b)^{60}/b)+o_k(1)<b^{-1/4}.
$$
This is the sum over the $\lceil(\log b)^{60}\rceil$ groups in that proof, including the rounding cost of at most $1/b$ per group. It applies to each separate portion above $E$, also to a hit at the last clock by the single-step bound. This proves the first row.

For the second row the first hit is no earlier than $(1-b^{-1/13})Q$ by the same upper ceiling. Take $d=\lfloor (1-b^{-1/13})b\rfloor$ and make the same two removals. Now the remaining time is at most $2b^{-1/13}Q$ and
$$
          D_* =1-U-a'/b=(1-o_b(1))\omega .
$$
Use [SpeedEnvelope, (9)](SpeedEnvelope.md) at spatial scale **$Q$**, with initial fraction zero and $\nu=0.96$ in the last sentence of its proof. The excluded level $(1-\nu)D_*Q/2$ is below $\omega Q/16$. The number of excluded periods of length $Q/b$ is $b^{0.96-o_b(1)}$, since $\omega\gg(\log b)^{-2}$. This exceeds $2b^{12/13}$ for large bases. Thus the smaller excess bound holds over all remaining clocks, as claimed.

## 2. A third period gives a polynomial entry

In (3) assume the initial bound $\omega Q/16$. Subdivide $[0,Q]$ into $b$ intervals of length $Q/b$ with matched position pivots $jQ$ at clock $jQ/b$. On each interval every nonnegative portion above its pivot has upper coefficient $A'$ after removing the two prefixes. This uses subadditivity in space and exact addition for the clock. The first row of (4) at spatial scale $Q$ bounds the excess at each new pivot by $b^{-1/4}Q\le\omega Q/16$. A fresh crossing enters at $O_b(k)$. Thus the same allowance propagates through all intervals. A first hit of $E$ can only occur in the final interval, at clock at least
$$
                   DQ/b+(1-\omega/8)Q/b.
$$
For any following nonnegative portion above $E$, subtract $E$ from space and
$$
                  DQ/b+\lfloor 3b/4\rfloor Q/b^2
$$
from the clock. The upper coefficient on the excess is at most
$$
            A'+1-D-\lfloor 3b/4\rfloor
                     \le -\lceil D/2\rceil-3 .
$$
[SpeedB, Section 1](SpeedB.md) bounds its peak by $O_b(k)$ from the crossing height $O_b(k)$. We obtain the third estimate
$$
       \text{entry at most }\omega Q/16
           \quad\Longrightarrow\quad \text{peak at most } E+O_b(k). \tag{5}
$$

## 3. Following the signed trajectory

On the periods starting at $jQ$, $1\le j\le4$, write $i=t-jQ$ and $x=y-(j-1)E$. Until the hit of $E$ in the new coordinate the nonnegative rule is (3) with equality. The effective coefficient is $A'$ since $s(j)=j$ and $s(j-1)=j-1$. On a negative input the signed order is $n$ for $j=1$ and $k$ otherwise. All these translations preserve the cycle, and the local phase at clock zero is $2^{jQ}p$. After a hit of $E$, the upper bound in (3) still holds on the nonnegative side.

At the beginning of the first period any negative deficit is at most $5Dk/4$. While negative at local clocks zero or one it decreases by at least $Dk-O_b(1+\log k)$ per step, by the signed digit identity. There is therefore a nonnegative entry at clock zero, one or two. Its height is at most $\omega E/16$ by (2) for an ordinary start, or by $Dn+|A|\le\omega E/16$ for a return from below. At the later pivots the order is $k$ and the return height is $O_b(k)$.

[SpeedB, part 2](SpeedB.md) now gives attainment of $E$ by $Q$ without a prior negative output on the nonnegative portion. A fall below $E$ before $Q$ has deficit at most $D(k-1)+O_b(1)$, and while continuing it satisfies the upper reverse rule with coefficient $-A'-D$ on clock $Q-1-i$. By [AnyStride](AnyStride.md) the deficit at $Q$ is at most $D(k-1)+o_k(k)$. This justifies continuation at the next pivot, and keeps all positions inside the required digit ranges by first crossing.

Apply the two rows of (4), then (5), in the first three periods. No earlier period reaches the target $4E$. The fourth thus has a nonnegative entry of size $O_b(k)$ at clock zero, one or two and the entire remaining path to $4E$ is the ordinary exact rule at coefficient $A'$. The second part of [SpeedBRecords](SpeedBRecords.md) gives its unique early hit. The argument of that note applies also if $c=a_0$ and hence $c-1<a_0$. Its upper estimates use only $(c-1-a_0)/b\le (C-a_0)/b$ and $|c-1|\le b/5+1$, and [SpeedB, part 2](SpeedB.md) applies at $\delta=1-c$. The tag of the resulting hit is $2^Q 2^{4Q}p$, as asserted. $\square$

## 4. Which multiplicities disappear

In the displaced interval of [FiniteClasses, Section 1](../rivers/FiniteClasses.md), put $B=b^n$, $z(0)=-B-e$ and $y=z+B$. Up to a hit of $B$ by $y$, the equation is (1), with the same initial phase as $z$ in its signed transfer at $c+2$. Fix $m\ge1$ and use $E=B/b^m$. Suppose that the release from below zero occurs by $Q=E/b$, the trajectory is still below $B$ at and before $Q$, and the upper bound in (2) holds. For $n$ large at the fixed $b,m$, the remaining assumptions follow automatically. The hit of $4E$ is strictly before any hit of $B$ since $4E+O_b(1)<B$ and the earlier peaks were bounded above in Section 3. Hence on a minimal orbit of $u$ phases these inputs give at most $u$ subsequent outputs, independently of the number of possible $e$ in this group. The same conclusion holds for a union of several input bands meeting the same condition at the **same** $E$.

This saves every multiplicity from the choices of $e$ inside a given scale and phase. [LogarithmicCount, (4)](../rivers/LogarithmicCount.md) already has a term of order $u$ for each older scale, even for a single shifted deficit per tag. The synchronization theorem alone has no implication that the outputs for different $m$ agree, since both the clock and the level of the synchronizing hit then change.

The [integer checks](verify_one_gap_sync.py) test the translated rules, the return identities, and both digit prefixes used at the third period. They do not determine the asymptotic cutoff on the base.
