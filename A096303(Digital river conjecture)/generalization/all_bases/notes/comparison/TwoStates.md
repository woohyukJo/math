# A two-state calculation at the speed-$b$ deadline

Use a nonzero stable doubling cycle modulo $D=b-1$, written in forward order as $0<d_i<D$ with $d_{i+1}=2d_i-D\epsilon_i$ and $\epsilon_i=\lfloor2d_i/D\rfloor$. Extend it periodically to all integer indices. Put
$$
               l=\max_{\epsilon_i=0}d_i,\qquad
               r=\min_{\epsilon_i=1}d_i .
$$
Both sets occur. By following the pairs $01$ and $10$ of binary digits we have $D/4\le l<D/2<r<3D/4$. The strict inequality in the middle uses stability. Take $s=s_b$ and $F(x)=x+s(x)$.

We first study
$$
          x_{i+1}=F(x_i)+A-s(i),\qquad x_i-i+A-1\equiv d_i\bmod D .
                                                              \tag{1}
$$
This is the coefficient range between the last low phase and the first high one. It includes many cases outside the positive-lead assumption of [LinearRows](../rivers/LinearRows.md). Throughout, the digits refer to the comparison phase, which is the negative of the physical phase when applied to a river.

## 1. The rule

**Theorem (hand argument).** There are absolute integers $M,n_0$ such that for every sufficiently large $b$, every integer
$$
                              l+M\le A\le r-M, \tag{2}
$$
every $n\ge n_0$, $S=b^n$, and every nonnegative entry in (1) at clock zero through six, of height at most $b^4 n^{12}$, the following determines the first hit of $bS$ by clock $S$, or the position at that clock in case of a miss. No negative step intervenes.

Put $D_1=\ell/\gcd(\ell,b)$ for the period $\ell$ of the cycle, and look at the pairs
$$
                (\epsilon_{S-jb-1},\epsilon_{S-jb}),\qquad
                                     j=1,\ldots,D_1 . \tag{3}
$$
Take the **first** pair in this order different from $01$. For a pair ending in $0$ set $m_*=0$, and for $11$ set $m_*=-1$. If every pair is $01$ both choices are allowed. With $\delta=b-A$ the table is
$$
 \begin{array}{c|c|c}
 \text{condition}&\text{clock}&\text{position minus } bS\\ \hline
 m_*=0,\ \epsilon_{S-1}=1&S-1&d_{S-1}-A\\
 m_*=0,\ \epsilon_{S-1}=0&S&\delta+d_S\\
 m_*=-1&S&1+d_S-A .
 \end{array}                                                     \tag{4}
$$
A negative last entry is a miss. All other entries are first hits. Thus the entire list depends on the deadline phase $d_S$. There are at most two records per tag, and exactly two in the all-$01$ case. The coefficient range can be empty for a particular cycle and base.

The two possibilities in the exceptional case are genuine. They give parallel exact comparisons for all clocks and actual river segments of length $S$ at a fixed drift for each chosen $S$. This last assertion has a direct proof below, with much weaker requirements on $b$ and $A$.

## 2. A barrier including smaller coefficients

Write
$$
       x_i=bi+\delta+d_i+D m_i,\qquad
       k_i=\lfloor(\delta+d_i-m_i)/b\rfloor,\qquad
       q_i=\lfloor x_i/b\rfloor=i+m_i+k_i .
$$
The digit identity $s(t)=t-D\sum_{j\ge1}\lfloor t/b^j\rfloor$ gives exactly
$$
 m_{i+1}=m_i+\epsilon_i-k_i-
       \sum_{j\ge1}\left(\left\lfloor\frac{i+m_i+k_i}{b^j}\right\rfloor
                          -\left\lfloor\frac{i}{b^j}\right\rfloor\right).
                                                               \tag{5}
$$
For the lower inequality in (1), with the indicated phase order, replace equality here by $\ge$.

In fact if $l+30\le A\le 4b/5$, this lower comparison has $m_i\ge-20$ except during recoveries of [SpeedB, Section 2](SpeedB.md). In particular from an allowed early clock it stays nonnegative to its first hit of $Y=j b^n$, $1\le j\le b$, or gives $x(Y/b)\ge Y-20b$ if no hit has yet occurred. In this paragraph there is no upper entry restriction below the target.

At the initial clock $m_i\ge-9$ by nonnegativity. While $x_i<bi$ and $m_i\ge-20$, one has $m_i\le-1$, $k_i\le\epsilon_i$ and $q_i\le i$. Thus $m_{i+1}\ge m_i$. When $x_i\ge bi$ and its quotient by $b$ is $i$, the next lag is at most $\delta$. Otherwise use the highest differing digit $k$, next boundary $B$, and $C=B/b$ in SpeedB. For $k\le7$ its one-step inequality gives $m_{i+1}\ge-10$. For $k\ge8$ a loss below $-20$ gives $x_{i+1}<B$ and deficit below $Dk$. Before $C$, while below $B$, the deficit $v=B-1-x$ satisfies
$$
                        v'\le F(v)-D-A-s(C-1-i).
$$

Here is a check of the needed $3Dk$ ceiling since we allow $A$ below $b/2$. Take $K=Dk$, $p=\lceil\log_b K\rceil$, and the pivot of SpeedB, Section 1, between $K$ and $2K$ with digit sum at most $\lceil b/2\rceil$. The excess has coefficient at most $-D-A+\lceil b/2\rceil\le-0.7b$ for large $b$ and enters below or at $Dp$. If $p\ge7$ the $3bDp<K$ bound in that section applies. Otherwise the cap $7b+\lfloor b/2\rfloor<K$ suffices for the excess. Below $7b$, $F(x)\le7b-1+D+6$, and from $7b$ through that cap the digit sum is at most $7+b/2$. Both bounds preserve the cap at this coefficient. Adding back the pivot proves the ceiling.

After $C$, while still below $B$, each of the first six steps reduces the deficit by more than $Dk/2$, by the digit bound of SpeedB and $A>7$. Thus at return $x_i\ge B$ by $i\le C+6$, restoring $m_i\ge-9$. Positivity during the recovery follows from $3Dk<b^k-1$. Outside such recoveries the bound on $m_i$ gives positivity from clock 21 on, and through the first 21 clocks positivity follows from $A>21$. Every watched boundary before the target is lower than $Y$ by at least $b^k$, so the recovery ends before $Y/b$. This proves the barrier.

## 3. Reduction to a bounded number of digits

Fix a sufficiently large **constant** $Z$ in [FiniteSpeedB](FiniteSpeedB.md). Put $n_0=\lceil Z^{34}\rceil+10$ and $M=10(n_0+10)$. The estimates of Sections 1–2 there apply here. Indeed only the upper estimates are used. These require the absolute coefficient bound, $2-U-A/b\ge Z^{-2}$ with $U\le1$, and the ceiling at $A+1-2D$. All hold since $D/4<A<3D/4$. In particular the first hit of $bS$ cannot precede the last coarse cell, and the nonnegative excess at the penultimate cut, if present, is bounded by (7) there.

At $I=(b-1)S/b$, if below $bI$ without a previous hit, the deficit is at most $20b$ by Section 2 here. After a hit and loss the deficit is at most $3Dn$, by the same complementary formula and the ceiling just proved with $k=n$. At local clock $j=0,\ldots,5$ while below, the update is
$$
                      v'=F(v)+1-Dn-A+j .
$$
Hence the first nonnegative excess at or after this cut occurs by local clock six and has height at most $b^4(n-1)^{12}$ by the crossing bound or (7) there. Remove $I$ and $bI$ in the two coordinates. The resulting rule is exact up to the first hit and has the same deadline phase. Section 2 here prevents loss of the nonnegative excess. This projection preserves both a first-hit pair and a miss at the deadline.

Repeat through one projection **from** height $n_0$ to height $n_0-1$. The grid estimates still hold at that step as in FiniteSpeedB, Section 3. There the entry after projection is at most $D(n_0+1)+A$. In fact the last time interval before the cut has coefficient at most $A+1-2D$ on the excess, and all digit sums up to this entry bound are at most $D+n_0+2$. Thus the entry bound itself is invariant from above the pivot. The same small bound applies to a fresh crossing.

It remains to evaluate the table at height $n_0-1$. All removed time shifts are multiples of $b$, so the terminal pairs (3) are unaffected. In the next section $S$ denotes this last clock length.

## 4. Reduction to two states

At the small entry just obtained, $-9\le m_i\le n_0+4$. While $|m_i|\le 2n_0+10$, condition (2) gives $k_i=\epsilon_i$. Thus (5) becomes
$$
 m_{i+1}=m_i-
       \sum_{j\ge1}\left(\left\lfloor\frac{i+m_i+\epsilon_i}{b^j}\right\rfloor
                          -\left\lfloor\frac{i}{b^j}\right\rfloor\right).
                                                               \tag{6}
$$
Each difference has absolute value at most one, and there are at most $n_0$ nonzero terms before clock $S$. The sum has the sign of $m_i+\epsilon_i$ if nonzero. Consequently $|m_{i+1}|\le2n_0+10$ by induction. The formula may be followed through the deadline even if the target is hit earlier, by continuing the ordinary equation. The first $2n_0+20$ clocks are safe by the large positive coefficient, and the bound just obtained gives positivity thereafter.

Consider the last $b^2$ clocks. Outside a distance $2n_0+12$ from a multiple of $b$ the sum in (6) is zero. In a neighborhood of an ordinary multiple $B$ of $b$, meaning $b^2\nmid B$, the only possible difference is at $j=1$. For a positive count the updates can only decrease it until it enters $\{-1,0\}$, and if it is still positive at $B-1$ it decreases there. For a count at most $-2$ the updates can only increase it up to this same set, and increase it at $B$ if it is still at most $-2$. Thus after $2n_0+11$ ordinary multiples in this last stretch it has reached the set. We skip the neighborhood of $S-b^2$ itself. Once in the set, the ordinary multiple gives exactly the following update from just before $B-1$ to just after $B$:
$$
 \begin{array}{c|cccc}
           (\epsilon_{B-1},\epsilon_B)&00&01&10&11\\ \hline
      \text{new count}&0&\text{unchanged}&0&-1 .
 \end{array}
$$
Indeed $B-1$ can only take zero to $-1$ if its bit is one, and $B$ can only take $-1$ to zero if its bit is zero.

The period of the pairs at multiples of $b$ divides $D_1\le b/2$. For odd $b$ this follows from $\ell\le m\le D/2$. For even $b$ and even $\ell$ the denominator is at least two, and for odd $\ell$ use $\ell\mid\varphi(m)$ with $\varphi(m)$ even. Thus at least a full period of ordinary multiples remains after the initial reductions. The count just before the input at $S-1$ is prescribed by (3) unless all pairs are $01$. There has been no hit yet before this input, by the bounded count far from the deadline and by $m_i\in\{-1,0\}$ on the final ordinary stretch. At $S-1$ the height minus $bS$ is
$$
                         d_{S-1}-A+D m_* .
$$
If negative, (6) does not change the count on this step, since either $m_*=0$ and the bit is zero or $m_*=-1$. This gives exactly (4), proving the assertion about possible records.

## 5. Two parallel trajectories

If (3) consists entirely of $01$, the same is true at **all** multiples of $b$ in the original phase sequence, including zero. The two sequences
$$
               x_i=bi+\delta+d_i,\qquad
               \widetilde x_i=bi+\delta+d_i-D \qquad(i\ge0) \tag{7}
$$
are nonnegative exact paths. Indeed (6) keeps zero as there is no upward carry from $i$ to $i+1$ when $\epsilon_i=1$. It keeps $-1$ as there is no borrow from $i$ to $i-1$ when $\epsilon_i=0$. At zero the bit is one so both initial quotients are valid. This proves realization of both records. The argument for (7) only requires $l+2\le A\le r$.

For example take any even $b$ with $3\mid D$ and $D\ge9$, using $d_0=2D/3$, $d_1=D/3$ in the two-cycle. Both records occur for this phase and $A=\lfloor b/2\rfloor$. Take $P=b^{n+1}$ and local drift $d=P-D(n+1)-A$. The starts $P-1-x_0$ and $P-1-\widetilde x_0$ have physical trajectories $(i+1)P-1-x_i$ and $(i+1)P-1-\widetilde x_i$ through clock $S=P/b$ by complementation, since both inputs remain in $[0,P)$ through $S-1$. They differ by $D$ throughout. There is no unequal-time meeting in these segments either, since for sufficiently large $n$ every ordinary increment exceeds $D$. This construction is a finite separation in the physical river. It gives no pair of disjoint infinite rivers.

## 6. The records at a physical cut

In the same coordinates take a first hit or miss of (4) from a nonnegative entry at clock zero with polynomial height as in the theorem. In the block with drift $d=P-D(n+1)-A$ the first offset at the cut $SP$ is respectively
$$
 \begin{array}{c|l}
 \text{record at }P & \text{offset at }SP\\ \hline
 \tau=1,\ w\ge0 & Dn-2-A-F(w)\\
 \tau=0,\ w\ge0 & P+Dn-1-A-F(w)\\
 \text{miss by }-w>0 & -1-w .
 \end{array} \tag{8}
$$
Indeed a hit gives the position $(S-\tau)P-1-w$. Its prefix in units of $P$ is $S-\tau-1$, so the next position has offset $(1-\tau)P-1-A-F(w)+s(S-\tau-1)$. Use $s(S-1)=Dn$ and $s(S-2)=Dn-1$. The early output is positive for large $n$. For a miss the position at the deadline is already across the cut.

Thus there can be three offset scales at the speed-$b$ cut. The [integer checks](verify_two_states.py) compare the count updates, projected records, physical offsets and parallel paths with ordinary iteration. The theorem is independent of the finite checks.
