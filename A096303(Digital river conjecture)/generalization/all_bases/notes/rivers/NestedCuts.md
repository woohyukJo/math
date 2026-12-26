# The same comparison on nested intervals of an orbit that misses the targets

We refine the alternative for older orbits in [BroadRows, Section 6](BroadRows.md). An orbit failing to reach a prescribed list of targets must satisfy a condition for every leading digit of its exit depth, up to a growing number of digits. Removing a spatial prefix and the corresponding clock prefix gives the **same cost**, and the resulting comparisons are restrictions of one actual trajectory. The target list grows with the number of digits tested.

Write $D=b-1$, $m$ for its odd part, $s=s_b$, $F(x)=x+s(x)$ and $T_e(x)=F(x)+e$. Fix one label $\mathcal R$ of period $\ell$ and let $\lambda$ be the value of $\Lambda$ for its negative stable cycle as in BroadRows. Take
$$
 \eta=\exp(-\sqrt{\log b}/10),\qquad
 \delta=\lceil b(\lambda+2\eta)\rceil,\qquad
 J=\lceil5\eta b\rceil .
$$
Take $b$ sufficiently large, then fix $0<\gamma<\sqrt{2/D}$, and use sufficiently large $h$ with
$$
 P=b^h,\quad u=\lfloor\gamma\sqrt h\rfloor,\quad n=h+u,\quad
 N=b^n,\quad Q=NP,\quad d=P-Dh-1+\delta .
$$
In particular $J+1<b$, and by [ShrinkingMargin](../comparison/ShrinkingMargin.md) the upper comparisons at costs $\delta-1$ and larger are bounded on the specified cycle. The lower comparison at cost $\delta+1-J$ forces passage through every power and every single-digit multiple of a power from the specified initial count.

## 1. The cuts

Use any integer $0\le L\le h^{1/4}/8$. For every $0\le c\le DL$, write $c=Dk+r$ with $0\le r<D$ and define
$$
 F_c=b^{n-k-1},\qquad T_c=N-(b-r)F_c. \tag{1}
$$
Here $F_c$ denotes a length, not a digit map. We have $T_0=0$,
$$
 s(T_c)=c,\qquad s(T_c+t)=c+s(t)\quad(0\le t<N-T_c).
$$
Indeed the prefix of $T_c$ consists of $k$ maximal digits and the digit $r$. Also $T_{c+1}-T_c=F_c$ whenever both cuts are used. We have $N-T_c\ge2F_c$ and $F_c/P\to\infty$ uniformly.

Take a fixed external drift $e$ and cutoff $M_0$ as in BroadRows. More precisely $H=\lfloor\log_b M_0\rfloor$ and $P=b^h\le DH/8<bP$. For every sufficiently large $M_0$ there is one placement, with first block $[Y,Y+Q)$ at local drift $d$, beyond the cutoff. There is a set of at most
$$
                         \ell(b^L+1) \tag{2}
$$
actual target points of the label. All the visits from first entry to those targets that we prescribe below lie before $M_0+M_0^{1-1/(128b)}$.

**Theorem.** Consider any permitted start at most $M_0$ on the label. Either its orbit visits one of the targets, or, counting the first entrance at $Y$ as time zero, it has consecutive positions
$$
 X_i=Y+(i+1)P-1-v_i,\qquad 0\le v_i<P,\qquad 0\le i\le N.
$$
Its first exit at $Y+Q$ is at time $N$. For **every** $0\le j\le L$ put
$$
 V_j=b^{h-j},\qquad A_j=V_j\lfloor v_N/V_j\rfloor,\qquad c_j=s(A_j).
$$
Thus $A_j$ keeps the first $j$ digits of $v_N$ padded to $h$ digits. Set
$$
 z^{(j)}_t=v_{T_{c_j}+t}-A_j\qquad(0\le t\le N-T_{c_j}).
$$
Then
$$
 \begin{aligned}
 &0<z^{(j)}_t<V_j &&(0\le t\le N-T_{c_j}),\\
 &z^{(j)}_{t+1}=F(z^{(j)}_t)+1-\delta-s(t) &&(0\le t<N-T_{c_j}), \tag{3}\\
 &W\le z^{(j)}_t\le (J+1)V_j/b &&(0\le t\le F_{c_j}),
 \end{aligned}
$$
where $W=b^{h-\lceil C_b\sqrt{h\log(2+h)}\rceil}$ with a sufficiently large constant. The shifted phase in each translated comparison is the negative of the actual phase. In particular the upper fraction in (3) is at most $5\eta+2/b$.

The successive states are linked by an exact relation. If the next digit of $v_N$ is $a_{j+1}$ then $c_{j+1}=c_j+a_{j+1}$ and
$$
 z^{(j+1)}_t
  =z^{(j)}_{\,T_{c_j+a_{j+1}}-T_{c_j}+t}
                -a_{j+1} V_{j+1}. \tag{4}
$$
The next digit determines both the temporal shift and the spatial shift. In particular a zero digit does not move the clock at all.

## 2. Covering the grid of possible exits with one second drift

Fix exponents
$$
 D\gamma^2/2<\xi_0<\xi<1 .
$$
The target list will cover an exit at offset $x$ if
$$
 |x-j V_L|\le 4P^\xi\quad\text{for some }0\le j\le b^L . \tag{5}
$$
Use [DelayedRemainder](DelayedRemainder.md) at scale $J_*=\lceil P/3\rceil$ with the class of $d+1\bmod D$. In its notation take $T=\lfloor\log_b J_*\rfloor=h-1$ and parameter $L_*=\lfloor T^{1/200}\rfloor$, so $t_*=L_*^{50}\sim h^{1/4}$. It gives a drift $d_*\in[P/3,P/2]$ and a row spacing
$$
 P_*=b^{T-L_*-t_*}
$$
dividing $V_L$. Each center in (5) is therefore $(a+kZ)P_*$ for that construction, $0\le a<Z$. Since its step center $ZP_*=d_*+O_b(h)$, we have $k\le3$ for all centers. Both available widths exceed $4P^\xi$. Thus all the actual offsets in one indicated interval, restricted to the label at drift $d_*$, reach at most $\ell$ points by a common additional time for that interval. Empty intervals require no targets.

Place $d,d_*$ exactly as in [BroadRows, Section 5](BroadRows.md), including its short-interval construction above $M_0$. The first step from outside $[Y,Y+Q)$ into it has offset below $P+O_b(h)$. The first-exit offsets are bounded the same way, so the at most $J_*$ terminal steps are well inside the second block. This gives (2). If a path misses the targets, its exit must avoid (5).

## 3. No change of the assigned row before exit

The formal coordinate $v_i=(i+1)P-1-(X_i-Y)$ gives
$$
 v_{i+1}=F(v_i)+1-\delta-s(i) \tag{6}
$$
on $0\le v_i<P$ while $i<N$. An initial value outside this strip is at distance $O_b(h)$ from an endpoint. The same is true of any first output outside it by (6). In either case the position is within $O_b(h)$ of an integral multiple of $P$.

For clarity, from such a position use the nearby row as the new assigned row, with a small signed offset. While the assigned row is below $N$, both bounds of BroadRows, Section 3, from a small entry apply. Nonnegative offsets stay below $P^{\xi_0}$ by the reverse estimate with coefficient $Du+\delta-1$, and negative depths stay $O_b(h^3)$ by the high-cost bound. Changes of sign reenter at size $O_b(h)$. This uses only one consecutive row advance per step. Thus at assigned row $N$ either the exit is within $P^{\xi_0}$ of zero, or one more step gives an exit within $O_b(h^3)$ of $P$. If the first departure from the strip already exits, its offset is within $O_b(h)$ of zero or $P$ by the same formulas. All these possibilities satisfy (5).

A path avoiding (5) therefore has (6) throughout, including an output inside the strip at $i=N$. This is its first exit and the offset is $P-1-v_N$. In particular
$$
 \operatorname{dist}(v_N,V_L\mathbb Z)>3P^\xi . \tag{7}
$$
Its comparison phase $v_i-i-\delta$ is $-(X_i+e)\bmod D$. We may assume stability at entry for the older starts. Indeed the placement lies beyond $M_0$ and the local rule is reached after the preceding long block with drift $d-1$. The first entrance of an older path in that preceding block has an overshoot $O_b(H)$, its width $Q$ is much larger than $H$, and $\alpha$ further steps cannot traverse the block. The prefix construction has room for this preceding block within the enclosing prefix.

## 4. Two barriers

We use the following estimates uniformly in $j\le L$. In what follows the path has (6).

**Fall below an attained level.** If $B$ is a positive multiple of $b^{h-L-1}$ at most $P$, then after any visit $v_i\ge B$ we have
$$
 v_t\ge B-1-P^{\xi_0}\qquad(i\le t\le N). \tag{8}
$$
Write $R=b^{h-L-1}$ and $y=B-1-v$. A fresh entry into $y\ge0$ has size $O_b(h)$ by (6). While $0\le y<R$ we have $s(v)=s(B-1)-s(y)$ by complementation, so
$$
 y'=F(y)+D n+\delta-1-s(B-1)-s(N-1-i).
$$
Since $s(B-1)\ge D(h-L-1)$, the coefficient is at most $D(u+L+1)+\delta-1$. Apply [AnyStride, (9)](../comparison/AnyStride.md) with stride one. The logarithm to base $b$ of the peak from this entry is at most
$$
 \tfrac D2(u+L+1)^2+O_b(\sqrt h\log(2+h))
       =(D\gamma^2/2+o(1))h .
$$
In particular the peak is below $P^{\xi_0}<R$. This justifies the comparison through every excursion by first crossing and proves (8).

**Rise above a level after the cut.** At a cut $T_c$ consider $0\le B\le P$ with $s(B)\le c+1$. After any visit $v_i\le B$ at $i\ge T_c$, subsequent values satisfy
$$
 v_t\le B+O_b(h^3)\qquad(i\le t\le N). \tag{9}
$$
On excursions above $B$ the excess satisfies the upper comparison with cost $\delta+c-s(B)\ge\delta-1$ on clock $i-T_c$, by (6), (1) and subadditivity. Its phase is unchanged as $T_c\equiv c$ and $B\equiv s(B)\bmod D$. Each fresh excess has size $O_b(h)$. The upper conclusion of [ShrinkingMargin](../comparison/ShrinkingMargin.md) with a floor exponent of order $\log_b h$ proves (9).

## 5. The position throughout each suffix

Fix $j$ and abbreviate $V=V_j$, $A=A_j$, $B=A+V$, $c=s(A)$. By (7) the terminal depth lies more than $3P^\xi$ inside $(A,B)$. If $v_i\ge B$ at any time then (8) contradicts this. If $v_i\le A$ anywhere from $T_c$ onwards, (9) gives the other contradiction. Thus the trajectory stays strictly in this cell on the entire suffix. The base-$b$ digits of $A$ and of $z=v-A$ are disjoint, and $s(T_c+t)=c+s(t)$. The two equal weights cancel in (6), proving the middle identity of (3). Its phase assertion follows as well. Formula (4) follows by subtraction.

**Upper bound on the initial part.** If $z_t\ge(J+1)V/b$ at some $0\le t\le F_c$, use (8) at $A+JV/b+V/b$ to obtain
$$
 z_{F_c}-JV/b\ge V/b-1-P^{\xi_0}.
$$
At this later time subtract the pivot $JV/b$ in the translated coordinates. For $0\le t'<(b-J)V/b$, the clock has $s(F_c+t')=1+s(t')$. Until the next cell boundary, $s(JV/b+x)=J+s(x)$ for $0\le x<(b-J)V/b$. The excess therefore starts large and follows the lower comparison with cost $\delta+1-J$ from clock zero, on the same phase list. Its required initial count is nonnegative. Passage through $(b-J)V/b$ is compulsory without earlier negative output by ShrinkingMargin. This would reach $B$, impossible. There is enough time since $V<F_c$ and $N-T_c\ge2F_c$.

**Lower bound.** If $z_t\le W$ for some $0\le t\le F_c$, any excess over the power $W$ has upper cost $\delta-1$ or higher by subadditivity, with the correct translated phase. From fresh entries of size $O_b(h)$ the same bound as in (9) keeps $z$ below $2W$ for the rest of this suffix. Put $p=1+\log_b W$. Apply [SquareRootReturn, Section 4](../comparison/SquareRootReturn.md) on the final segment ending at $N-T_c$. Its required exponents are at most $h-3$ when $C_b$ in $W$ is large enough. The end is divisible by $F_c\ge b^h$ and there are at least $F_c$ available clocks after the specified input. A nonnegative trajectory cannot stay below $b^p$ throughout that final segment. This contradicts the first line of (3), proving the result. $\square$

## 6. Reading the terminal digits one unit at a time

There is a more restrictive form of (3) that does not require knowing the terminal digits in advance. Put $R=V_L$, $U=R\lfloor v_N/R\rfloor$ and write
$$
 U=R_1+\cdots+R_s,\qquad R_1\ge R_2\ge\cdots\ge R_s,\qquad s=s_b(U),
$$
where each nonzero digit is expanded into that many copies of its place value. Write $A(c)=\sum_{j\le c}R_j$, including $A(0)=0$. Put
$$
 s_-=\lfloor \eta b\rfloor,\qquad s_+=\lceil4\eta b\rceil .
$$
For $0\le c\le s$ we have
$$
 v_i>A(\min(s,c+s_-))\quad(T_c\le i\le N). \tag{10}
$$
In (9) we may use every pivot $B$ of weight at most $c+s_-$, since the cost is at least $\delta-s_-\ge b(\lambda+\eta)$. The pivot on the right of (10) has at most this weight and is more than $3P^\xi$ below $v_N$.

In the other direction, whenever $c+s_+\le s$,
$$
 v_{T_c}< A(c+s_+)+2b. \tag{11}
$$
Indeed put $B=A(c+s_+)$ and let $D_0$ be its last nonzero place value with digit $d_0$ there. The next multiple of $bD_0$ is $B' = B+(b-d_0)D_0$. It exceeds $v_N$ by more than $3P^\xi$ by (7) and truncation. It cannot have been reached earlier by (8). Up to this level the excess above $B$, starting at $T_c$, has cost $\delta-s_+$ on the translated clock, by exact digit separation. If the excess starts at least $2b$, the required count is nonnegative. Since $\delta-s_+\le b(\lambda-\eta)$ and $N-T_c>P$, ShrinkingMargin forces passage through $(b-d_0)D_0$ before a negative output. This is a contradiction.

In particular **the first $c+1$ units can be decoded at clock $T_c$ whenever $c<s$**. More precisely, with $x_c=v_{T_c}-A(c)$,
$$
 R_{c+1}<x_c<(J+1)R_{c+1}. \tag{12}
$$
For the lower bound use (10) and $s_-\ge1$. To check the upper bound, put $V=R_{c+1}$ and take the cell of size $bV$ containing $v_N$. Its left endpoint is the part of $A(c)$ strictly above place $V$. Its right endpoint $B'$ cannot have been reached by (7)–(8). If $A(c)+JV$ reaches or exceeds $B'$, this suffices. Otherwise $A(c)+JV$ has weight $c+J$. An excess of at least $2b$ above it at $T_c$ would force a hit of $B'$ just as in (11), now at cost $\delta-J$. Since $2b<V$, (12) follows. The same bound, with $\le$ in place of $<$ on the upper side, holds for $v_{T_c+t}-A(c)$ through $t=F_c$, by applying (8) and the test at $F_c$ from Section 5.

Since $J+1<b$, the next unit is exactly $b^{\lfloor\log_b x_c\rfloor}$. Thus given the sampled depths one starts at $A(0)=0$, adds this power, and repeats. The procedure stops when the remaining difference at $T_c$ is less than $R$. To verify the stopping rule at $c=s$, the final grid prefix is $U=A(s)$ and (3) at $j=L$ gives a remainder strictly below $R$. The empty list case uses the same assertion.

There is also a relation independent of the terminal value. Let $\Psi_F(x)$ be the output after $F$ steps of the comparison in (3) from $x$ at clock zero, whenever it stays nonnegative. Then
$$
 x_{c+1}=\Psi_{F_c}(x_c)-b^{\lfloor\log_b x_c\rfloor}\qquad(0\le c<s). \tag{13}
$$
Indeed the entire segment from $T_c$ to $T_{c+1}$ stays above $A(c)$ by (10) and below the end of the cell of size $bR_{c+1}$ by (8). Subtracting $A(c)$ splits the digits there because the lower part begins at a multiple of $R_{c+1}$ and remains below the next overflow at place $bR_{c+1}$. This last assertion requires care when the excess itself reaches $R_{c+1}$. Writing $A(c)=A'+dR_{c+1}$ with $bR_{c+1}\mid A'$, we use $s(A(c)+x)=s(A(c))+s(x)$ for $0\le x<(b-d)R_{c+1}$. The time prefix cancels its weight $c$. This proves (13). The change of origin at the end of each period removes exactly one unit of the decoded digit. In particular the successive removed powers cannot increase, and no one power occurs more than $D$ times.

## 7. Scope

The information at $j=0$ includes the old long comparison in BroadRows. At $j>0$ the spatial interval is narrower by a factor $b^j$, while its initial time length $F_{c_j}$ is still at least $P b^{u-L-1}$. The statements for all $j$ concern the **same older orbit** and the same physical placement. The number of targets in (2) must be retained when using this information to count classes. For example among more than $\ell(b^L+1)$ fixed disjoint older orbits at least one satisfies the entire nested system for every sufficiently late placement, with the identity of that orbit allowed to vary. No claim is made that this improves the general class count. The cuts depend on the terminal digits of the escaping orbit, and their compatibility does not yet exclude escape.

The [integer checks](verify_nested_cuts.py) test prefix cancellation on whole suffixes and the arithmetic of the two translated barriers. On short clocks with $n=h-2$ they separately filter for finite versions of no fall through an attained grid point and no late rise through a low-weight grid point. The decoding uses only the sampled values and is tested against the terminal prefix on paths satisfying these conditions. The rejected paths are outside this finite test. The short clocks do not meet the asymptotic hypotheses.
