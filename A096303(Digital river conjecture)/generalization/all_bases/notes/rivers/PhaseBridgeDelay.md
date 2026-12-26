# Reducing a delayed comparison clock by successive factors of the base

Use $D=b-1=2^\alpha m$, $m$ odd, $s=s_b$, $F(x)=x+s(x)$ and $T_e(x)=F(x)+e$ at fixed $e\ge0$. Put $P=b^h$, $H=Dh$, $Q=P/b$. Fix one nonzero physical doubling cycle $\mathcal R$ modulo $m$. Take $A$ to be the unit-stride upper threshold on the **whole** negative cycle $-\mathcal R$ modulo $m$.

**Theorem.** For every sufficiently large radix assume the exit hypothesis of [RepeatedPassages](../common/RepeatedPassages.md) at $A$ on $-\mathcal R$. There is a constant integer $L\ge1$ such that, at the placements of [PhaseBridgeEntry](PhaseBridgeEntry.md), the following condition on entry into the **penultimate** block $[Y-2P^2,Y-P^2)$ suffices for all such arrivals to meet. Take a nonnegative offset at most $P+H+o(h)$, with uniform error, and use the clock below. Require either no repetition in this block, or that the first repetition has input index
$$
 \boxed{\quad i\le P/b^{L+1}\qquad\text{or}\qquad i\ge Q+h^3 .\quad} \tag{1}
$$
There is also a constant $\epsilon_b>0$ such that every entry of this label at an offset in
$$
 [0,\epsilon_b P]\quad\text{or}\quad[P-\epsilon_b P,P+H+o(h)] \tag{2}
$$
satisfies this condition. These are positive fractions at each fixed base. No uniform lower bound on the fractions over the bases is asserted.

For sufficiently large $b$ one can take **$L=1$** in (1). For entries whose physical phase modulo $D$ has already reached the stable lift, one can take the entire left interval $[0,Q+3H/2]$ in (2). Stability is automatic after $\alpha$ actual steps. Without the stability requirement at entry the left interval $[0,P/b^2+6bH]$ is available.

The main point is a recovery from a reset at a clock proportional to $P$. A fixed clock shift $R$ turns coefficient $A+1$ into $A$ with nonnegative boosts. At suitably chosen carries the boost is large enough to replace $R$ by $R/b$. A sequence of such replacements fits in the block. Only a **bounded** lag is needed at its end.

## 1. The physical clock and the comparison inputs

For large heights the outer prefix in PhaseBridge has many final maximal digits immediately before $Y$. In particular the penultimate block has effective drift $P-H-A-1$. Write its local position as
$$
 (i+1)P-1-w,
$$
starting at $i=0$. On each step use the tentative output
$$
 W=\begin{cases}
 F(w)+A+1-s(i),&0\le w<P,\\
 w+H+A+1-s(-1-w)-s(i+1),&w<0.
 \end{cases} \tag{3}
$$
At $W\ge P$ keep $i$ and set $w=W-P$, a repetition. Otherwise use $w=W$ and increase $i$ by one. Each reset has size at most $H+O_b(1)$. On $w<0$ the coordinate $y=-1-w$ obeys $y'=F(y)-A-1-s(P-2-i)$ for $i\le P-2$. By [AnyStride, (2)](../comparison/AnyStride.md) all these magnitudes are at most $H+o(h)$, including the allowed initial case and restarts. This justifies the charts by first crossing. If $w<0$ at $i=P-1$ the arrival is already at offset $y$ and is in the first range of [PhaseBridgeEntry, (4)](PhaseBridgeEntry.md). Otherwise arrival at $i=P$ is at offset $P-1-w_P$.

The comparison residue $w-i+A$ is the negative of the shifted physical phase. After at most $\alpha$ physical steps the residue modulo $D$ is in the stable lift of the negative cycle. All later clock translations below preserve this lift, including its doubling order.

Here are the two additional comparison facts needed. They follow from the hypotheses for all sufficiently large $b$. At a fixed smaller radix one may instead use them as explicit hypotheses, together with the two properties in Section 1 of PhaseBridgeEntry.

* **Lower bound at $A+D$.** With a stable lifted residue, from any nonnegative input below $S=b^r$ at clock $0,1$ or $2$, the comparison at $A+D$ reaches $S$ by clock $S$ without a preceding loss, even with arbitrary nonnegative multiples of $D$ added at each step. Only large $r$ are needed.
* **Upper bound at $A+1$.** There is a $\delta>0$ such that from any entry of size $o(P)$ on any nonnegative portion of (3), a hit of $P$ needs at least $Q+\delta P$ steps. More generally this holds with some fixed sufficiently small upper bound $\epsilon P$ on the entry.

For the first fact, the upper threshold $A$ equals that on the stable lifts by [PhaseBridgeEntry, Section 1](PhaseBridgeEntry.md). Apply [AllDepthThreshold](../comparison/AllDepthThreshold.md) and the uniform bounds $-1/8\le\Lambda\le1/6$ of [BroadRows, Section 2](BroadRows.md). At $\delta'=\lceil b/5\rceil$ the upper bound excludes unbounded paths from fixed entries. Use the arbitrary-floor conclusion there. At $\delta'=-\lceil b/5\rceil$ take an exact path from a fixed nonnegative admissible count, which attains all large powers. Thus $|1-A|\le b/5+O(1)$. The cost $1-A-D$ is in the lower range with room to spare. For starting clock $u\le2$ and lifted representative $d_i\in[0,D)$, the quantity $u+1-A-D+d_i$ is less than $D$, so a nonnegative input $u+1-A-D+d_i+Dn_0$ has $n_0\ge0$. This proves the first fact.

For the second, use $H_\mu$ from [PhaseSpeed](../comparison/PhaseSpeed.md), with $H_\mu\gg1/\log b$. As in Section 4 there,
$$
 -A/b\ge\Lambda-\eta_b-O(1/b)\ge-H_\mu-o(H_\mu)\ge-1.001H_\mu
$$
for all sufficiently large $b$. Here the margin $\eta_b$ comes from [FasterMargin](../comparison/FasterMargin.md), and the lower bound on $\Lambda$ from BroadRows. Thus PhaseSpeed excludes attainment of $P-o(P)$ in $Q$ consecutive steps from $o(P)$. A bounded number of initial steps before stability may be discarded by the digit bound. The asserted positive margins follow by contradiction. In a sequence with entry $o(P)$ and hit in at most $Q+o(P)$ steps the final $o(P)$ steps could gain only $o(P)$ by [LinearComparison, (3)](../comparison/LinearComparison.md), since their inputs are at most $P$. This would contradict the exclusion. If a hit takes fewer than $Q$ steps one can use the same crossing bound on a shorter interval, or extend the exact trajectory as long as needed after the hit. For the latter convention, stop the crossing estimate itself at the hit.

## 2. A sufficiently large coefficient

For each fixed base there is an integer $c_*$ such that for $c\ge c_*$, without phase restrictions, a comparison
$$
 x_{t+1}\ge F(x_t)+c-s(t)
$$
from a nonnegative input at $t=0,1,2$ stays nonnegative and hits $S=b^r$ by clock $S/b$ for all sufficiently large $r$. We will choose $L$ with $A+LD\ge c_*$.

Here is a proof with excess speed for convenience. Put $v=b^2$. Choose $c_*\ge4v+10$. After one step the state is at least $vt$ at its new clock. Call such an input a checkpoint. If the only differences from $vt$ are in the two lowest digits then $s(x)\ge s(t)$ and the next input is a checkpoint. Otherwise, for the highest differing place $k\ge2$, let $B$ be the first multiple of $b^k$ above $vt$ and $C=B/v$. Then $\nu_b(B)=k$, $t=C-u$, $u\ge1$, and $x=B+z$ with $s(x)=s(B)+s(z)$. A loss of the checkpoint requires $x'<B$, since $v(t+1)\le B$. In deficit $a=B-1-x$ the entry satisfies
$$
 0\le a'\le D(k-2)-c-2-F(z)-s(u-1).
$$
Thus a loss can occur only at large $k$, by increasing $c_*$ if necessary. Until clock $C$ or a return to $B$, the deficit obeys
$$
 a'\le F(a)-2D-c-s(u-1).
$$
By [AnyStride, (2)](../comparison/AnyStride.md) at coefficient zero it stays at most $5Dk/4$, justifying $a<b^k$ by first crossing. Any return by clock $C$ restores the checkpoint.

If still below $B$ at $C$, then on $C+j$ for $j=0,1$ the continuing bound is
$$
 a'\le F(a)+1-Dk-c+s(j).
$$
The first such step leaves a deficit at most $Dk/2$ or crosses the boundary. In the first case the next step restores the line since $Dk/2-O_b(\log k)>2v$. In the second case, if not yet a checkpoint, the input at $C+1$ lies in $[B,B+v)$ and $s(x)\ge s(B)$, giving recovery at $C+2$. All these steps stay positive. The constants imposed on $k$ can be arranged at every possible loss since $D(k-2)\ge c+2$ there.

During any loss the state is at least $vt-O_b(1+\log(2+t))$. Indeed the first lost input gives $B\le vt+O_b(k)$ and $B\ge b^k$, so $k=O_b(1+\log(2+t))$, and throughout that loss the deficit is $O_b(k)$ up to clock $C+2$. This proves the assertion at $t=S/b$ by $vS/b=bS$.

### A bound linear in the base

For sufficiently large $b$, one may take $c_*=\lceil7b/4\rceil$ and any starting clock $0\le t_0\le6b+1$. A checkpoint now means $x_t\ge bt$. Put $J=80b$. Until $J$ each step gains at least $c-s(t)>0$, since $s(t)\le D+79$ for $t<J$. The sum of the costs on $0\le t<J$ is $J(D/2+79/2)$. As
$$
 (J-6b-1)c-J(D/2+79/2)>bJ,
$$
there is a checkpoint by $J$, well before the target clock for large $S$.

Repeat the preceding digit comparison with $v=b$. A loss requires $k\ge3$, and its first deficit is at most
$$
 K-D-c-2,\qquad K=Dk.
$$
Before clock $C$ the continuing inequality is $a'\le F(a)-D-c-s(u-1)$. For $K\le b^2$ the original deficit ceiling persists because $s(a)\le2D$. At $C$, if still below $B$, the formula $a'\le F(a)+1-K-c$ gives $a'\le D-2c-1<-b$, restoring the line.

For $K>b^2$ use [ShortMargins, Section 1](../comparison/ShortMargins.md) to get $a\le3bK$ before clock $C$, which validates the digit range and positivity since $3bK+1<b^k$. For all sufficiently large $b$ and $K>b^2$,
$$
 D(1+\log_b(3bK))\le K/4 ,
$$
by checking $K=b^2$ and using the decreasing ratio to $K$. While still below $B$ at $C+j$, $0\le j\le6b$, the deficit update is at most $F(a)+1-K-c+s(j)$, with $s(j)\le D+6$. Thus the deficit decreases by at least $K/2$ until a return above or at $B$ by $j=6b+1$. If that return is not a checkpoint, continue up to $J=80b$ or the next checkpoint. While lagging one has $B\le x<B+bJ$, with $bJ<b^k$, so $s(x)\ge s(B)$. Hence the gain per step is at least $c-s(j)>0$ since $s(j)\le D+79$ here. The sum of the costs on $0\le j<J$ is $J(D/2+79/2)$. Thus if the lag lasted until $J$ the position would be at least
$$
 B+(J-6b-1)c-J(D/2+79/2)>B+bJ ,
$$
a contradiction.

Before a first hit of $S$, the boundary $B$ of any loss has $B<S$ and $b^k\mid B$. Therefore $S-B\ge b^k$, so the recoveries just proved always finish by clock $S/b$. This proves exact attainment by that deadline. The proof also applies from any fixed clock $t_0$ with $x_{t_0}\ge b t_0$, as that is already a checkpoint.

## 3. Keeping a fixed shift

Take a power $R$ of $b$ above a sufficiently large fixed cutoff, with $R\le P/b$. Consider a portion of (3) without repetitions, using $t=i-R\ge0$. While $w\ge0$ the exact formula becomes
$$
 w'=F(w)+A-s(t)+D\nu_b(\lfloor t/R\rfloor+1).
 \tag{5}
$$
This is the digit change under addition of $R$. At any multiple $C$ of $R$, the comparison on $0\le j=t-C<R$ for $0\le x=w-C<R$ has coefficient $A+Dp$ with $p=\nu_b(C/R+1)$. The phase residue $x-j+A+Dp-1$ equals $w-i+A$ modulo $D$, since $R\equiv1\bmod D$.

We record the propagation in detail. A stop at the small arrival at row $P-1$ is always allowed. Suppose the portion begins at $i=R$ with any allowed $w_R$. Alternatively, at a positive aligned clock $t=C_0$ suppose $w\ge C_0$ or
$$
 0\le C_0-1-w\le 5D\nu_b(C_0)/4 . \tag{6}
$$
For any later aligned clock $E\le P-R$ on the portion, at $i=E+R$ there is a multiple $B$ of $R$ with $E\le B<P$ such that
$$
 w\ge B-1-5D\nu_b(B)/4. \tag{7}
$$
We require $E>0$.

**Launching an interval.** At $t=C$ aligned with $w\ge C$, the next level $C+R$ has either already been reached or is a target of the translated comparison. For $p\ge1$ use the lower bound at $A+D$ with the allowed boost $D(p-1)$. For $p=0$ use the exit hypothesis at $A$. A short local negative output at clock at most $I-1$ gives bounded deficit $r=C-1-w$. For $C>0$ its next step uses
$$
 r'=F(r)+1-D\nu_b(C)-A-Dp+s(j),\qquad j=t-C . \tag{8}
$$
This gives a sufficiently large nonnegative excess over $C$ at the next clock, by taking the cutoff for $R$ sufficiently large. Either we have already attained $C+R$, or we can use the large-entry clause of the exit hypothesis. If (6) holds at the start instead, (8) gives a nonnegative excess at clock one, or leaves a deficit at most $D\nu_b(C)/2$ and gives a large excess at clock two. The same comparisons apply. These formulas use only $w\ge0$ since $D\nu_b(C)=o(C)$ uniformly for $C\ge R\to\infty$.

At $C=0$ use the physical negative branch of (3) for a short loss. Its next output is $H+O_b(1)$ because $i=R+j$ with bounded $j$. An initially negative $w_R$ of magnitude at most $H+o(h)$ gives a nonnegative state at local clock one, or a remaining negative magnitude $o(h)$ followed by a large entry $H-o(h)$ at clock two. These are again admissible starts or have already reached the target. This proves attainment of $C+R$ by shifted clock $C+R$.

**Waiting at a level.** As in [FiniteExit, Section 2](../common/FiniteExit.md), suppose a level $B$ divisible by $R$ has been reached at some $t$ with
$$
 B-b^{\nu_b(B)}\le t\le B.
$$
This includes the level $C+R$ just obtained. If the state stays at least $B$ through its clock, restart there. On any fall with $w\ge B$ and $w'<B$ at $t<B$, take the highest differing digit $k$ of $w,t$ and let $B'$ be the next multiple of $b^k$ after $t$. Then $k\ge\nu_b(B)$, $B\le B'\le w<P$, and $\nu_b(B')=k$. With $u=B'-t$, $z=w-B'$ the deficit $r=B'-1-w$ after this step satisfies
$$
 0\le r'\le Dk-A-2-F(z)-s(u-1).
$$
Indeed the boost in (5) only decreases this deficit. Adopt $B'$ as the level. While below it before its clock, $r'\le F(r)-A-s(u-1)$, since the boost remains nonnegative even across changes of interval. By AnyStride at fixed coefficient $-A$ and floor $Dk+|A|+2$ the deficit stays at most $5Dk/4$ for all sufficiently large $R$. This validates the digit identities and keeps the physical depth positive. A return above the level before its clock resumes the same wait. At the clock itself we can launch by (6).

These operations advance time or the watched level. If a requested aligned clock $E$ occurs during a wait at a larger level, (7) follows for that level. There is no aligned clock strictly inside a launch interval. This proves (7). The waiting argument also works from any reached level in the displayed time range when starting a new shift.

## 4. Shortening the shift

Suppose there is no repetition at any index from $R_0=P/b^{L+1}$ onward. At a possible repetition at $R_0$ itself begin with its reset, requiring none thereafter. We show that the first arrival at the next block has offset at most $2H$.

Take $R_j=R_0/b^j$ down to a sufficiently large fixed power $S$ allowed in Section 3. For every $R_j>S$ put
$$
 I_j=b^L(R_0+\cdots+R_j).
$$
All these clocks are at most $P/(b-1)$. Their digits consist of consecutive ones followed by zeros. In particular $\nu_b(I_j)=L+\nu_b(R_j)$. At the current shift $R=R_j$ propagate (7) up to $E=I_j-R$. For the first step we start at physical index $R_0$. The later starting indices are specified below.

Write $I=I_j$. If the level in (7) is $E$ we have $\nu_b(E)=\nu_b(R)$. If it is $I$, the bound is already above $I-R$. For any $B>I$ divisible by $R$,
$$
 B-I\ge(1-1/D)b^{\nu_b(B)}
$$
since the low digits of $I$ are zeros and ones. In this case (7) gives $w\ge I$ for large $S$. Consequently at physical clock $I$ we always have $w\ge E$ or the small deficit (6) with $C_0=E$.

Until reaching $I$ the local excess over $E$ has coefficient $A+LD$ because $\nu_b(E/R+1)=L$. If necessary use (8) for one or two steps to enter it. Section 2 forces the target $R$ by local clock $R/b$ when $A+LD\ge c_*$. For $L=1$ in sufficiently large bases use [SpeedB, part 2](../comparison/SpeedB.md) instead. Its cost is $1-A$, in the required interval by Section 1. The comparison here has the stable nonzero residues by Section 3, since $I>\alpha$, and its starting clock is zero, one or two. Choose the fixed cutoff $S$ large enough for that theorem.

We have therefore reached $w\ge I$ at a physical index in $[I,I+R/b]$. Change the shift to $R'=R/b$. The new clock $i-R'$ is in $[I-R',I]$, so the waiting argument of Section 3 applies at level $I$. At physical time $I+R'$ it gives (6) there or $w\ge I$. Indeed a larger adopted level gives $w\ge I$ by the same digit gap inequality. This is the starting condition for propagation at the new shift. The next target $I_{j+1}-R'$ is strictly above $I$.

At the final shift $S$ use (7) up to $E=P-S$. The only possible multiple $B$ in (7) is $P-S$ itself, of order $\nu_b(S)$. Thus the offset $P-1-w_P$ is at most $S+5D\nu_b(S)/4$, a fixed constant. Any earlier stop at $i=P-1$ with negative $w$ already gave offset at most $H+o(h)$. This proves the claim.

## 5. The two ranges

A repetition at $i\ge Q+h^3$ gives $w=O_b(h)$ on every subsequent nonnegative portion. On $[Q,2Q)$ subtract $Q$ from the clock and use the late-entry bound at $A$, since the reset and all later entries are $O_b(h)$ and the delay is at least $h^3$. On the remaining intervals $[jQ,(j+1)Q)$, $2\le j\le D$, the coefficient is at most $A-1$ and [FiniteBounds](../common/FiniteBounds.md) gives the linear peak from that floor. This excludes another repetition. A negative arrival at $i=P-1$ is already small. Otherwise the offset at the next block is in $[P-O_b(h),P+H+o(h)]$, using (3) also for the last output.

If the first repetition is at $i\le R_0$, its reset is $O_b(h)$, so the upper bound of Section 1 forces any further repetition to be later than $Q+h^3$ for large $h$. With none, Section 4 applies. No repetition at all also gives Section 4. This proves (1) by the two ranges of PhaseBridgeEntry.

For the upper interval in (2) use the upper bound of Section 1 from $w_0\le\epsilon_bP$, or from a fresh entry after a negative state. It rules out all but a late repetition.

For the lower interval take $f\ge L$ so large that $A+1+Df\ge c_*$. Decrease $\epsilon_b$ to at most $b^{-f}/2$. Set $U=P/b^f$. For $0\le z\le\epsilon_bP$ the initial $w=P-1-z$ is above $P-U$. Until the first repetition its excess over $P-U$ obeys the exact comparison at coefficient $A+1+Df$ by $s(P-U)=Df$. It starts nonnegative. Section 2 forces the target $U$ by clock $U/b\le R_0$.

For sufficiently large $b$ we have $A+2D\ge7b/4$ by Section 1, so use $L=f=2$. To allow $z\le U+6bH$, suppose $w$ starts below $P-U$. The initial deficit there is at most $6bH$, and on any fixed number of initial steps while it is nonnegative its update is
$$
 r'=F(r)-H+1-(A+1)+s(i).
$$
This follows from $s(P-U-1)=H-1$ and complementation of the low digits. The decrease is $H-O_b(\log h)$ until the first crossing, so the excess becomes nonnegative by clock $6b+1$. The linear coefficient bound of Section 2 applies from this clock and gives the desired early repetition.

Finally take $L=f=1$, $U=Q$ and $z\le Q+3H/2$ with stable lifted phase at entry. The same deficit computation gives nonnegative excess over $P-Q$ by clock two. Its coefficient is $A+1+D$, its cost in SpeedB is $-A$, and the ordered residue is unchanged since $P-Q\equiv0\bmod D$. SpeedB gives the hit of $Q$ by $Q/b=R_0$. This proves the enlarged left interval. $\square$

In particular any path missed by this sufficient condition must repeat for the first time strictly between the two cutoffs in (1). Neither the entry into (2) nor the exclusion of this intermediate case for arbitrary earlier paths is assumed in the proof.
