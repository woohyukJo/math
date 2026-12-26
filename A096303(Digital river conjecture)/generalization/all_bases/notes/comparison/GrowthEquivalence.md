# One growth threshold and a repeatable path

Let $b\ge3$, $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$, $F(x)=x+s(x)$, and let $q\mid b$ be positive. Use integer states $x(t)\ge0$ at clock values $t=qi\ge0$. Consider the **upper comparison**
$$
 \begin{split}
 x(t+q)&\le F(x(t))+a-s(t),\\
 x(t)-t+a-q&\equiv 2^i p\pmod M . \tag{1}
 \end{split}
$$
Here $a$ is an integer. Use $M=m$, or use $M=D$ and the stable residues, i.e. the multiples of $2^\alpha$. The phase $p$ is fixed along the path and may be chosen from a nonempty set $\mathcal P$ permuted by $2^{b^{s_0}/q}$ for some $s_0\ge1$. Thus a whole doubling cycle is allowed, as are certain subsets. Arbitrary starting clocks are allowed. The peak $K_a(H)$ is the supremum of all states attained from initial values at most $H$, enlarged to include $H$. Allowing restarts from this floor gives the same peak.

**Theorem.** There is a computable integer $a_0$ with the following properties.

* For $a<a_0$ the bounded test of [FiniteBounds](../common/FiniteBounds.md) succeeds at $c=a+1$. In particular $K_a(H)=O_{b,q,a,\mathcal P}(1+H)$ uniformly over starting clocks.
* At $a=a_0$ there is an infinite path of (1) made by repeating a finite piece with translations. Its clock and position increments per copy are $c b^n$ and $c b^h$ for positive integers $c,n,h$. Thus $x(t)=b^{h-n}t+O(1)$ along this path. Such paths exist also at every $a>a_0$.
* The first coefficient in the exponential alternative of [GrowthGap](GrowthGap.md), the first coefficient permitting an infinite path from a finite floor, and the first coefficient with a nonzero record limit from zero in [CriticalSpeed](CriticalSpeed.md) are equal. At that coefficient the fastest critical speed is attained by a translated repetition.

The finite search described at the end decides the bounded versus growing alternative of (1). The proof changes the states allowed by an inequality. It gives no decision method for the meeting problem for the exact digital river.

## 1. A late entry bound at the first coefficient

Let $a$ be the first coefficient where the bounded test fails at every depth. We collect the facts needed from earlier estimates, explaining the uniformity in the clock. Constants below can depend on the fixed comparison data.
Write
$$
 E(v)=\sqrt{(1+v)\log(2+v)} .
$$

1. Such an $a$ exists. At very low coefficients a fixed floor is invariant and the bounded test succeeds, as in [GrowthGap, Section 4](GrowthGap.md). For large coefficients one may take $x(qi)=qi-d_i$ for $0\le d_i<M$ chosen to give the required residue, starting at large $i$. Indeed $s(qi-d_i)\ge s(qi)-d_i$, so $a\ge q+2M$ suffices. An infinite path cannot stay bounded because the clock costs are unbounded.
2. At $a$ the finite-floor peaks satisfy $\log_b K_a(H)\ge 2H/(3D)-O(\log H)$ by [GrowthGap, Section 2](GrowthGap.md). In particular all sufficiently large polynomial floors used below allow reaching twice the specified spatial scale. At $a-1$ we have the linear peak bound at every floor by the successful bounded test. Its late-entry consequence at $a$ is a peak $O(1+H)$ if the starting clock exceeds $C(1+H)^2$, by [FiniteBounds, Section 1](../common/FiniteBounds.md).
3. At coefficient $a$ we have the following implication for any sufficiently large integer $p'$ and any $n$:
$$
 n-p'\ge C E(\log(p'+2)),\qquad
 x(b^n)\le b^{p'}-(p')^3
 \quad\Longrightarrow\quad
 x(t)\le b^{p'}+C' p'\quad(t\ge b^n). \tag{2}
$$
Here and below such an estimate applies through the available part of the same path. This is the invariant in [ClockRates, Section 3](ClockRates.md) with the improved parameters of [SquareRootReturn, Section 5](SquareRootReturn.md). On $[b^n,b^{n+1})$ subtracting the clock prefix gives coefficient $a-1$. The gap delays any crossing of the pivot $b^{p'}$ until its excess can use the late-entry bound at $a$, from entries $O(p')$. For the delay the return length $(p')^{1+o(1)}$ from SquareRootReturn suffices. The final decreasing word in ClockRates restores the gap if the next endpoint is present. The bound inside the interval holds even if the word is incomplete. Iteration proves (2).

For clarity the phase arguments in these references also work at $M=D$ with stable residues. The prescribed phases are permuted under the stated translations. Subtracting a position prefix $Y$ and a clock prefix $T$ changes the coefficient to $a+s(Y)-s(T)$ when the suffixes fit, preserving $x-t+a-q$ modulo $D$. Subadditivity in a position excess gives an upper inequality with the same adjustment. To raise a coefficient by $w\ge0$ while keeping the same states, add $Jb^{s_0}$ to the clocks with $s(J)=w$. Subadditivity makes the inequality valid and the new initial phase is $2^{-Jb^{s_0}/q}p$, using the inverse permutation. These are the phase operations in the bounded test, the short test of GrowthGap and the proof of (2).

**Consequence.** Even at coefficient $a$, entry at height at most $H$ and clock at least
$$
 U_0(H)=(H+2)\exp\big(C_0 E(\log\log(H+3))\big) \tag{3}
$$
gives peak $O(1+H)$. Take $C_0$ large. On the rest of the power interval $[b^n,b^{n+1})$ containing the entry, the coefficient after subtracting $b^n$ is $a-1$ since $s(b^n+u)=1+s(u)$ for $0\le u<Db^n$. Thus the peak there, including its final output, is at most $C_1(1+H)$. Take $p'$ least above a fixed large cutoff with $b^{p'}\ge 2C_1(1+H)$. Then $p'=\log_b(2+H)+O(1)$, and (3) puts $n+1$ in the range of (2). This proves the consequence. Using the small exponent $p'$ here will let us count states on a much shorter interval than the spatial scale.

## 2. Consecutive scales with a common time ratio

Fix a large integer $N$, use the **same** entry bound $H=N^6$ for all $\lceil\sqrt N\rceil\le h\le N$, and put $L=b^h$. Write $n(h)$ for the least nonnegative integer $n$ for which a path of (1) from this floor reaches
$$
 L-h^4\quad\text{by clock } b^n.
$$
The path may start anywhere between clock zero and the hit. By Section 1 it can reach $2L$ at some finite time. We claim
$$
 h-O(1)\le n(h)\le h+O(E(\log h)). \tag{4}
$$
The lower bound follows from [LinearComparison](LinearComparison.md) since $H=o(L)$ uniformly. For the upper bound choose $n=h+\lceil C E(\log(h+2))\rceil$. If the path to $2L$ is already present at $b^n$ and has not reached $L-h^4$, (2) makes the later hit impossible. If it starts later, the first partial power interval gives peak $O(H)$ using $a-1$ and the next power endpoint again satisfies (2). This proves (4).

We use the following estimate at $B=b^{n(h)}$ for **any** path from floor $H$ on $[0,B]$:
$$
 \begin{array}{ll}
 x(t)<L-h^4 & (t\le B/b),\\
 x(t)\le L+C_2h & (t\le B).
 \end{array} \tag{5}
$$
The first line is minimality. On $[B/b,B)$ remove the clock prefix $B/b$. An excess above or at $L$ has coefficient $a$ on this translated clock, since $s(L)=1$. Its entry from below is $O(h)$ by the digit sum bound below $L$. The initial gap $h^4$, or the larger gap at a later fresh start, requires $\gg h^3$ updates to cross, using the same increment bound. Thus the late estimate in Section 1 applies throughout each such excess. This proves (5), and implies
$$
 n(h+1)\ge n(h)+1
$$
whenever both indices are in the range. The common choice of $H$ is essential.

The nondecreasing integers $n(h)-h$ take $O(E(\log N))$ values. The sum of $1/h$ over the range is $\tfrac12\log N+O(1)$. Hence one interval of constant difference has logarithm of the ratio of its endpoints at least $c_1\sqrt{\log N/\log\log N}$ for some fixed $c_1>0$. We may choose its left endpoint $h$ and
$$
 r=\left\lceil h\exp((\log h)^{1/5})\right\rceil,\qquad
 U=q\left\lceil h\exp((\log h)^{1/6})/q\right\rceil
$$
so that $n(h+r)=n(h)+r$. We have $U=o(r)$, $r=h^{1+o(1)}$, and $U>U_0(C h)$ for every fixed $C$ eventually.

Keep this $h$, $L=b^h$, $n=n(h)$ and $B=b^n$. Put $J=b^r$ and take one witnessing path for $h+r$. Its target is
$$
 JL-(h+r)^4\quad\text{by clock }JB . \tag{6}
$$

## 3. Where the long path has to be

Divide the clock into $J$ intervals $[jB,(j+1)B]$. Within interval $j$ use
$$
 u=t-jB,\qquad y=x(t)-jL .
$$
When $0\le y<L$ the rule in $y,u$ is exactly (1), with a rotated phase. For $y\ge0$ it is an upper comparison at $a$ by subadditivity even outside this range. A fresh crossing into $y\ge0$ has size $O(h+r)$, by the digit length below $jL$. This is less than $H$.

Consequently all intervals satisfy (5) for $y$ in their own coordinates. Indeed any path starting inside an interval from the original floor has $y\le H$. If the path continues to the next interval then (5) gives initial value at most $C_2 h$ in its new coordinates. Apply (5) on each nonnegative portion and proceed by induction. In particular the hit (6) is in the last interval.

For $1\le j<J$ the path is present at $jB$ and satisfies
$$
 -h^4\le x(jB)-jL\le C_2 h . \tag{7}
$$
In fact if the lower bound fails then a fresh crossing of $jL$ needs $\gg h^4/(h+r)$ steps and has height $O(h+r)$ above it. This delay exceeds $C(1+h+r)^2$ for any fixed $C$ eventually. The late-entry bound in the local clock confines the rest of this interval to $x\le jL+O(h+r)$, and the next boundary again misses its lower bound. The same argument applies if the path starts after the first boundary, in an interval $j\ge1$, because its original floor is far below $jL$. Neither case could reach (6).

Call an interval **regular** if $j\ge1$ and $b\nmid j$. For every complete regular interval with $j<J-1$ we have
$$
 0\le x(jB+U)-jL\le C_3 U . \tag{8}
$$
More precisely its final nonnegative portion, continuing to $u=B$, starts before $U$. To see this, a crossing into $y\ge0$ can only come from $x\ge(j-1)L$, since all jumps from below $jL$ are $O(h+r)=o(L)$. For $-L\le y<0$ the signed rule is
$$
 y'\le y+Dh-1+D\nu_b(j)-s(-1-y)+a-s(u), \tag{9}
$$
where $\nu_b(j)$ counts trailing zero digits. Hence the entry height in a regular interval is $O(h)$, independently of $r$. If the last entry were at or after $U$, (3) would confine that entire portion to height $O(h)$, contradicting (7) at the next boundary. If the portion begins at local time zero use (7) directly. The upper bound at $U$ follows from LinearComparison on this portion.

For all other complete intervals $1\le j<J-1$, the last entry into $y\ge0$ is before $h^3$ by the same argument with height $O(h+r)$ and the quadratic late-entry threshold. Thus negative values in every such interval occur only at polynomially small local clocks. Neither (7) nor (8) requires a monotonicity assumption on the states.

## 4. Keeping the path inside each spatial interval

We will repeat part of the path. A positive overshoot past $(j+1)L$ can see a different carry after translation. We remove this problem using the freedom in the upper inequality. On the complete intervals considered above the states can be modified so that
$$
 -L\le y<L\qquad(0\le u<B), \tag{10}
$$
with the same phases and the same values in (8). We only need intervals between two cuts of the form (8), so both neighboring boundaries are available whenever a boundary is changed. Here are the details.

**At the upper end.** For $0<u\le B$ replace $y\ge L$ by the largest integer $y^*<L$ in its residue modulo $M$. At $u=B$ this also sets the input at local clock zero in the following interval. We have $L-M\le y^*<L$ and
$$
 F(y^*)\ge L+Dh-C_4
$$
for a fixed $C_4$ by complementation. If $s(u)\le Dh-C_4-|a|$ and $u<B$, this input can reach any required output at most $L-1$. Otherwise the original overshoot at that input was only $O(1)$. We verify the latter assertion also at $u=B$ for use at the next interval.

By (5) the overshoot is at most $C_2h$. When $s(u)\ge Dh-O(1)$, the preceding fixed number $K$ of input clocks have digit costs at least $Dh-O_K(1)$, since $s(u-iq)\ge s(u)-s(iq)$. At $u=B$ use instead $s(B-iq)=Dn-s(iq-1)\ge Dh-O_K(1)$ by (4). In both cases all these clocks are available for a complete interval. While $y=L+z$ with $0\le z\le C_2h$, the increase is at most
$$
 1+s(z)+a-s(u_{\rm input})\le-Dh/2
$$
for large $h$, by subadditivity. A crossing from below $L$ in these steps has overshoot $O_K(1)$ since $F(L-1)=L-1+Dh$ is maximal below $L$ and a jump from $y<0$ cannot reach $L$. Taking $K>2C_2/D+3$ proves the assertion. If $u<B$, then $F(y^*)$ dominates the old local contribution $L+z+1+s(z)$ when $z=O(1)$. At $u=B$ the next interval now starts with $-M\le y<0$ in place of $0\le y=O(1)$. The right side of (9) at zero exceeds the old local upper bound $F(O(1))+a$. Thus the next step is valid in this case as well.

**At the lower end.** Take $A=b^{\lceil\log_b(h^4)\rceil}$. At each clock in an interval use as lower cutoff $y_*=-1-A-d$, $0\le d<M$, in the required residue modulo $M$. Raise any lower value to $y_*$. Neither boundary of an interval requires this change by (7) and the preceding upper adjustment.

For inputs $-L\le y<y_*$ of this residue, $-1-y\ge A+d+M$ and
$$
 F(-1-y)\ge A+d+M\ge A+1+2d=F(A+d).
$$
Therefore (9) at $y_*$ gives at least the old upper bound. For an input $y<-L$ the full old bound is at most $-L+O(h+r)$ in local coordinates and the same conclusion holds. Finally, whenever we raise an output, its input occurs before $h^3$ by Section 3. At such a clock every adjusted negative input $y\ge-1-A-(M-1)$ permits an output at least $-A$ by (9), since both low digit costs are $O(\log h)$. Every adjusted nonnegative input also permits this. This verifies all changes, including simultaneous changes to an input and its output. The values in (8) are untouched since $U<B/b$.

## 5. A segment that can be translated indefinitely

Let $\ell$ be a common period of doubling on the allowed stable residues, using the whole stable group if necessary. We may take $\ell=1$ if $m=1$ and otherwise the multiplicative order of $2$ modulo $m$, so $\ell\le b-2$. Consider the regular indices
$$
 j_0=1,\qquad j_l=1+\ell\sum_{i=1}^l b^i,\quad 1\le l\le r-1 .
$$
These are below $J-1$ for large $r$. By (8) the $r$ integer values at the cuts $j_lB+U$, measured from $j_lL$, lie in $[0,C_3 U]$. Since $U=o(r)$ they cannot strictly decrease at every step. Choose a consecutive pair with the latter value at least the former. Write
$$
 j=j_{l-1},\qquad c=\ell b^l .
$$

Take the adjusted path between the two cuts, lowering the final value in local coordinates to the initial one. The two residues agree because $cB/q$ is a multiple of $\ell$ and $cB\equiv cL\bmod M$. Repeat this segment, translating each new copy by $cB$ in clock and $cL$ in position. All residues are valid. In the nonnegative part of (10) the local rule is unchanged. Negative inputs can occur only at indices $j<j'\le j+c$ since the initial regular interval is on its last nonnegative portion at the cut. Every such $j'$ has at most $l$ trailing zeros, since $0<j'<b^{l+1}$. Hence
$$
 \nu_b(j'+kc)\ge\nu_b(j')\qquad(k\ge0).
$$
The right side of (9) can only increase under the translations. This proves (1) for every copy, including its last step. We have constructed an infinite path of positive speed $L/B$ from one finite piece.

At any higher coefficient a fixed clock translation as in Section 1 preserves the path, with the same speed. Below $a$ the linear bound in the starting height excludes every nonzero record limit from zero, and bounded trajectories cannot survive indefinitely. This proves the equality of the three thresholds.

## 6. Attaining the fastest speed

There is a useful strengthening. Let $V=b^v$ be the fastest critical speed of [CriticalSpeed, Sections 4–5](CriticalSpeed.md), measuring by clock time. Its line is attainable as a record limit on $[0,3]$. The proof there applies also to stable phases modulo $D$ since it uses the prefix translations verified in Section 1.

Along the sequence realizing the line let $S$ be the clock scaling power and set $b^N=VS$. At $S/b$ the record is below $b^N$ by a fixed fraction of $b^N$. Consequently at $S$ the state is at most $b^N+O(N)$ by exactly the second part of (5), subtracting the clock prefix $S/b$ and the position prefix $b^N$. The path is present throughout $[S/b,2S]$ for large scales since the limiting record grows strictly on the larger interval.

We must have $x(2S)\ge2b^N-N^4$. Otherwise on $[2S,3S)$ subtract $2S$ from the clock and use the excess over $2b^N$. Both prefixes have digit sum two since $b\ge3$. The gap again delays any entry into this excess until only height $O(N)$ is accessible there. This contradicts the record limit at $5S/2$, even if the path ends before $3S$.

On $[S,2S]$ use the last nonnegative portion of $x-b^N$, with the clock translated by $S$. Its entry is $O(N)$, whether present at $S$ or supplied by a crossing. The endpoint is at least $b^N-N^4$. This gives $n(N)\le N-v$ in Section 2 for arbitrarily large $N$. Using precisely these $N$, monotonicity there implies $n(h)-h\le-v$ on the entire range. The repeated path has speed $b^{h-n(h)}\ge V$, hence exactly $V$ by maximality.

## 7. Finite certificates

For the upper comparison a terminating search for the threshold is now available. Interleave the following finite checks over proposed integers $a$ and all finite sizes.

1. Require a successful bounded test of [FiniteBounds](../common/FiniteBounds.md) with $c=a$. This proves bounded growth for every coefficient at most $a-1$.
2. At coefficient $a$ require a finite piece of (1) from a clock $jB+U$ to $(j+c')B+U$ whose final position is its initial position plus $c'L$. Here $L=b^h$, $B=b^n$, $q\mid B$, $j,c'\ge1$, $0\le U<B$ is a clock, and $\ell\mid c'B/q$. At each input $t=iB+u$ with $0\le u<B$, check $-L\le x(t)-iL<L$. At every negative input in these coordinates require $\nu_b(i)\le\nu_b(c')$.

The proof in Section 5 shows that any such piece is sufficient. Sections 1–5 show that both checks succeed at the same integer after a finite amount of enumeration. All finite tests involve only integer arithmetic. The certificate may be very large. The [integer checker](verify_growth_equivalence.py) verifies individual pieces and replays examples at three ratios of space to clock. Its examples use generous coefficients. A separate [speed test](CertifiedSpeed.md) determines the maximum speed at the threshold.

At unit stride on a nonzero cycle in a sufficiently large radix, [PhaseSpeed](PhaseSpeed.md) also gives $V\le1$ for the ordered upper comparison modulo $D$. When $a\le1$, [UniformSpeedGap](UniformSpeedGap.md) gives the same bound in every radix under its phase hypothesis. Neither estimate yields equality of the upper threshold with the one for **exact** updates. $\square$
