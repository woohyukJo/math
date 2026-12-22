# A four-block meeting argument in base seven

Let $s=s_7$ and $T_e(x)=x+s(x)+e$ on $x\ge0$, $x+e>0$, for a fixed integer $e\ge0$. A meeting permits different numbers of steps.

**Theorem.** Two starts $x,y$ meet if and only if
$$
 3\mid x+e\quad\Longleftrightarrow\quad 3\mid y+e .
$$
In particular $R_7(e)=2$. The argument contains one computational crossing inequality in [SevenWindow](SevenWindow.md), with a [reproducible integer check](verify_seven_window.py). The [coefficient-one first passage](LeanSevenExit.md) and [coefficient-three delay](LeanSevenWindow.md) have been formalized. The [complete Lean proof](LeanSevenComplete.md) uses a linear correction to the exponent and a different finite comparison.

The necessary condition follows from $T_e(x)+e\equiv 2(x+e)\bmod 6$. Both labels occur. The [zero-label result](../../zero_cycle/notes/AlignedZero.md) handles the multiples of three. We prove sufficiency on the remaining label.

## 1. Choice of the four blocks

Use [SevenTerminal](SevenTerminal.md), with
$$
 h=7^l-l^2,\quad H=6h,\quad P=7^h,\quad Q=P/7,\quad R=P/49,\quad L=P/343,\quad B=P^2.
$$
There $d=P-H-1$, $d'=246l+O(\log l)$, and $M=N7^\tau-1$ with $s(N)=d'-e$, $7\nmid N$, $\tau=(d+1-d')/6$. Take $N$ to be the least integer of the prescribed sum. For $a=4,3,2,1$ the block beginning at $(M+1-a)B$ has width $B$ and effective drift
$$
 d_a=s(M+1-a)+e=P-H-a,
$$
since $M$ ends in a 6. Within it, the local map is $T_{d_a}$ until the first arrival at or above the next boundary.

All starts below $(M-4)B$ first cross that cutoff with overshoot less than $B$ for large $l$, since the digit length below it is $O(P)$ by the choice of $N,\tau$. In the next block of width $B$ the drift is $P-H-5$, so the overshoot into block 4 is at most $P+H$ by the bound $2H$ on suffix sums. We allow this entire interval of offsets. All subsequent actual positions have even shifted residue, either 2 or 4 modulo 6.

Block 1 merges the two phases from the ranges of SevenTerminal. By [SevenPenultimate](SevenPenultimate.md), it suffices that arrivals in block 2 have offsets
$$
 [0,Q+8H]\quad\text{or}\quad[P-o(P),P+H+o(H)]. \tag{1}
$$
We verify this by following blocks 4 and 3. The two key comparisons discriminate between small and large positions at a particular clock.

## 2. Clock conventions and bounds

Write $Z$ for local position in block $a$ and use $Z=(i+1)P-1-w$. Starting at $i=0$, the tentative update is
$$
 W=\begin{cases}
 F(w)+a-s(i),& w\ge0,\\
 w+H+a-s(-1-w)-s(i+1),&w<0 ,
 \end{cases}\qquad F(w)=w+s(w)\quad(w\ge0). \tag{2}
$$
For $W\ge P$ keep $i$ and set $w=W-P$. This is a repetition at input index $i$. Otherwise advance $i$ by one with $w=W$. In particular a first hit of $P$ at output clock $C$ counts as a repetition at $C-1$. The reset is nonnegative and at most $H+a$. Each operation uses one physical step. The congruence $w-i+a-1\equiv -(Z+d_a)\bmod6$ gives alternating aligned phases on each portion without a repetition. All translations below preserve the aligned pair after adjusting the coefficient by the difference of prefix weights.

On negative portions $y=-1-w$ obeys $y'=F(y)-a-s(P-2-i)$ up to $i=P-2$. Entry heights are at most $H+O(1)$ or, at the beginning, $H+o(H)$. By [AnyStride](../../all_bases/notes/comparison/AnyStride.md) the peak is at most $H+o(H)$. These estimates validate $-P<w<P$ at all inputs. A repeated index is followed by an advance since the reset size is $O(H)$. There are two possibilities at the next boundary.

* If $i=P-1$ and $w<0$, the offset at the next boundary is $-1-w\le H+o(H)$.
* Otherwise at $i=P$ the offset is $P-1-w$. A negative $w$ here has magnitude at most $H+O(1)$ by the preceding nonnegative input.

A comparison through clock $P$ below may be stopped at the first type of arrival, which always meets our desired small-offset bound.

We will use three observations.

**Late reset.** If a repetition occurs at an index at least $(a-1)Q+\delta P$ for fixed $\delta>0$, all subsequent nonnegative heights are polynomial in $h$ through the end. On the remainder of $[(a-1)Q,aQ)$ the coefficient after translation is 1 and the entries are delayed by at least $\delta P$. On later $Q$ blocks the coefficients are nonpositive. Use [SevenHand](SevenHand.md), Section 3, successively, allowing the $O(H)$ fresh entries from below. Thus no further repetition occurs, and the next offset is at most $H+o(H)$ or belongs to $[P-o(P),P+H+o(H)]$.

**Retention of a level.** If $J=bS$, $1\le b\le6$, $S=Q$ or $R$, has been reached, the deficit $r=J-1-w$ stays at most $H+o(H)$ until the next repetition or the specified end. Here we use the estimate for $S=R$ only through clock $Q$. Each fall injects at most $H+O(1)$. On the following portion $r<S$ the rule is
$$
 r'=F(r)-6\log_7 S-(b-1)-a+s(i).
$$
This is a reverse comparison with fixed coefficient after complementing $i$ below $P$ (below $Q$ for $S=R$). The unrestricted reverse estimate gives the claimed bound, justifying $r<S$ and $w\ge0$ there by first crossing.

**Fresh clock.** At $i=(a-1)Q$ use local coefficient 1, or at $i=Q$ in block 3 use local coefficient 2. A nonnegative input is already a checkpoint in the respective comparison. A negative input has size at most $H+o(H)$, so the next input is either nonnegative or negative of size $o(H)$. In the second case the following input is $H-o(H)$ up to a bounded term. At local clock 1 a nonnegative input at coefficient 1 cannot be zero by its residue. These are all checkpoints in SevenHand or [SevenCheckpoints](SevenCheckpoints.md), Section 2. Consequently, absent a repetition, the level equal to the remaining clock length is attained by the end. Indeed the leading clock digit adds without carry for all the remaining inputs. If a repetition occurs at the starting index, the same reasoning applies to the reset.

## 3. The split at clock $Q$ of block 4

We prove that at the first arrival at clock $Q$ one has
$$
 w_Q\ge R-H-o(H)\qquad\text{or}\qquad
 w_Q\le 4L+o(P). \tag{3}
$$
Consider $3R\le i\le Q$ and keep only the suffix starting at the last reset in $[3R,Q)$ if there is one. On this suffix use $t=i-3R$ and coefficient 1, since $s(3R+t)=3+s(t)$ for $0\le t<4R$. If $R$ is attained on this suffix, retention proves the first alternative. Suppose henceforth that it is not.

Use four intervals $jR\le t<(j+1)R$, $j=0,1,2,3$. On each, when present and nonnegative, the excess $z=w-jL$ satisfies the coefficient-one comparison on $u=t-jR$. Indeed $s(jL+z)=j+s(z)$ for $0\le z<(7-j)L$ and $s(jR+u)=j+s(u)$. Every entry from below has height $O(H)$, as does an initial reset. If a checkpoint $z\ge u$ occurs by $u=L$, it forces attainment of $(7-j)L$ by that local clock value, hence of $R$ by the end of the interval. This contradicts our assumption. In particular the nonnegative excess cannot already be present at $u=0$.

Here are details justifying the resulting bound $z\le L+o(P)$ at the end of the interval, also when the suffix starts partway through it. On $0\le u\le L$ there is strict lag. During the last $D=L/7$ clocks before $L$ subtract $6D$ from the excess and clock. The translated excess is initially absent by lag. Original fresh entries are below $6D$, and crossings from below inject at most $6\log_7 D$ by the digit sum at $6D-1$ and the prefix cost 6. The strict-lag estimate of SevenHand, Section 3, now gives $z_L\le L-D/2$ if present. For $L\le u<2L$ the excess above $L$ has coefficient 1 on the new clock. The gap delays every first crossing by at least $D/O(h)$ steps since the gains are $O(h)$. Fresh entries into $z$ also start below $L-D/2$. Thus the translated excess has polynomial peak by the late-entry bound. Each subsequent length-$L$ interval has coefficient at most zero above $L$ and preserves a polynomial bound. This gives $w\le (j+1)L+o(P)$ at each end where the suffix is present, proving (3) for $j=3$.

## 4. From block 4 to block 3

On $i=Q+t$, $0\le t<6Q$, the nonnegative rule is (1) of [SevenWindow](SevenWindow.md) at coefficient 3. In the smaller case of (3), that theorem excludes any repetition up through input index $3Q+\delta P$, for example with $\delta=7^{-6}$. Each nonnegative entry from below is also covered by the same theorem since its size is $O(H)$. In the larger case of (3), [SevenEarly](SevenEarly.md) forces a repetition by input index $3Q-1$. From its reset apply SevenWindow on the same local clock, at the actual reset index. This excludes any further repetition up through $3Q+\delta P$.

Thus on either route there is no repetition in $[3Q,3Q+\delta P]$. If there is a later repetition, the late-reset observation applies. Otherwise the fresh clock at $3Q$ gives attainment of $4Q$ by $P$ and retention gives $w_P\ge4Q-H-o(H)$ when needed. The possible first arrivals in block 3 therefore have offsets in
$$
 [0,3Q+H+o(H)]\quad\text{or}\quad[P-o(P),P+H+o(H)]. \tag{4}
$$

## 5. From block 3 to block 2

In the left interval of (4) we have $w_0\ge4Q-1-H-o(H)$. From below $4Q$, the deficit $r=4Q-1-w$ has $r'=F(r)-H+s(i)$ while $r<Q$ on the first steps. Hence the level is reached within two steps. Above it the local coefficient is 7 up to the target $P$, and Section 3 of SevenCheckpoints forces the remaining $3Q$ by clock $3Q/7<Q$. A repetition therefore occurs before $Q$. From the reset, SevenWindow excludes any subsequent repetition through $2Q+\delta P$. In the right interval of (4), the initial nonnegative height, if present, is $o(P)$, and SevenWindow gives this exclusion directly from clock zero. Entries from negative portions are again covered.

There is no repetition in $[Q,2Q+\delta P]$. A later repetition gives the late-reset conclusion. If none occurs, the fresh clock at $Q$ gives attainment of $6Q$ by $P$. Retention gives $w_P\ge6Q-H-o(H)$ when needed. Thus all arrivals in block 2 satisfy (1), as required.

SevenPenultimate and SevenTerminal now send all the indicated incoming orbits to one common point. The initial cutoffs tend to infinity with $l$. Given any two fixed starts of nonzero label, taking a sufficiently large cutoff proves their meeting. $\square$
