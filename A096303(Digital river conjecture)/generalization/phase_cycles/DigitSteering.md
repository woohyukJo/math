# Steering a finite sequence of low digits with one drift

Fix $b\ge2$, $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$, $F(x)=x+s(x)$ and $T_d(x)=F(x)+d$. Write $B=b^c$ for a fixed power of the base. All starts and drifts are nonnegative integers.

**Theorem 1.** Fix $n\ge1$. For $d=d_0+D b^t U$ with $U$ uniform on $0,\ldots,L-1$, the law of
$$
 (T_d(x),T_d^2(x),\ldots,T_d^n(x))\bmod B
$$
is within $o(1)$ in total variation of the product of its first marginal and $n-1$ independent uniform residues modulo $B$ as $L\to\infty$. The error is uniform in $x,d_0,t\ge0$, with **no size restriction**. At $t=0$ the first marginal is also asymptotically uniform. The same holds for $d=d_0+b^t U$.

**Theorem 2.** Suppose $m\mid y-x$ and put $g=|F(y)-F(x)|>0$. Define
$$
 R(g)=\left\lceil\frac{g+1+s(g-1)}{D}\right\rceil,\qquad
 n_b=1+\max(1,\alpha).
$$
There is a constant $C_b$ such that every interval of at least $C_b b^{R(g)}$ consecutive drifts contains a $d$ in any prescribed class modulo $D$ with
$$
 T_d^{n_b}(x)=T_d^{n_b}(y). \tag{1}
$$
For $g=0$ the first step suffices. Thus the logarithmic separation of common representatives proved for $D\mid 2(y-x)$ in [ShiftedWindows](ShiftedWindows.md) extends to all equal phases.

Here the number of steps is fixed. ShiftedWindows gives a quantitative estimate with a growing number of steps under its size hypothesis.

## 1. A triangular recurrence

We prove a more general form of Theorem 1 by induction on $n$. For fixed positive integers $a_i$ with $\gcd(a_1,b)=1$ and arbitrary nonnegative integers $C_i$, put
$$
 Y_i=C_i+a_i b^t U+\sum_{j<i}s(Y_j),\qquad 1\le i\le n.
 \tag{2}
$$
The same conclusion holds for $(Y_i\bmod B)_i$, uniformly in all $C_i$ and $t$. For Theorem 1 use $C_i=x+i d_0+s(x)$ and $a_i=iD$ or $i$.

For $n=1$ the product assertion is exact. Uniformity at $t=0$ follows by counting residues. It suffices to prove the induction step for $L=b^l$ with $l\to\infty$. In general split the interval into consecutive blocks of length $b^{\lfloor(\log_b L)/2\rfloor}$ and a remainder of relative size $o(1)$. Absorb each left endpoint into the constants. Mixing the approximations retains the correct first marginal.

## 2. Two cuts independent of the sizes of the constants

Put $P=b^{t+l}$ and $E=nD(t+l)$. Outside probability $o(1)$ we can partition the choices of $U$ into a bounded number of integer intervals on each of which
$$
 Y_i=P Q_i+Z_i,\qquad
 Z_i=C'_i+a_i b^t U+\sum_{j<i}s(Z_j),\qquad 0\le Z_i<P,
 \tag{3}
$$
with fixed $Q_i$ and possibly signed constants $C'_i$.

Indeed, after fixing the quotients for $j<i$ on an interval, take
$$
 W_i=C_i+\sum_{j<i}s(Q_j)+a_i b^t U .
$$
The unaccounted sum of low digit sums is between zero and $E$. Split the interval according to $\lfloor W_i/P\rfloor$ and discard $W_i\bmod P\ge P-E$. There are at most $a_i+2$ pieces since $W_i$ varies by at most $a_i P$. Each loses at most $1+E/(a_i b^t)$ integers at its upper end. This is $O_{b,n}(1+l)$ uniformly in $t$. The quotient of $Y_i$ is now fixed and gives (3) by subtraction. Induction proves the claim, with large digit sums above $P$ included in $W_i$.

Set $l_1=\lfloor l/3\rfloor$, $l_2=\lfloor2l/3\rfloor$, $P_1=b^{t+l_1}$. Keep only full aligned blocks of length $b^{l_2}$ in these intervals, losing probability $O_{b,n,a}(b^{l_2-l})$. Condition on one block, so
$$
 U=U_*+u+b^{l_1}v,\quad
 0\le u<b^{l_1},\quad 0\le v<b^{l_2-l_1}
$$
with independent uniform $u,v$. Expose $u$ and discard if for any $i$
$$
 (C'_i+a_i b^t(U_*+u))\bmod P_1\ \ge P_1-E .
$$
The same spacing count costs $O_{b,n,a}((1+l)b^{-l_1})$. This decision leaves $v$ uniform. Dividing (3) at $P_1$ gives
$$
 Z_i=P_1(q_i+a_i v)+X_i,\qquad
 X_i=c_i+\sum_{j<i}\big(s(q_j+a_j v)+s(X_j)\big),\qquad 0\le X_i<P_1 .
 \tag{4}
$$
Here $q_i,c_i$ are quotient and remainder of $C'_i+a_i b^t(U_*+u)$ at $P_1$. The quotients are nonnegative since at $v=0$ the carry test fixes the quotient of the nonnegative $Z_i$. In particular $Y_1\bmod B$ is fixed and $Y_i\bmod B=X_i\bmod B$ when $l$ is large.

## 3. One switch with positive partial sums

We use consecutive disjoint blocks of $f$ digits of $v$ from low to high, leaving any final short block unused. Both $f$ and the parameters below depend only on $b,n,a$. Given the lower digits, let $p_i$ be the quotient of $q_i+a_i v_{\rm low}$ by the place value at the bottom of the current block. Here $v_{\rm low}$ denotes the value of the already chosen lower digits. A block value $w$ contributes the digits of $(p_i+a_i w)\bmod b^f$.

Choose $R$ with $b^R>a_1$ so large that
$$
 \delta_1=DR-1-s(a_1-1)>\sum_{i=2}^n s(a_i),
 \qquad \gcd(\delta_1,b)=1 .
$$
This is possible since $D$ is a unit modulo $b$. Choose $0\le w<w+1<b^f$ with
$$
 p_1+a_1 w\equiv b^R-1\bmod b^{R+1},\qquad
 \left\lfloor\frac{p_i+a_i w}{b^f}\right\rfloor
 =\left\lfloor\frac{p_i+a_i(w+1)}{b^f}\right\rfloor\quad(1\le i\le n).
 \tag{5}
$$
The congruence gives $b^{f-R-1}$ choices before the endpoint exclusion, since $a_1$ is a unit. Each floor equality rules out at most $a_i$ choices by counting crossings of multiples of $b^f$. A fixed sufficiently large $f$ works for all $p_i$.

Switch the block from $w+1$ to $w$. Denote the changes of the digit sums by $\delta_i$. Higher digits are unchanged by (5). The first change is exactly the specified $\delta_1$, since adding $a_1$ to a suffix $b^R-1$ with preceding digit zero replaces it by $b^R+(a_1-1)$. For all other indices $\delta_i\ge-s(a_i)$ by subadditivity. Thus
$$
 A_j=\sum_{i=1}^j\delta_i>0\quad(1\le j<n),
 \qquad \gcd(A_1,b)=1 . \tag{6}
$$
The vectors come from a finite set because only $f$ digits change.

## 4. Induction on the number of requested residues

At each block use a deterministic choice in (5), and expose whether the block equals either of the two selected values. On failure expose its digits. On success leave the orientation hidden. The quotients passed to later blocks coincide for the two orientations. Consequently later choices and tests do not use the hidden bits. The tests are independent with probability $2/b^f$, and conditional on the exposed information the successful orientations are independent fair bits. This also follows by counting the two equally likely continuations at each success.

With probability $1-o(1)$ there are at least a positive constant times $l$ successes, by the binomial variance bound. Among them select a most frequent vector $\delta$, expose all other orientations and the final short block. For the $J\gg_{b,n,a}l$ selected blocks let $Z$ count those set to $w$. Then
$$
 s(q_i+a_i v)=h_i+\delta_i Z,\qquad Z\sim{\rm Bin}(J,1/2)
$$
with $h_i$ the value when all selected blocks use $w+1$. In (4), $X_1=c_1$ is fixed. The remaining $n-1$ equations are
$$
 X_i=\left(c_i+s(c_1)+\sum_{j<i}h_j\right)
       +A_{i-1}Z+\sum_{2\le j<i}s(X_j),\qquad 2\le i\le n .
$$
By (6) this is (2) at $t=0$ with nonnegative constants and one fewer coordinate.

To apply induction, split the support of $Z$ into intervals of length $\lfloor J^{1/4}\rfloor$, with a possible shorter last interval. Averaging the probabilities on each interval costs $O(J^{-1/4})$ in total variation. Indeed the sum of the oscillations is at most twice the maximum atom by unimodality, and the central binomial bound gives maximum atom $O(J^{-1/2})$. The last short interval has mass $O(J^{-1/4})$. On each full interval absorb its left endpoint into the constants. The induction hypothesis gives independent uniform residues up to $o(1)$ since $t=0$, uniformly for the finitely many coefficient vectors. This holds conditionally while the first residue is fixed. Averaging and restoring the discarded events proves Theorem 1. $\square$

## 5. Folding a gap

For $g\ge1$ write $R=R(g)$. We have $g<DR<b^R$ by the binomial inequality. Consider a lower position $A b^R-1$ and an upper position $A b^R-1+g$ with $A>0$ and $b\nmid A$. After one step at any common drift their signed difference (upper minus lower in the original order) is
$$
 g+1+s(g-1)-DR=-h,\qquad
 0\le h<D,\qquad h\equiv-2g\bmod D .
 \tag{7}
$$
Indeed $s(A-1)=s(A)-1$ and the lower suffix consists of $R$ maximal digits. The order reverses unless the two points agree. Starting with $m\mid g$, at most $k=\max(1,\alpha)$ successive folds give zero. After $k$ folds the gap is divisible by $D$ and is less than $D$.

Interchange the initial starts so $F(y)-F(x)=g$. To place the first fold require
$$
 F(x)+d\equiv b^R-1\bmod b^{R+1}.
$$
Together with the prescribed drift modulo $D$ this gives one progression of step $D b^{R+1}$ by coprimality. All later nonzero gaps are less than $D$. To place every subsequent fold it suffices to prescribe one residue of $T_d^i(x)$ for each $2\le i\le k$ modulo the fixed power
$$
 B=b^{1+\max(\{R(j):1\le j<D\}\cup\{0\})}.
$$
At gap $j$ require the lower position to be $b^{R(j)}-1$ modulo $b^{R(j)+1}$. The order is known by (7), so if $x$ now gives the upper position add $j$ to that target. Lift to any residue modulo $B$. Once the gap is zero later residues need no constraints.

Theorem 1 with $t=R+1$ shows that any sufficiently long segment of the drift progression attains this list, since its limiting probability is at least $B^{-(k-1)}$. The required number of terms depends only on $b$. Multiplying by the step gives the asserted $C_b b^R$. The first step creates the gap $g$, and the $k$ folds prove (1). $\square$

## 6. Consequences for arbitrary input sizes

**Separation.** Suppose an interval of $L$ drifts contains a prescribed class modulo $D$ on which the same two starts stay distinct through time $n_b$. If $x\equiv y\bmod m$, then for large $L$
$$
 |F(y)-F(x)|\ge D\log_b L-D\log_b\log_b L-O_b(1). \tag{8}
$$
Indeed $g=0$ is impossible, and $L<C_b b^{R(g)}$. If $g\le D\log_b L$, use $s(g-1)\le D(1+\log_b g)$ in this inequality. Larger gaps already suffice.

This applies to every equal-phase pair of a common transversal in [CommonTransversals](CommonTransversals.md) and also to **every** $A_J$ for $J\in O$ in [TowerPartitions](TowerPartitions.md). In the latter case take the interval of drifts with $d,d-1\in I$ and the class $d\equiv J+1\bmod D$. The first $n_b$ steps are below the last boundary since $H_z+n_b(P+Dk_z)<b^{k_z}$. In both applications with $P=b^h$ and $L=\lfloor P/h^{57D+4}\rfloor$, the lower bound is $Dh-O_b(\log h)$. The bound is on first images. A long carry can separate the first images of adjacent positions.

**Density for bounded first gaps.** Fix $G$. As the length of a drift interval goes to infinity, the proportion of drifts giving equal-time coalescence tends to one uniformly over $x\equiv y\bmod m$ with $|F(y)-F(x)|\le G$, even within a prescribed class modulo $D$. For any fixed $n$ apply Theorem 1 with $t=0$ and $B=b^{\lceil2\log_b n\rceil}$, starting the gap comparison after the first step. The [finite-window coupling](LocalMeeting.md) bounds the limiting upper proportion of failures through time $n+1$ by $O_b((1+G)/\sqrt n)$. Now let $n$ tend to infinity. A union bound gives simultaneous coalescence for a bounded number of such pairs.

The [integer examples](verify_steering.py) check (5), (6), the effect of a switch on feedback, and (7). They also include actual fixed-drift orbits. The uniform assertions above use the hand proof. The choice of drift remains essential in this argument. It does not establish meeting at any given drift.
