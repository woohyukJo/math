# First passage and growing intervals in base eight

Put $s=s_8$, $F(x)=x+s(x)$ and $A_1=\{1,2,4\}$, $A_2=\{3,6,5\}$. All phase calculations here are modulo 7. For $a=1,2$ use
$$
 v'=F(v)+a-s(i),\qquad v-i+a-1\in A_a,\qquad i'=i+1. \tag{1}
$$
Write $P=8^h$, $H=7h$. The finite arithmetic below is reproducible using the [exit verifier](verify_eight_exit.py).

**Theorem.** Start at clock 0 or 1 with a nonnegative input, or at clock 2 with input at least 10. Suppose the input is bounded by any fixed polynomial in $h$. For all sufficiently large $h$ there is no negative output before the first passage of $P$. Its output clock and value are $P-t,P+w$ with
$$
 \begin{array}{c|ccc}
 a&\multicolumn{3}{c}{(t,w)}\\\hline
 1&(39,5)&(44,7)&(47,3)\\
 2&(378,5)&(405,12)&(416,2).
 \end{array} \tag{2}
$$
The three possibilities correspond to distinct phases, since the initial phase can be recovered from the output and the elapsed time.

**Consequence for actual rivers.** For each fixed $e\ge0$ use the corresponding placements of [EightTerminal](EightTerminal.md), including the indicated $h$ for each $a$. At all sufficiently large levels, all nonnegative offsets
$$
 z\in[0,H+o(H)]\ \cup\ [P-h^b,P+H+o(H)],\qquad b>0\ \text{fixed}, \tag{3}
$$
of shifted label $-A_a$ at the beginning of that block reach its prescribed common point. Each allowance is uniform for any specified function of the indicated order. We prove this in Section 6.

## 1. A lower estimate using the aligned exit test

Let $B=8^4$, $U=8^5$. We first prove attainment of every target $E$ divisible by $B$ by clock $E$, from the starting conditions above with initial state below $E$. We use the waiting argument of [FiniteExit](../../all_bases/notes/common/FiniteExit.md), Section 2, with the following explicit bounds in place of the large-parameter hypotheses of that note.

Within a block of length $B$ the test reads (1) at local clocks $j,\ldots,B-1$ for all inputs in $[0,B)$ of the indicated label at $j$. Stop at the first negative output or the first value at least $B$. Here are sufficient results, computed by the function `local` in the verifier. It records the first exit by backward recursion on the input clock.

* At $0\le j\le9$ every input exits by clock $B$. A negative exit requires $j\ge2$ and input less than 10. Its local output clock $t$ is at most 8 if $j\le8$, and at most 16 otherwise.
* At $10\le j\le17$ every input at least 400 exits through the top.
* For a negative exit with displacement $r=-1-v_{\rm out}$ we have $0\le r\le8$. The expression
$$
 K+a-2-F(r)-s(t)
$$
is at least 10 for $K=28$ when $j\le8$, and at least 400 for $K=518$ in all cases.

If position and clock are translated by a multiple $C$ of $B$, both prefixes cancel within the block. A negative local output is allowed when $C>0$. Its next local value is the last expression with $K=7\nu_8(C)$ by complementation. Thus when $28\le K<518$ any entry by local clock 7 works, and at $K\ge518$ any entry by 9 works. In both cases a short negative exit is repaired on the next step, by the finite test. At $C=0$ the initial hypotheses exclude negative exits.

To justify those starting clocks, suppose a boundary $C$ has been reached early and the state falls below it before clock $C$. Follow the rule in FiniteExit. At the falling input take the highest differing digit $m$ of position and clock, replace $C$ by the next multiple of $8^m$ above the clock, and put $K=7m$. The new boundary is at least the old one and no greater than the input. Indeed the old one was attained within the preceding block of length $8^{\nu_8(C)}$, and the same property holds for the new one. In particular $m\ge4$. With $j=C-1-i$ and deficit $r=C-1-v$, the first deficit is at most $K-2-a-s(j)$, and the continuation below the boundary obeys
$$
 r'=F(r)-a-s(j).
$$
If still below at clock $C$, use $r'=F(r)-K+1-a+s(t)$ on clocks $C+t$. These formulas apply for $r<8^m$.

Write $R_c(Y)$ for the unrestricted peak on a decreasing clock at coefficient $c$ with floor $Y$, as in FiniteExit. Through clock $C$ the deficit is bounded by $R_{-1}(K)$. For $K<518$ use the ceilings
$$
\begin{array}{c|rrrr}
K&28\ldots63&70\ldots126&133\ldots350&357\ldots511\\\hline
V&105&226&609&674 .
\end{array}
$$
For each range use the upper endpoint as floor and start at $V$. The decreasing word of length $B$ with coefficient $-1$ stays at most at $V$, using $\max_{x\le r}F(x)$ instead of $F(r)$ and restoring the floor. Concatenation proves the bound on arbitrary decreasing intervals. From $V$ and the lower endpoint as $K$, the post-boundary rule with coefficient $a=1$ makes the deficit negative within seven steps. Both checks are in `bounds`.

For $K\ge518$ put $p=\lfloor\log_8 K\rfloor$. Subtracting the pivot $8^{p+1}$ gives
$$
 R_{-1}(K)\le8^{p+1}+R_0(7(p+1)).
$$
For $3\le p\le8$ the last term is at most 162 by the word at floor 64 in the same verifier. For $9\le p\le72$ use the word at floor 512 to bound it by $740<8^{p-1}$. For $p\ge73$ use strong induction with $k=\lceil\log_8(7(p+1))\rceil$. The preceding bounds give $R_0(7k)\le8^k$ since $4\le k<p$. The one-coefficient raise of FiniteExit, Section 1, with depth $2k+1$ gives $R_1(7k)<8^{4k+2}$. Subtracting $8^k$ gives
$$
 R_0(7(p+1))\le8^k+R_1(7k)<8^{p-1}
$$
by $4k+4<p$ from $p=73$ onwards. The resulting ceiling on $r$ is at most $8.32K$, with digit sum at most $7(p+1)+1$. Nine post-boundary steps suffice since
$$
 9(K-7(p+1)-1)-\sum_{t=0}^8s(t)>8.32K
$$
already at $K=518$ and on each subsequent power range. The ceilings above are below $8^m$, verifying the range of the deficit formulas.

The finite exit and waiting procedures can therefore alternate until $E$ is reached. A boundary adopted during a fall is strictly below $E$ unless the target has already been reached. Each ordinary block advances the boundary by $B$. If the input is already beyond the next boundary, take the highest already reached multiple of $B$ only by advancing through successive intermediate boundaries, waiting to their clocks as in FiniteExit. This proves the lower estimate with positivity until attainment.

## 2. Small coefficients and arbitrary floors

Allow upper inequalities with entries up to a floor and the residue condition $v-i+c-1\in A_a$ at coefficient $c$. On a length-$U$ block at $c=a-1$, floor 140 gives peak at most 1200 and endpoint at most 133. The verifier takes the larger of the preceding bound and the floor, rounds down to the prescribed residue at that input, and maximizes $F$ over the permitted residue below it. Since digit sums are at most 35 in the tested range, only the last 36 integers need be considered.

For a coefficient decrease by $d\ge0$ subtract $\delta=d\bmod7$ from the state. Subadditivity gives $F(x+\delta)\le F(x)+2\delta$, hence the required upper inequality at the old coefficient. A state below $\delta$ cannot cross to $\delta$ without restart, since $2(\delta-1)+1-d<\delta$. Thus all $c\le a-1$ have peak at most 1206 and return to 140. This concatenates on longer aligned blocks by removing the high clock prefix. In such translations and all those below the change of coefficient compensates the residue change, since digit sums equal their arguments modulo 7.

For floor $8^p$, $p\ge3$, put $b=p+4$. There is a peak below $2\cdot8^b$ and return to the floor at every power $8^n$ with $n\ge2b+2$. Use strong induction. For $3\le p\le15$ the first $U$ steps cannot reach $8^b$, by
$$
 8^p+(7b+1)U<8^b .
$$
On each subsequent such block, the excess over $8^b$ has coefficient at most $c$ on the local clock and crossing entries at most $7b+1\le140$. The preceding test applies to the excess. For $p\ge16$ use blocks of length $8^{2p'+10}$ with $p'=\max(3,\lceil\log_8(7b+1)\rceil)$. Then $p'<p$, $8^p+(7b+1)8^{2p'+10}<8^b$ and $2\cdot8^{p'+4}<8^b$. These follow at 16 and throughout $p'=3$ directly, and for $p'>3$ by $8^{p'}<8(7b+1)$. The induction hypothesis now applies to the excess. In both ranges the peak follows. On the final $8^{b+1}$ steps the clock cost is at least $7(b+1)$ against position sum at most $7b+1$ and coefficient at most 1. This proves return.

## 3. A weighted delay

Put $r=22/25$, $L=\sum_{j=0}^7r^j$. For the fixed $a$ let $g(j)$ be the least integer at least $j$ with $g(j)-1\bmod7\in A_a$. Then $g(j)\le j+3$. Use the scalar cost
$$
 b_j=r^{a-g(j)},\qquad C(0)=0,\quad
 C(y)=\min_{1\le j\le y}\big(C(y-j)+r^{s(y-j)}b_j\big).
$$
As in [SevenCost](../../base07/notes/SevenCost.md), $C$ is nondecreasing and the increase of $C$ on an update at coefficient $a$ is at most $r^{s(i)}$. Indeed the largest permitted increase $l$ has $l-1\bmod7\in A_a$. Any positive jump $j\le l$ has $g(j)\le l$.

Write $B_k=C(8^k-1)$,
$$
 D(t)=\max(0,\min(b_{t+1},r^{a-3}(r^{-t}-r^{-2}))),\qquad
 E_k=\sup_{t\ge0}\big(C(t)-r^{7k-1}D(t)\big).
$$
Then
$$
 B_{k+1}\ge L B_k-(L-1)E_k .
$$
For completeness, at $N=j8^k$, $1\le j\le7$, prove $C(N+t)\ge C(N-1)+r^j(C(t)-E_k)$ for $0\le t<8^k$ by induction on $t$. Jumps from within the block use the induction directly. From $N-1$ use the term $b_{t+1}$. From $N-d$, $d\ge2$, subtract the upper bound on the deficit to $C(N-1)$ given by a jump of length $d-1$. The difference of jump charges before the digit factor is nonnegative and at least $r^{a-d}(r^{-t}-r^{-2})$. Use $s(N-d)\le j-2+7k$ to get the stated lower bound. Adding at the successive block ends gives the recurrence.

The function `cost` computes the first 512 costs exactly. In $E_3,E_4,E_5$ only $t<64$ need be tested. Indeed $C(t)\le b_7+m t/7$, $m=b_7 r^7$, by jumps of length seven. For $t\ge64$, $D(t)\ge r^{a-1-t}$ since $1-r^{62}\ge r^2$. The upper bound on the difference for $k\le5$ is negative at 64 and decreasing thereafter. For $k\ge6$ use $E_k\le b_7+mk$ by the same estimate from $t=7k$ (here $1-r^{40}\ge r^2$ suffices), and $r^{a-2-u}\ge m u/7$ for $u\ge0$ by $\exp(1)\log(1/r)>m/7$. Thus
$$
 \frac{B_n}{L^{n-1}}\ge
 \frac{B_3}{L^2}-(L-1)\sum_{k=3}^5\frac{E_k}{L^k}
 -L^{-5}(b_7+m(6+1/(L-1)))>1.007\quad(n\ge3).
$$

## 4. Approaching the last block

Consider a clock block of length $V=8^k$, $k\ge10$, with entries up to $7k+7$. An exceptional polynomial initial entry is allowed at $k=h-1$. No attainment of $V$ is possible by clock $V/8+V/8^5$. Indeed the entry is less than $8^{k-7}$, so its cost is at most $b_1 L^{k-7}$ by single jumps. Even with that cost included the available total divided by $L^{k-1}$ is at most $1+r/L^4+b_1/L^6<1.007$.

On the remaining blocks of length $V/8^5$ each clock prefix has sum at least 2. Thus excess over $V$ has coefficient at most $a-1$ and crossing entries at most $7k$. For $k\le20$ Section 2 with floor 140 applies. In the last $8^4$ steps every old excess decreases by at least one per step, since the input clock costs at least $7(k-4)$ and the excess has sum at most 28. For $k\ge21$ use $p=\max(3,\lceil\log_8(7k)\rceil)$ in Section 2, since $k-5\ge2p+10$. Its last $8^{p+5}$ steps likewise force strict decrease by the peak bound. In both cases the full peak is below $2V$ and the endpoint at most $V+7k$.

Use the seven consecutive blocks of length $V$ from $P-8V$ to $P-V$ for $k=h-1,h-2,\ldots,10$. At block origin $J$ translate position and clock by $J$ on nonnegative excesses, using subadditivity for position. A crossing from below injects at most $7\nu_8(J)+a-2\le7k+7$ by $F(J-1)$, and the preceding end allowance also fits. The maximum below $J$ is indeed $F(J-1)$ since $s(J-1)=7h-s((P-J)/V)$ and the final full length-$V$ block has fixed prefix. Thus no premature attainment of $P$ occurs.

From $P-8^{10}$ continue in blocks of length $B$ to $I=P-U$. The same injection estimate is at most 70, since the orders are at most 10. A common floor of 120 suffices. The second upper test in `bounds` gives peak below $2B$ and end below $B$ in translated coordinates. This also excludes reaching $I$ before the last such block, as each earlier peak is below the next but one boundary.

## 5. Reading the final word

By Section 1, $I$ has been attained by clock $I$, and by Section 4 this occurred in its last preceding block and $v_I<I$. After the hit any fall below $I$ starts the deficit $I-1-v$ with entry at most 35, since $\nu_8(I)=5$ and a state above $I$ in that last block is less than $I+B$. Section 1 therefore gives $0\le I-1-v_I\le105$. In the last $U$ clocks put $z=v-I$. The rule up to the first upper crossing is
$$
 z'=z+a-s(u)+
 \begin{cases}
 s(z),&z\ge0,\\
 34-s(-1-z),&z<0 ,
 \end{cases}
 \qquad u=i-I.
$$
The function `last` checks the 106 possible deficits subject to the phase restriction. This gives exactly the permitted pairs in (2).

## 6. From the beginning of a physical block

Use $D=P-H-a$, prefix $M$ and width $P^2$ from EightTerminal. A left offset $z$ in (3) gives comparison input $H+a-1-F(z)$ at index zero after the first physical step. If negative it is $-o(H)$, and the next physical step gives an input $H+o(H)$ at index 1. For an offset $P+y$ in the right interval, a negative $y$ gives comparison input $-1-y$ at zero. For $y\ge0$ the first output relative to row 2 is $F(y)+1-H-a$. If negative, use its complement $-1$ minus this value at clock 1. Otherwise the output is $o(H)$ and gives a comparison input $H+o(H)$ at clock 2 on the next step.

The comparison residue is the negative of the physical shifted residue, so the hypotheses are satisfied. The theorem and the terminal construction prove (3). The step still needed for global coalescence is to control which offsets actually arise when entering this block from earlier positions.
