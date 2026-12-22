# Base six: two upper exits from one comparison

Let $s=s_6$, $F(x)=x+s(x)$ and $E=d6^n$, $1\le d\le5$. Use the phase sets $A=\{1,4\}$ and $B=\{2,3\}$ of [SixForward.md](SixForward.md). For
$$
 v_{i+1}=F(v_i)+c-s(i),\qquad v_i-i+c-1\equiv 2^ip\pmod5,
$$
the following two starting conditions force exit through $E$ by clock $E$, with no negative value before exit:
$$
 \begin{array}{c|c|c}
 c &p &\text{starting condition}\\\hline
 1&A&i\le v_i<E\\
 2&B&0\le v_i<E,\quad i-1\le v_i .
 \end{array}
$$

Indeed at coefficient 2, change the clock to $j=i-1$ for $i\ge1$. Then $v_i-j\equiv2^j(2p)$, with $2p\in A$. The identity $s(j+1)=s(j)+1-5\nu_6(j+1)$ reduces both assertions to
$$
 w'=F(w)+1-s(j)+5\epsilon\nu_6(j+1),\qquad
 w-j\equiv 2^j p_0,\quad p_0\in A,\quad\epsilon\in\{0,1\}. \tag{1}
$$
When the original start is at $i=0$, the first coefficient-two update gives $v_1\ge2$, so this change is legitimate. We show that (1) from a checkpoint $w\ge j$ reaches $E$ at or before $j=E-1$. The checkpoint inequality is always strict by the phase.

## 1. Reverse bounds

Use $G(X)=\max_{0\le x\le X}F(x)$. It suffices to try $X$ and each nonnegative $6^a\lfloor X/6^a\rfloor-1$, by the highest differing digit. As in [Note 02](../../all_bases/papers/BeyondTernaryRivers/BeyondTernaryRivers.tex), $R_c(H)$ denotes an unrestricted peak on any descending word using the floor $H$ and update $X'=\max(H,G(X)+c-s(j))$.

From 63 at clocks $35,\ldots,0$ and floor 36 the consecutive six-step endpoints are
$$
 \begin{array}{c|rrrrrr|r}
 c&&&&&&&\text{peak}\\\hline
 -1&55&43&41&44&46&63&63\\
 0&64&78&82&99&132&179&179
 \end{array}
$$
The first line handles every nonfinal block, so $R_{-1}(36)\le63$ and $R_0(36)\le179$. We also need
$$
 R_0(5(p+1))\le2\cdot6^p\qquad(p\ge3). \tag{2}
$$
For $3\le p\le6$ this follows immediately. Raising the coefficient once at floor 36 uses the input exponent 3. In the coefficient argument of Note 02 one can take $n_0=5$ since $15+1-25+15/2<-1$. Thus
$$
 R_1(36)\le216+51\cdot6^5,\qquad
 R_0(216)\le216+R_1(15)<2\cdot6^7 .
$$
This handles $7\le p\le42$. More generally $R_0(6^r)\le6^{6r}$ for $r\ge2$. Use the pivot $6^r$ for $r\ge3$, bounding the excess by $R_1(5r)$. For $3\le r\le7$ the preceding bound at floor 36 suffices. For $8\le r\le12$ we have $R_0(5r)\le R_0(216)\le6^8$, so one raise gives exponent 26. Thereafter use induction at $v=\lceil\log_6(5r)\rceil$ and one raise, with exponent $18v+2\le6r-1$ since $v\le2+\log_6 r$. This proves (2) at $p\ge43$ by $6\lceil\log_6(5(p+1))\rceil\le p$.

## 2. Before and after a carry

Use $k$ for the highest differing digit of $j,w$ at a checkpoint. If $k=0$ there is no loss. Otherwise put $C$ equal to the next multiple of $6^k$ after $j$, so $\nu_6(C)=k$ and $C+6^k\le E$. Put $j=C-u$, $w=C+z$, $r=C-w$ and $H=5k$. The first new displacement is
$$
 r'=H-2-F(z)-s(u-1)-5\epsilon\nu_6(j+1).
$$
Loss requires $r'>u-1$, hence $u\le H$. At $k=1$ the only possible gaps are 1 and 2 by direct substitution. Gap 1 would require $u=1$, hence an odd clock, impossible for $p_0\in A$ since $2^j p_0\in B$ there. Gap 2 with $u=1$ gives displacement at most 1 at $C$ and recovers at $C+1$. With $u=2$ it gives displacement 2 before $C$, at most 2 at $C$, and also recovers by $C+1$.

For $k\ge2$ we stop a passage at the next checkpoint. A continuing lag before $C$ satisfies
$$
 r'=F(r-1)-s(u-1)-5\epsilon\nu_6(j+1).
$$
At $C+t$ with $r>0$ use
$$
 r'=r+s(r-1)-H+s(t)-5\epsilon\nu_6(C+t+1). \tag{3}
$$
These formulas are used only within the adjacent blocks and will justify that restriction by first crossing.

### Small orders

For each row take $R=0$ and read $j=H-1,\ldots,0$ with
$$
 R'=\max\{H-2,G(\max(0,R-1))\}-s(j).
$$
This allows a fresh first loss at every step. The second column gives the successive upper displacements. From its last number use $R'=1+G(R-1)-H+s(t)$ while positive, giving the final column.

| $k$ | Pre-boundary outputs | Post-boundary outputs |
|---:|---|---|
|2|4, 5, 6, 9, 6, 6, 7, 8, 9, 11|6, 2, $-5$|
|3|9, 10, 11, 9, 8, 9, 10, 11, 14, 12, 13, 14, 15, 17, 22|13, 4, $-6$|
|4|14, 15, 11, 12, 13, 14, 15, 16, 14, 13, 14, 15, 16, 19, 19, 20, 21, 23, 28, 34|22, 9, $-6$|
|5|19, 16, 16, 17, 18, 20, 21, 18, 18, 19, 20, 21, 23, 23, 24, 27, 29, 34, 40, 40, 41, 42, 45, 47, 52|33, 16, $-2$|

At $k=2,3$ the positive displacements at $C$ can only be
$$
 \{1,4,6,9,11\}\quad\text{or}\quad
 \{1,4,6,9,11,14,16,19,21\},
$$
respectively, since $4\mid C$ and $p_0\in A$. In (3) the positive outputs after one step are at most 6 and 11 respectively, and every nonpositive first output is at most $-3$. More explicitly the positive continuations for $k=2$ are $6,1$ and $9,2$ and $11,6,2$, followed by checkpoints. For $k=3$ they are $11,1$ and $14,2$ and $16,6$ and $19,7$ and $21,11,2$, followed by checkpoints. The boost vanishes throughout these post-boundary steps.

For $k=6,7$ the input $r-1$ before $C$ is at most 63 by $R_{-1}(36)$. Hence the displacement is at most 64. Four steps with $s(r-1)\le11$ suffice for a nonpositive displacement in (3).

### Higher orders

At $k\ge8$, the following table first ignores the boost. The pivot is subtracted from $r-1$, whose coefficient is $-1$ and initial value is below $H$. Entries into the excess are covered by the stated floor at coefficient zero.

| $H$ | Pivot | Reverse input | Bound for $r$ | Digit ceiling for $r-1$ |
|---|---:|---|---:|---:|
|40 through 70|36|$R_0(36)$|216|15|
|75 through 215|216|$R_0(36)$|396|16|
|$H\ge216$, $Q=6^p\le H<6Q$|$6Q$|$R_0(5(p+1))$|$8Q+1$|$5(p+2)$|

Every ceiling is below $6^k$. Ten positive-input steps would decrease $r$ by at least $10(H-S)-25$ where $S$ is the last column. This exceeds each corresponding bound. For the third line use $p\ge3$ and $H\ge Q$. Thus at $\epsilon=0$ the first nonpositive displacement occurs by $t=10$.

When $\epsilon=1$ we can improve ten steps to four. For $u\ge2$ the cost is $s(u-1)+5\nu_6(u-1)=1+s(u-2)$. Thus the reverse variable $r-1$ has coefficient $-2$ up to clock $C-1$, and on the last step before $C$ the full additional cost is $H$. If the last step starts a new loss its output is already nonpositive.

For $40\le H\le70$ the same pivot 36 now gives $r-1\le36+63=99$ at $C-1$. For $75\le H\le215$ the pivot 216 gives at most 279. Consequently $r_C\le99+12-H$ or $279+16-H$ respectively. In both cases four steps of (3) suffice. For $H\ge216$ take $2Q$ if $H\le2Q$, and $6Q$ otherwise. Since the pivot digit sum is at most two, (2) gives $r-1\le4H$ before the final charge. Hence $r_C\le3H+5(p+2)$ and four positive-input decreases again exceed the initial bound.

## 3. The small right-hand continuations

When $r\le0$ but $w<j$ put $x=-r$ and use the local clocks $t=j-C$. Since $4\mid C$, the admissible inputs satisfy $x-t\equiv2^t p_0\bmod5$. Directly on $0\le x<t$ take
$$
 x'=F(x)+1-s(t)+5\epsilon\nu_6(t+1).
$$
The following short paths include all admissible pairs through $t=10$ without the boost. An interior pair on a listed path uses its suffix.

| First $t$ | Successive local values |
|---:|---|
|2|1, 1, 0, $-3$|
|3|0, $-2$|
|4|3, 3, 2, 4, 7, 7, 6, 3, 1, 1, 0, $-3$|
|5|2, 0, 0, $-1$|
|6|5, 10|
|7|5, 9|
|8|4, 6, 4, 4, 3, 5, 8, 8, 7, 4, 2, 2, 1, $-2$|
|8|2, 2, 1, $-2$|
|9|1, $-1$|
|10|9, 9, 8, 10, 13, 13, 12, 9, 7, 7, 6, 3, 1, $-4$|

With the boost we need only the pairs through $t=4$. The only change is that $3,3$ on the third line is followed by 7, a checkpoint. At a negative local output $-r$ the next lag is bounded by
$$
 r+s(r-1)+s(t)+t+1-H .
$$
The part before subtracting $H$ is at most 16 for the first two lines, 26 for the lines needed through $t=4$, and 39 overall. The respective orders at which these are needed are $k=4,5$, $k=6,7$, and $k\ge8$. Thus the next input is a checkpoint. The largest local clock after repair is at most 24 and all values up to recovery fit in the adjacent blocks. In particular every return with $k\ge2$ finishes strictly before $C+6^k-1$.

This proves (1) by advancing from one checkpoint to the next. At clock $E-1$, if still present, a strict checkpoint is already an upper exit. The shift of clock at the beginning now gives the result for both coefficients. $\square$
