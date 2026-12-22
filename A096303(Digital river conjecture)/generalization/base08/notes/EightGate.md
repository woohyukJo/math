# One more block for both octal cycles

Use $s=s_8$, $F(x)=x+s(x)$, $A_1=\{1,2,4\}$, $A_2=\{3,5,6\}$ and fix $a=1$ or 2. Choose the placement for label $-A_a$ of [EightTerminal](EightTerminal.md), with $H=7h$, $P=8^h$, $Q=P/8$ and $M=N8^\tau-1$. In the block of width $P^2$ with prefix $M-1$ the drift is
$$
 D_1=P-H-a-1 .
$$
Indeed the prefix has digit sum one less than $M$. Put $c=a+1$.

**Proposition.** Every orbit of that label entering this block at an offset in
$$
 [0,Q+7H]\quad\text{or}\quad [P-o(P),P+H+o(H)] \tag{1}
$$
reaches the meeting point of EightTerminal. The allowances may be any specified functions of the indicated orders.

This increases the allowed range at the left boundary from logarithmic in $P$ to a positive fraction of $P$. It still excludes part of the full range of possible arrivals. The [verifier](verify_eight_gate.py) checks the finite comparisons used below.

## 1. Two elementary exit tests

On nonnegative portions the ordinary clock rule is
$$
 x'=F(x)+c-s(i),\qquad x-i+c-1\in A_a\bmod7 . \tag{2}
$$
We use $B=8^4$ for the following local test. The aligned exit and waiting assertion of [EightExit](EightExit.md), Section 1, also works at coefficient $c$ with the same phase set. In particular inputs at clocks 0, 1, 2 reach any positive multiple $E$ of $B$ by clock $E$, provided the start is below $E$. A state at least $C$ attained at an input clock in $[C-8^{\nu_8(C)},C]$ can continue to $E$ for $0<C<E$ also divisible by $B$.

Here are the changes in the proof. A fall at a boundary of order $m\ge4$ gives first deficit at most $7m-2-c$, continuing reverse coefficient $-c$ and post-boundary update $F(r)-7m+1-c+s(j)$ for deficit $r$ at local clock $j$. All are bounded by the same reverse and recovery estimates of EightExit, so the first nonnegative excess occurs by $j=9$. The first part of the function `starts` checks all nonnegative local inputs below $B$ at clocks $0,\ldots,9$ with the required residues. Each reaches $B$ by clock $B$ or becomes negative. In the latter case the starting clock is in $[3,7]$, the starting height is less than 10 and the negative output is at a clock $t\le8$. If $r=-1-x$ on that output, the true next local height is
$$
 7m+c-2-F(r)-s(t)\ge10
$$
at a positive boundary. This gives the required exit by the same test. At boundary zero we only invoke the assertion from clocks 0, 1, 2. The moving boundary argument from EightExit therefore applies unchanged.

We also need an unrestricted speed bound. At coefficient $b\ge8$ with $x'\ge F(x)+b-s(i)$, a nonnegative input at any clock from 0 to 9 reaches $8T$ by clock $T$ for $T=8^k$, $k\ge3$, without intervening negativity.

To see this, first reach $x\ge8i$. The scalar lower update from 0 at clock $j$, taking the minimum of $F$ over all higher inputs before adding $8-s(i)$, reaches that line for $j=1,\ldots,9$ at times
$$
 10,18,18,26,82,90,90,90,90 .
$$
The function `speed` checks these bounds. At a point on or above the line, equality or a units difference alone preserves the inequality. Otherwise let $m+1$ be the highest differing digit of $x,8i$, put $C$ equal to the next multiple of $8^m$ after $i$, and write $x=8C+z$. Before the target, $C+8^m\le T$ and $\nu_8(C)=m$. For $u=C-i$ and $r=8C-1-x$ the first output satisfies
$$
 r'\le7m-b-2-F(z)-s(u-1).
$$
A loss of the line needs $r'\ge8(u-1)$, hence $m\ge2$. While still below the line before $C$, $r'\le F(r)-b-7-s(u-1)$. Starting at $C$ the continuing upper update for $r\ge0$ is $F(r)-7m-6-b+s(i-C)$. For $m=2,3$ the pre-boundary ceilings 4 and 11 are invariant and the first post-boundary step recovers the line. For $m\ge4$ the reverse bounds of EightExit again give $r<8^m$ and return to $x\ge8C$ by $C+9$. The preceding scalar test on the excess restores the line within 90 clocks of $C$. Before recovery the local height is below $8\cdot90$ so the prefixes separate. This advances the line crossings until the required attainment.

## 2. A delayed entry

For $n\ge5$ put $V=8^n$, $K=7n$, $U=V/8$, $R=V/64$, $m=n-2$. Extend (2) on $-V\le x<0$ by
$$
 x'=x+K+a+\epsilon-s(-1-x)-s(i+\epsilon),\qquad \epsilon\in\{0,1\}. \tag{3}
$$
Both choices preserve the residue condition. We claim that a nonnegative input before or at clock $R$ reaches $V$ by clock $V$, staying above $-V$ until then.

First approach $R$ unless already finished. For $x<0$ put $r=-1-x$. A negative entry by clock $R$ has $r\le7m-1-c$, and until then
$$
 r'\le F(r)-14-a-s(R-1-i).
$$
Use $s(i+\epsilon)\le s(i)+\epsilon$. For $m=3$ the ceiling 21 persists and the next step at $i=R$ gives a nonnegative state. For $m\ge4$ use the bounds for floor $7m$ in EightExit. At clock $R+j$ the upper rule for $r$ is $F(r)-7m-13-a+s(j)$, so return to a nonnegative input occurs by $j=9$ (by 7 if $7m\le511$).

For $n=5$ we thus have a nonnegative input at 512 or 513. In the second part of `starts`, start with lower bound zero at either clock, restrict inputs to their required residue, and take the minimum of $F$ before adding $c-s(i)$. The upper exit through 32768 is reached by clock 30402 for $a=1$ and 17217 for $a=2$, without a negative lower bound. This proves the base case.

For $n\ge6$ argue by induction. From $R$ to $U$ the nonnegative rule has coefficient $a$ on clock $j=i-R$. Use the aligned exit test of EightExit for target $7R$, a multiple of $B$. Its early negative exceptions at local clock $t$ give an immediate new entry by (3) at least
$$
 K+a-2-F(r)-s(t)
$$
for the negative displacement $r$, so its repair bounds apply. For subsequent internal aligned boundaries the shifts of position and clock use the ordinary comparison as in EightExit. Hence $7R$ is reached by $U$.

From this hit until $U$ consider a possible deficit $r=7R-1-x$. On falling below $7R$ the input is below $8R$, since the maximum loss is less than $R$. The deficit enters at most at $7m$ and continues by
$$
 r'=F(r)-a-s(U-1-i).
$$
This uses $s(7R-1-r)=7m+6-s(r)$ for $0\le r<R$. At $U+j$ it continues by $F(r)-7m-6-a+s(j)$. The same reverse bound at floor $7m$ keeps it below $R$ and gives $x\ge7R$ by $U+9$.

On $7R\le x<U$ the excess above $7R$ now has coefficient $a+7$ on clock $j$. The speed test gives attainment of $U$ by $U+R/8$, including the possibility of an already higher input. Subtract $U$ from both coordinates. Until $2U$ the excess obeys (2)–(3) at scale $U$ with $\epsilon=0$, since a negative excess $z$ uses $s(U+z)=K-7-s(-1-z)$. Its starting clock is at most $U/64$. Induction gives attainment of $2U$ by clock $2U$, validating the negative range during the copy. This attainment is in $[U,2U]$, so the aligned waiting assertion of Section 1 at $C=2U$ gives the final exit through $V$. This proves the claim.

## 3. A lower bound on the time to cross

From any entry of size $o(P)$, a nonnegative portion of (2) cannot reach $P$ by clock $Q+P/512$ for large $h$. We detail the finite inequality because it concerns both cycles with different coefficients.

Use the estimates of [SevenWindow](../../base07/notes/SevenWindow.md), Sections 1–2, with the following parameters. Write $\rho=5/6$, $\Lambda=\sum_{j=0}^7\rho^j$, and charge $\rho^{s(i)}$ at clock $i$. Cells have width $B=4096$, clock words length 64 and the entry allowance is 40. In a cell starting at $BA$ and on a word starting at $64J$ the local coefficient is $b=c+s(A)-s(J)$. A local height $y$ at clock $u$ has
$$
 y-u+b-1\equiv2^u p\bmod7,\quad p\in A_a,\qquad
 \text{relative cost}=\rho^{c-b+s(u)}
$$
after dividing the weight by $\rho^{s(A)}$. Allow independent phases and coefficients on successive words.

A good cell satisfies $F(x)\le BA+s(A)+40$ for $0\le x<BA$. At a step into it with $v=b-s(u)$ the ceiling is $40+v$. Charge half the entry and exit weights and all interior weights. At clock word boundaries allow an upward rounding to the end of the current bin of 25 heights, truncated at 4095, and any decrease. The function `passage` computes this relaxed lower cost. More explicitly:

* From a ceiling take the largest nonnegative input of the correct residue, allowing smaller inputs of that residue by maximizing $F$ on them. Add $b-s(u)$, stopping on a negative ceiling or a hit. After an entry at $u$, begin at $u+1$ with that clock's residue using the old word parameters. The entering value $v$ runs from $-40$ to 40.
* At clock zero of a full word take $-27\le b\le40$. Lower coefficients cannot increase height and higher coefficients or entry values cost more than the cap $1.5\Lambda^3$ on the first half-step. In increasing order of bins, start with the least price of this or a higher bin. A repeated or lower bin gives no improvement because decreasing is free. Earlier hits in the maximizing comparison only lower the charge.

The respective minima in units of $\Lambda^3$ are
$$
 D_1^*=\frac{226810203835676742}{194695973476929661},\qquad
 D_2^*=\frac{1313657522829151121}{1168175840861577966}.
$$
The rational check multiplies prices by $2\cdot5^{60}6^{60}$. The fraction of bad cell weight has limsup at most
$$
 \eta=\Lambda^{-3}+\sum_{j\ge588}(1+7j/B)\Lambda^{-j}.
$$
Indeed for input $B(A-d)+z$, $0\le z<B$, badness requires $s(A-d)-s(A)>13+(d-1)B$. For $d=1$ this requires three trailing zeros. Otherwise the highest differing position $j$ satisfies $7j-1>13+(d-1)B$ and $A\bmod8^j<d<1+7j/B$. Each possible low string costs at most unit weight. For a cell skipped in one update the omitted weight is at most $\rho^{B-40-3+u}$ times the clock weight with overshoot $u$. Sum over overshoots spaced by $B$ to obtain $\zeta=\rho^{B-43}/(1-\rho^B)$.

All whole cells from the entry to $P$ together have weight $(1-o(1))\Lambda^{h-4}$. The first partial cell and the initial $o(P)$ distance are negligible by subdivision into aligned intervals. The last uninterrupted passages in the other good cells share at most endpoint steps, as in SevenWindow. Consequently the required weight divided by $\Lambda^{h-1}$ is at least
$$
 \frac{D_a^*(1-\eta)}{1+D_a^*\zeta\Lambda^3}-o(1)>1.05-o(1).
$$
The available weight through the specified clock is only $1+\rho/\Lambda^2+o(1)<1.05$ in those units. This proves the delay.

## 4. Feeding the terminal block

Use the same physical coordinate as in [SevenPenultimate](../../base07/notes/SevenPenultimate.md) with radix eight, $Z=(i+1)P-1-x$, where $Z$ is relative to the beginning of the block with prefix $M-1$. The update is (2)–(3) with $V=P$, $\epsilon=1$. At a tentative output at least $P$ subtract $P$ and repeat the input clock. The reset value is at most $H+c$. The comparison residue is $-(Z+D_1)$, so it belongs to $A_a$. Negative portions have magnitude at most $H+o(H)$ by the reverse estimate of [AnyStride](../../all_bases/notes/comparison/AnyStride.md), since $-1-x$ follows a decreasing clock with coefficient $-c$ and entries at most $H+O(1)$ or the initial allowance.

A reset at $i\le P/64$ forces another by the end of the clock by Section 2. The next reset is later than $Q+P/1024$ by Section 3, applied to the last nonnegative portion. After such a late reset all nonnegative portions stay polynomial in $h$. Indeed on $Q\le i<2Q$ the local coefficient is $a$ and the entries are delayed by at least $P/1024$. Subdivide into polynomial-length power blocks large enough for the floor estimate of EightExit, Section 2. Each used prefix is nonzero and lowers the coefficient by at least one. On all later $Q$ blocks the coefficient is already at most $a-1$. Thus there is no further repetition.

For the left interval in (1), $x_0\ge7Q-1-7H$. If below $7Q$, its deficit $r=7Q-1-x$ has $r'=F(r)-H+1-c+s(i)$ on the first steps. It decreases by $H-O(\log H)$, so within nine steps $x\ge7Q$. The excess has coefficient $c+7$ up to the target $P$. Section 1 forces the first repetition by $P/64$. For the right interval in (1), a nonnegative initial $x$ is already a valid input of Section 1. If negative, the first output is nonnegative or has negative magnitude $o(H)$, in which case the second is $H+o(H)$. Section 1 gives a repetition and Section 3 makes the first one late.

In either case the first arrival in the terminal block has either a small offset $-1-x$ at $i=P-1$ with $x<0$, or an offset $P-1-x$ at $i=P$ with nonnegative $x$ polynomially bounded or negative magnitude at most $H+O(1)$. A negative input at $P-1$ cannot give a repetition on a provisional extra update, so the preceding forced repetitions occur before such an arrival. This is precisely within (3) of EightExit. The joint terminal meeting follows. $\square$
