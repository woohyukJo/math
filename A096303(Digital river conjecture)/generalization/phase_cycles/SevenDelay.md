# A delayed comparison in base seven

Write $s=s_7$, $F(x)=x+s(x)$. A comparison on a nonnegative portion uses
$$
 x_{i+1}=F(x_i)+1-s(i),\qquad x_i-i\equiv(-1)^i p\pmod6,\quad p=2,4. \tag{1}
$$
A **checkpoint** is an input $x_i\ge i$. By [SevenHand](SevenHand.md), Section 1, a checkpoint forces a crossing of $7^n$ by clock $7^n$ if it occurs before that target and at a smaller state. We give a sufficient condition in the other direction that rules out *every* subsequent checkpoint.

We permit upper inequalities in (1), retaining the residue condition. An entry is an initial point or a restart in place of propagation from the preceding input. An absent or negative state can only restart. Bounds from [SevenHand](SevenHand.md), Sections 2–3, will be used for comparisons with coefficient at most zero.

## 1. A test at one power

Let $A=7^m$ with $m\ge7$ and $d=1$ or $2$. Suppose that any state at clock $dA$ and all subsequent entries are at most
$$
 dA-A/2 .
$$
Then $x_i<i$ on all present states from $dA$ onwards. More precisely, up to and including $7A$ the peak from $dA$ is at most $dA+B_m$, where
$$
 \begin{array}{c|c|c|c}
 & H_m & L_m & B_m\\ \hline
 7\le m\le20 &120&7^4&411\\
 m\ge21 &7^r&7^{2l+1}&2\cdot7^l
 \end{array}\qquad
 r=\max(3,\lceil\log_7(6m)\rceil),\quad l=\max(6,r+1).
$$
In particular $B_m=o(A)$ and the state at $7A$, if present, is at most $7A/2$. From there one can repeat with $d=1$ at every higher power.

**Proof.** Abbreviate $H=H_m,L=L_m,B=B_m$. We use
$$
 (6m+1)L<A/2,\qquad B<L,\qquad 6m\le H .
$$
The first inequality on the first range starts with $43\cdot2401<7^7/2$. On the second range $2l+1\le13+2\log_7 m$, and $(6m+1)7^{13}m^2<7^m/2$ from $m=21$ onwards. The other bounds follow directly.

No attainment of $dA$ is possible by clock $dA+L$ since an input below $dA$ gains at most $6m+1$ on this part of the clock. For later clocks split into blocks $i=jL+u$, $0\le u<L$. All prefixes satisfy $s(j)\ge d+1$ through the last input before $7A$. In fact the leading digit is at least $d$, and if it is $d$ the remaining prefix must be nonzero.

On a nonnegative portion of $z=x-dA$ its coefficient on clock $u$ is $1+d-s(j)\le0$, as long as $z<A$. Its phase is one of the same two possibilities by translation and $7\equiv1\bmod6$. A crossing from below has height at most $6m-1$ since $F(dA-1)=dA+6m+d-2$ is maximal below $dA$, and $s(i)\ge d$. The maximum follows by splitting the range into blocks of length $A$. An entry of the original process cannot lie above this pivot.

By SevenHand the comparison on each block has peak at most $B$ and returns to at most $H$ at the end. A crossing on a last step into the next block is covered by the same entry bound. These estimates apply successively and justify $z<A$ by first crossing. Since $B<L$, no checkpoint is possible. The bound at $7A$ permits the iteration. $\square$

The test remains valid on a finite clock interval by stopping the comparison. In particular one may apply it only through the next power.

## 2. The signed comparison

For $K$ a positive multiple of 6 consider the following rule with no artificial restarts:
$$
 v_{i+1}=
 \begin{cases}
 F(v_i)+1-s(i),&v_i\ge0,\\
 v_i+K-s(-1-v_i)-s(i),&v_i<0.
 \end{cases} \tag{2}
$$
In both branches $v_{i+1}-(i+1)\equiv2(v_i-i)\pmod6$. The cost on the negative branch is $s(i)$, which will arise at an interior multiple of a power in [SevenSeparation](SevenSeparation.md). An entry into the nonnegative branch from below is at most $K-1$.

**Theorem.** Set
$$
 (K_0,U_0,c_0)=(42,643,11)\quad\text{or}\quad(36,397,5).
$$
Inductively, given $(K,U,c)$, set
$$
 J=7^{K/6},\qquad
 (K',U',c')=(J+K+c,\ (J-1)J+U,\ K+c). \tag{3}
$$
At every level start (2) at clock zero with $v_0=-1-u$, where $u=U,U+2$. Exactly one of these starts reaches a checkpoint. The other stays strictly below the clock forever. At level zero the one reaching a checkpoint has $u=U_0+2$. At each step of (3) their roles interchange.

At each level after the first application of (3), put $A'=7J$. The successful start reaches a checkpoint by $A'$. The other has $v_T\le T/2$ at every power of seven $T\ge A'$. Also $U'<(K')^2$.

Here and below a successful start means only that it reaches the specified diagonal. It need not meet the other start at equal times.

## 3. The starting pair

First use $K=42$. For $u=645$ the values at $i=0,7,14,21,28,29,30$ are
$$
 -646,\ -445,\ -248,\ -47,\ 0,\ -3,\ 32.
$$
The last is a checkpoint. For $u=643$, start at $-644$. The following table gives the successive ends and maxima among the outputs in each group of seven steps of (2).

| Clocks of the outputs | Ends | Maxima |
|---|---|---|
| 1 through 49 | $-465,-270,-73,14,1,28,15$ | $-465,-270,-73,22,16,36,30$ |
| 50 through 98 | $42,53,50,43,40,39,36$ | $42,58,58,53,53,53,44$ |

In the group ending at 42 the outputs begin $-2,33,36$. The gap $i-v_i$ is at least 2 on the full segment. At the beginning of the group ending at 63 the first two outputs are $47,56$ at clocks 57 and 58 respectively, so the maximum 58 gives strict lag there as well.

For the second choice $K=36$, the path from $399$ has values $-400,-241,-86,-3,26$ at clocks $0,7,14,17,18$, so clock 18 is a checkpoint. The path from $397$ starts at $-398$ and has seven-step ends and maxima through 49 given by
$
 \begin{array}{c|rrrrrrr}
 \text{ends}&-237&-72&11&8&7&-2&15\\
 \text{maxima}&-237&-72&16&16&14&14&30 .
 \end{array}
$
The output at clock 15 is $-43$. These bounds give strict lag, and clocks 49 through 98 agree with the first calculation since all inputs are nonnegative there.

For $98\le i<343$ use the five blocks $i=49j+t$, $2\le j\le6$. Their coefficients are $1-j$ on $t$ when the state is nonnegative. Every entry by a negative input is at most $40+1-j-s(t)$. For coefficient $-1$ represent this allowance by taking $\max(40,F(x))$ before the addition of $-1-s(t)$. At initial ceiling 40 round the input down to its required residue $x-t-2\equiv(-1)^t p\bmod6$ and round the resulting output down to the required next residue. With an absent input use only 40 before the cost. The seven-step ends and peaks are

| $p$ | Ends | Peak |
|---|---|---:|
|2|$49,42,39,38,35,28,25$|57|
|4|$53,50,43,40,39,36,23$|58|

Here $F$ is nondecreasing on each residue in the range tested, by the carry bound in SevenHand. For coefficient $1-j$ subtract $j-2$ from the state as in that note. Subadditivity gives the upper comparison at $-1$. A crossing from an input between zero and $j-3$ fits the injection term. Thus the peak is at most 62 and the end at most 29, and the same starting ceiling works on each block.

On $i=343+t$, $0\le t<6\cdot343$, the clock has $s(i)=1+s(t)$. Use coefficient zero, starting at most at 40 with floor 40 over the first 70 steps. In this range an entry from a negative input is at most 40. Rounding the greatest available input to $x-t-1\equiv(-1)^t p\bmod6$ before applying $F(x)-s(t)$ gives

| $p$ | Seven-step ends | Peak |
|---|---|---:|
|2|$72,101,110,127,148,141,138,167,200,223$|224|
|4|$52,61,78,99,92,89,88,121,150,159$|163|

For the full segment from 343 through 2401 the peak is at most 411 by SevenHand, Section 2, with floor 120. Its final 70-step bound on the original clock gives $v_{2401}\le120$. This proves strict lag through 2401. Later, on every block of length 2401, the nonzero prefix lowers the coefficient to at most zero. The same peak and return apply successively. Thus the failure persists.

## 4. Copying the decision

At every level
$$
 6\mid K,\quad c\equiv5\bmod6,\quad 0<c<K,\quad U\equiv1\bmod6,\qquad
 F(U)-c=U+2,\quad F(U+2)-c=U .
$$
Indeed the initial digit sums are $13,9$ or $7,3$, and the two new sums each acquire exactly $K$ from the digits of $J-1$. For this addition $U+2<J$ follows from $U<K^2$ and $K\ge36$. The new bound $U'<(K')^2$ follows from the same inequality.

Let $V$ be the process at the new level. During the first $J$ steps use the coordinate
$$
 -1-V_i=(J-1-i)J+z_i,\qquad z_0=u,\quad u=U,U+2 .
$$
On every input $i<J$ the right side is nonnegative. The high digits give a constant sum since $s(J-1-i)+s(i)=K$. Consequently
$$
 z_{i+1}=F(z_i)-c .
$$
The two-cycle just proved makes these updates exact within the stated range. There is no checkpoint, and since $J$ is odd, $z_J$ is the other member of the pair. At clock $J$,
$$
 V_J=J-1-z_J .
$$

For $0\le t<J$, while $-J\le v_t<J$, the identity
$$
 V_{J+t}=J+v_t,\qquad v_0=-1-z_J \tag{4}
$$
continues in the next output by (2). In fact $s(J+t)=1+s(t)$. For $v_t\ge0$ the two prefixes cancel, and for $v_t<0$ we have $s(J+v_t)=K-s(-1-v_t)$. Thus both branches of the old process appear on the nonnegative branch of the new one. A checkpoint corresponds exactly to a checkpoint.

For the first application copy through $t=2401$ or the first checkpoint, whichever comes earlier. For the other path, and before an old checkpoint on the successful path, $v_t<t$, and an uninterrupted negative run has magnitude at most $1+U+2+Kt$ there. On an input of magnitude below $J$ its loss is at most $K$, and a fresh negative entry is at most $K$ in magnitude. This bound is less than $J$ throughout. This includes $K=36$ where $399+1+36\cdot2401<7^6$. It validates (4) by first crossing. On the unsuccessful path $V_{J+2401}\le J+120$. From here through $7J$ split into blocks of length 2401. The excess over $J$ on its nonnegative portions has coefficient at most zero since every clock prefix on those blocks has weight at least 2. Each crossing from a nonnegative input below $J$ enters at most at $K$, and any entry from $V_i<0$ gives excess at most $K+c-1$. Both are within 120. The peak 411 above $J$ and the return to 120 therefore apply throughout, since $411<J$. We obtain $V_i<i$ on this segment and $V_{7J}\le7J/2$.

For any subsequent application let $A$ denote the preceding value of $A'$ in the theorem. Then $A$ is a power of seven with
$$
 3K\le A\le7K,\qquad 1+U+2+KA<J .
$$
For the first inequality use (3) and $4K_{\rm old}<7^{K_{\rm old}/6}$, and for the second use $U<K^2$ and the present $K\ge7^6$. Copy (4) through $t=A$ or through an earlier checkpoint using the same magnitude argument. This covers the successful path by induction.

For the other path put $w_t=V_{J+t}-J$ on $A\le t\le J$. Initially $w_A\le A/2$. When $0\le w_t<J$ and $t<J$, the comparison is (1) on clock $t$. Entries from below are at most $K+c-1$ or $K$ as before. In fact $K+c\le A/2$ since $K=J_{\rm old}+c$, $c<2K_{\rm old}$ and $4K_{\rm old}<J_{\rm old}$. Thus Section 1 applies from $A$ at $d=1$. It gives $w_t<t$ throughout and $w_J\le J/2$, validating the upper range used in the comparison. A negative $w_t$ already gives strict lag.

At $2J$ the new state is at most $3J/2$. Use Section 1 at $d=2$ on $V$ itself, with power $J$ and entries at most $K'-1\le3J/2$. This gives strict lag through $7J$ and the required half bound there. For all applications, from $7J$ the same section at $d=1$ proves strict lag and the half bound at every larger power. This completes the induction. $\square$
