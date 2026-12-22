# Aligning all six decimal unit phases at a carry

Let $s=s_{10}$, $F(x)=x+s(x)$, $T_e=F+e$, with $e\ge0$ fixed. We call a residue modulo 9 a unit when it belongs to $\{1,2,4,5,7,8\}$. A unit start has $3\nmid x+e$. The local construction here treats all six phases together on the ordinary clock. It does not depend on the pair representatives in [DecimalPairs](../../legacy/base10/DecimalPairs.md).

**Local theorem.** At arbitrarily large positions one can choose intervals of 45 consecutive integers on which all 30 unit starts meet. More generally, for each placement below, any set of incoming unit orbits with the six indicated first passages visits a common point. Entry of all earlier unit orbits into these passages is a further problem.

## 1. The first passage data

Write $H=9h$, $P=10^h$, $B=P^2$, $D=P-H-2$. On a block of width $B$ and effective drift $D$ write the local position as
$$
 Z=(i+1)P-1-v .
$$
For $0\le v<P$ the tentative update gives $v'=F(v)+2-s(i)$ and increases $i$ by one. We have $v-i+1\equiv-(Z+D)\pmod9$. When a first output at clock $P-t$ is $P+w$, the actual position is $(P-t)P-1-w$. After one more step the offset from row $P-t+1$ is
$$
 y=H-3-F(w)-s(t).
$$
With $m=t-1$ remaining steps to the boundary, the ordinary offset rule is
$$
 y'=F(y)-2-s(m-1),\qquad m'=m-1 . \tag{1}
$$
This rule uses $0\le y<P$, verified below. A first passage with the given values of $t,w$ will be called an input to the terminal calculation.

| $p$ | $t$ | $w$ | $m_1,z_1$ | $m_2,z_2$ | $u$ | $\delta$ | $688-u$ |
|---:|---:|---:|---|---|---:|---:|---:|
|1|672|0|636, $-2$|589, $-6$|588|$-33$|100|
|8|742|3|684, $-3$|664, $-12$|663|$-30$|25|
|5|744|10|690, $-12$|672, $-4$|671|$-22$|17|
|4|746|16|691, $-17$|675, $-1$|674|$-19$|14|
|2|747|3|692, $-1$|674, $-11$|673|$-29$|15|
|7|762|6|729, $-15$|689, $-23$|688|$-50$|0|

The phase at the crossing determines $p$ by $t+w+1\equiv 2^{P-t}p\bmod9$, where $P\equiv4\bmod6$. Every path with that input therefore has the same shifted residue $-2^P p$ at the boundary, after the next $t$ updates. The critical feature of the table is
$$
 2^u\equiv p\pmod9. \tag{2}
$$
By appending $688-u$ updates to each path we make the shifted residues equal. We will also make the resulting positions close relative to one and the same large drift.

## 2. A shifted entry to the drift construction

We use [PowerDrift](../../all_bases/notes/rivers/PowerDrift.md) in the following form. For each fixed integer $b_0\ge1$ and constant $K_0$, choose the decimal drift $d\in[J,2J)$ of that theorem in any prescribed residue modulo 9. For all large $J$, every collection of starts
$$
 b_0d+z,\qquad |z|\le K_0\log J
$$
in one residue modulo 9 meets at equal times under $T_d$, within $2J^{1/4096}$ updates.

Indeed the proof there writes $d=P_*Z_*-U_*-C_*$ with $U_*+C_*=O(\log J)$, using stars to distinguish its parameters. At clock $b_0$ in equation (6) of that proof take the offset from $b_0P_*Z_*$. The new initial magnitude is still $O(\log J)$, allowing either sign. This is below the initial bound in Section 3 there. The number and total cost of exceptional updates cannot increase on this suffix, and its final uninterrupted interval of ordinary updates is unchanged for fixed $b_0$. Thus equation (7) there still holds. The subsequent proof works on the entire indicated interval independently of the earlier offsets, and the choice of $d$ is unchanged. The remaining number of steps is bounded by the time of the original construction.

## 3. Two changes of digit sum

Choose a fixed positive multiple $d_0$ of 9 with $d_0>e$. Let $J\to\infty$ and choose $d$ by Section 2 with $b_0=688$ and $d\equiv2\bmod9$. Put $S=d-d_0-2$, a positive multiple of 9. Take a positive integer $C$ of digit sum $S$, for example the least such integer. Set
$$
 l_3=J,\qquad
 9l_2=C10^{l_3}+99,\qquad
 9l_1=10^{l_2}+170,\qquad
 9h=10^{l_1}+242 . \tag{3}
$$
All divisions are exact modulo 9. Put $X=10^{l_1}$, $Y=10^{l_2}$, $W=C10^{l_3}$ and $A=X+Y+W$. Their digits are separated, and $s(A)=2+S=d-d_0$.

First subtract $X$ from $y$ in (1). Starting with $z=242-3-F(w)-s(t)$, read
$$
 z'=F(z)+1-2-s(m-1)
$$
until $z$ first becomes negative. The negative value and the remaining time are $z_1,m_1$ in the table. At this input $s(X+z)=9l_1-s(-1-z)$, so one update later the new residual above $X+Y$ is
$$
 170+z_1-2-s(-1-z_1)-s(m_1-1) .
$$
From here, while nonnegative, use $z'=F(z)+2-2-s(m-1)$ down to the next negative value $z_2$ at $m_2$. We have $s(X+Y+z_2)=1+9l_2-s(-1-z_2)$. The next state is
$$
 y=A+99+\delta,\qquad
 \delta=z_2-1-s(-1-z_2)-s(m_2-1),\qquad u=m_2-1 .
$$
These two finite passages produce precisely the middle columns of the table. The [integer verifier](verify_decimal_terminal.py) checks them and (2). It also recomputes the two changes directly with decimal integers at $l_2=4$, $l_1=1130$, stopping immediately after the second change. The proof for the family (3) uses the residual identities, whose finite ranges fit the indicated digits for all sufficiently large $J$.

## 4. One common entry clock

For the last $u$ steps of (1), the residual $z=y-A$ starts between 49 and 80. Its update is
$$
 z'=F(z)+d-d_0-2-s(m-1).
$$
It stays nonnegative for large $J$ and is $O(J)$ over this bounded number of steps. This validates the separated digits and hence the formula. The physical offsets throughout (1) are $X+o(X)$, so they are positive and below $P$ with the last output giving first arrival at $B$.

Let the drift at this new boundary be $d_0$. On residuals above $A$ the rule now becomes $T_d$ because $s(A)=d-d_0$. After $688-u$ such updates,
$$
 z=688d+O_e(\log J).
$$
Indeed every step in either part adds $d$ plus an error of absolute value $O_e(\log J)$ and there are precisely 688 steps in total. All residuals have the same residue modulo 9 by (2) and the congruence at the boundary, since the absolute prefix and $A$ are now common. Apply Section 2 with a sufficiently large fixed $K_0$ depending only on $e,d_0$. During this further agreement the coordinates above $A$ are $O(J^{1+1/4096})<10^{l_3}$ by a first-crossing bound. Thus all the operations use the claimed digits. The conclusion is an actual meeting, with the time differences specified by the last column of the table for starts at the same initial comparison clock.

## 5. Placing the blocks

Choose a decimal integer $N$ with nonzero units digit and $s(N)=d_0-e$, put $\tau=(D+1-d_0)/9$ and $M=N10^\tau-1$. For all sufficiently large levels $\tau$ is a positive integer. The two consecutive prefixes $M,M+1$ at width $B$ give exactly the effective drifts $D,d_0$. The required displacement after the carry fits in the block because $A+10^{l_3}<B$.

To realize the table without any assumption about incoming trajectories, take $U=10^4$, $I=P-U$, and the consecutive positions
$$
 MB+(I+1)P-1-I-q,\qquad 0\le q<45.
$$
For unit starts, $p=q+1\bmod9$ is a unit. The comparison starts at clock $I$ with $v=I+q$. The low variable $v-I$ obeys the ordinary coefficient-two rule on local clock $0,\ldots,U-1$ until crossing $U$. The first crossings give exactly the first three columns of the table, by the finite word test in the verifier. No lower exit occurs. Since $6\mid I$, the local phase equals $p$ in that table. The total number of updates through the boundary is $U$ on each path. This proves the local theorem.

For a global result one must show that arbitrary earlier unit orbits reach the specified terminal inputs, or a set covered by the same construction. The bound on all decimal meeting classes remains $3\le R_{10}(e)\le5$ at this stage.
