# The coefficient-four block for the physical octal label 1, 2, 4

In this note the **physical** cycle is $(1,2,4)$ and the comparison residues are $A=\{3,5,6\}$. Use [EightTerminal](EightTerminal.md) at $a=2$ with $P=8^h$, $H=7h$, $Q=P/8$, $R=P/64$. The block with prefix $M-2$ has coefficient 4, that is, local drift $P-H-4$.

**Proposition.** All arrivals of the specified label at offsets
$$
 [\,2Q-R-o(P),\ P+H+o(H)\,]
$$
from the beginning of this block reach the common point of EightTerminal. The two error allowances are arbitrary prescribed functions of the indicated orders. In particular the allowed interval has asymptotic length $49P/64$. No claim of global coverage is made. The [finite tests](verify_eight_fourth.py) here are in addition to those of the earlier notes.

## 1. A fast comparison with at most two steps of delay

Use $s=s_8$, $F(x)=x+s(x)$ and
$$
 x'=F(x)+4-s(i),\qquad x-i+3\bmod7\in A.
$$
From a nonnegative input at clock 0, 1 or 2 the state reaches $8T$ by clock $T+2$ for every positive multiple $T$ of 64.

Use Section 2 of [EightEarly](EightEarly.md) with the following changes. The lower calculation on each length-64 clock interval begins at local clock 2, which can be reached nonnegatively from the two earlier inputs. With the three initial residues $3,5,6$ at 2 the lower positions at 66 are $517,521,523$, respectively, unless there was an earlier crossing. This is the scalar minimum over the permitted residue as in that section, checked in `fast`.

The rule for adopting a new target at a fall is identical. The reverse ceiling in Section 1 of EightEarly must now allow recovery within two steps. For $m\le73$ this is already checked there. For $K=7m\ge518$, let $8^p\le K<8^{p+1}$. Round up to a multiple $U$ of $8^p$ if $K\ge2\cdot8^p$. Otherwise round up to a multiple of $8^{p-1}$, replacing $15\cdot8^{p-1}$ by $2\cdot8^p$. Then $s(U)\le7$ and $U\le1.5K$. The reverse ceiling is at most $U+R_0(7(p+1))\le1.82K$ by [EightExit](EightExit.md), Section 1. The digit sum up to this ceiling is at most $7(p+1)+1$. Two steps with deficit rule $F(r)-K-10+s(j)$ suffice since $2(K+10-7(p+1)-1)-1>1.82K$. This validates advancing the targets with delay 2 throughout.

## 2. No very early hit

From any nonnegative entry at most $6Q+R+o(P)$ there is no hit of $P$ by clock $R+8^{-7}P$ for large $h$. The point is to price only the remaining distance to $P$.

Use [EightGate](EightGate.md), Section 3, with coefficient 4, $r=13/14$, $L=\sum_{i=0}^7r^i$. Keep the 4096-position cells, clock length 64, allowance 40 and 25-position bins. Use phases $3,5,6$ with independent choices at clock block boundaries and the upper comparison within each word. Raise the entry and coefficient cutoffs to 110. The half-price at local additive term $k$ is now $r^{4-k}/2$, so the scale $2\cdot13^{130}14^{130}$ makes all costs integral. The first omitted term $k=111$ exceeds the cap $1.5L^3$ at half price. The bad cell bound $\eta$ is unchanged in form and the skipped-cell factor is now $\zeta=r^{4096-40-4}/(1-r^{4096})$.

Write $D$ for the computed minimum in units of $L^3$ and $\gamma=D(1-\eta)/(1+D\zeta L^3)$. The cells between $6Q+R$ and $P$ have normalized mass $(r^6+r^7-r^6/L)/L$, since the omitted initial part of the sixth leading-digit cell has next digit zero. An $o(P)$ change of the endpoint changes the normalized mass by $o(1)$. In units of $L^{h-2}$, the required clock weight is thus at least
$$
 \gamma(r^6+r^7-r^6/L)-o(1).
$$
The function `passage` verifies that the constant here exceeds $1+r/L^5$, which is the available weight through the claimed cut up to $o(1)$. The same argument applies to a nonnegative portion that starts after clock zero.

## 3. A delay at coefficient three from a larger initial height

Use $x'=F(x)+3-s(i)$ with $x-i+2\bmod7\in A$. From entries at most $7R+o(P)$ at arbitrary nonnegative clocks, no hit of $P$ is possible by $Q+8^{-6}P$ for large $h$.

For this coefficient, [EightWindow](EightWindow.md), Sections 1–3, give the same two inequalities as for coefficient 2 on the other cycle, with $r=5/6$, $k=21/20$. Indeed the second cost test in EightGate is for exactly the present phases and coefficient, and the small-coefficient bound below 2 in EightExit gives the same one-unit digit allowance for the last passage. Thus the same proof gives unit upper speed from zero in the limit.

With the grid conventions of EightWindow, if a record limit from height at most $56/512$ exceeds $177/512$, use the grid $N=512$. The following pairs of levels and lower bounds hold:
$$
 (56,0)\to(64,2)\to(65,8)\to(72,16)\to(75,40)
 \to(128,128)\to(176,512)\to(177,512+1/8).
$$
At the steps ending at 75 and 176 the prefix sums agree at the starting pair. Thus unit upper speed from zero gives the increment of eight times the position increment, with no carry on inputs. In particular $128=200_8$ has room for the time increment $384=600_8$ up to the excluded upper endpoint. Use the mass comparison (3) of EightWindow for the other arrows. The largest times below the proposed bounds allowed by the digit budget are $1+1/8,3,10,80$ respectively for the first four such steps. Use $512+1/8$ itself for the last step to obtain strict inequality. All five tests are checked in `digit_checks`. The last passage time of $177/512$ is therefore greater than $1/8+8^{-6}$. Compactness gives the claimed exclusion.

## 4. Application to the physical block

Use the clock of [EightCycle](EightCycle.md), Section 1, with $c=4$ and the present phase set. Its initial height $w_0=P-1-Z$ is at most $6Q+R+o(P)$ for the offsets in the proposition. If negative, it has magnitude at most $H+o(H)$ and enters the nonnegative comparison at clock 1 or 2, since a surviving negative output at 1 has magnitude $o(H)$. As before all later negative inputs have magnitude at most $H+o(H)$ by the reverse bound.

By Sections 1 and 2 the first repetition occurs at an input clock $i$ with
$$
 R<i\le Q+1.
$$
Suppose first that $i<Q$. After the reset the coefficient on local clock $t=i-R$ up to clock $Q$ is 3, as $s(R+t)=1+s(t)$ for $0\le t<7R$. The unit upper speed in Section 3 gives $w\le7R+o(P)$ up through clock $Q$, so no further repetition can have occurred there before $Q$. This bound applies to the maximum by taking record limits from the reset or from any subsequent entry, which has size $O(H)$. Now use the clock $i-Q$ where the coefficient is again 3 through the remaining $7Q$ clocks. Section 3 excludes any new repetition through input clock $2Q+8^{-7}P$.

If the first repetition occurs at $Q$ or $Q+1$, the reset starts directly on the latter clock with a nonnegative input at local clock 0 or 1. The same exclusion after the reset applies in this case as well. In either case the comparison at coefficient 3 has an early input qualifying for the exit test of EightGate, Section 1. Indeed if $w_Q<0$ the next state is nonnegative or has negative magnitude $o(H)$, in which case clock 2 gives a large positive state.

If there is no further repetition the exit test gives attainment of $7Q$ by the end. The retention argument of EightCycle with pivot $7Q$ gives $w_P\ge7Q-H-o(H)$ when needed. Otherwise the further repetition is late. From that index use coefficient 2 with delayed entries on the remaining part of $[2Q,3Q)$ and coefficients at most 1 afterwards. As in EightGate the nonnegative heights are polynomially bounded by the floor test. There is no additional repetition.

Thus the offset into the block of coefficient 3 belongs to $[0,Q+7H]$ or $[P-o(P),P+H+o(H)]$, including a possible small arrival at clock $P-1$. The proposition follows from EightGate. $\square$
