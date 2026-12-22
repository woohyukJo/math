# Alternating crossing weights in base seven

Put $s=s_7$, $F(x)=x+s(x)$. On the increasing unit clock consider nonnegative paths
$$
 x_{i+1}\le F(x_i)+2-s(i),\qquad
 x_i-i+1\equiv(-1)^i p\pmod6,\qquad p=2,4. \tag{1}
$$
We include equality and allow a path to start at a nonzero clock. We prove a weighted lower bound for traversing an interval of positions. It will give a unit upper speed at coefficient **two** in [SevenSpeed](SevenSpeed.md). The first active coefficient for the phases in (1) is one.

## 1. The two weights

Set
$$
 r=6/7,\qquad L=1+r+\cdots+r^6,\qquad
 \alpha=15/14,\qquad\beta=13/14 .
$$
The maximum permitted increase in (1) is $3$ or $5\bmod6$, in alternation. Give a clock step weight $\alpha r^{s(i)}$ in the first case and $\beta r^{s(i)}$ in the second. On an arbitrary interval of clocks below $A7^h$, for fixed $A$, this changes the unmodified total by $O_A(1+h)$.

Indeed the alternating sum of the unmodified weights on an aligned block of length $7^k$ is, up to its initial sign and prefix weight,
$$
 (1-r+r^2-r^3+r^4-r^5+r^6)^k ,
$$
whose magnitude is at most 1. Here oddness of the radix makes the parity of a number equal to that of its digit sum. At most $O_A(1+h)$ aligned blocks suffice by the digit expansions of the two endpoints. The mean of the two factors is 1.

For $j\ge1$ let $g(j)$ be the least integer at least $j$ congruent to 3 or 5 modulo 6. Define
$$
 a_j=r^{2-g(j)}
 \begin{cases}\alpha,&g(j)\equiv3\bmod6,\\
 \beta,&g(j)\equiv5\bmod6,\end{cases}
 \qquad
 C(0)=0,\qquad C(y)=\min_{1\le j\le y}\big(C(y-j)+r^{s(y-j)}a_j\big). \tag{2}
$$
The sequence $a_j$ is nondecreasing, since $\alpha r^2<\beta$. Thus $C$ is nondecreasing by induction.

Consider any step with a positive increase $j$, and let $l$ be its maximum permitted increase. Then $j\le l$, $l=g(l)$ and $a_j\le a_l$. Hence $C(x_{i+1})-C(x_i)$ is at most the weight of the step. A nonpositive change satisfies the same bound. On the interval of positions $eQ\le x<(e+1)Q$, with $Q$ a power of seven, use instead $r^{s(e)}C(x-eQ)$. The same assertion holds, including a last upward step truncated at $(e+1)Q$, by exact separation of the digits at the input. No phase of the translated state needs to be chosen anew.

**Claim.** Write $B_k=C(7^k-1)$. Then
$$
 B_k>(201/200)L^{k-1}\qquad(k\ge3). \tag{3}
$$

## 2. The starting bound from 98 entries

The table gives the minimizing $j$ in (2) through $y=97$. Use the least in a tie and put zero at the origin. A row with index $l$ lists $y=7l,\ldots,7l+6$. Fractions in the calculation are exact.

| $l$ | Jumps |
|---|---|
|0|0, 1, 2, 3, 4, 5, 3|
|1|2, 3, 4, 5, 5, 2, 3|
|2|9, 5, 11, 4, 5, 1, 2|
|3, 5, 10, 12|3, 9, 5, 11, 5, 3, 9|
|4, 6, 11, 13|5, 5, 5, 11, 5, 3, 2|
|7|3, 9, 5, 11, 5, 8, 9|
|8|8, 9, 10, 11, 5, 2, 3|
|9|15, 5, 17, 4, 5, 1, 2|

To reproduce the calculation use $s(49u+7v+w)=u+v+w$ for digits $u,v,w$. For example $C(1)=C(2)=C(3)=5/4$, $C(4)=C(5)=\beta r^{-3}$ and $C(6)=(5/4)(1+r^3)$. In checking a proposed minimum $c$ at $y$, comparisons may stop at $j$ once $r^{13}a_j>c$ since the digit sum up to 97 is at most 13.

Put $V=C(48)$ and $W=(C(97)-C(48))/r$. The table gives
$$
 6.4074<V<6.4075,\qquad 4.9328<W<4.9329 ,
$$
and the exact equalities
$$
 C(97)-C(97-i)=r\big(C(48)-C(48-i)\big),\quad 0\le i\le36. \tag{4}
$$

We show that each block after the first in $0,\ldots,342$ is a scaled copy of the second, in the sense that
$$
 C(49q+t)-C(49q-1)=r^{q-1}\big(C(49+t)-C(48)\big),
 \quad 1\le q\le6,\quad 0\le t<49. \tag{5}
$$
The proof is by induction over $q$, then $t$. Jumps of length at least 49 cannot minimize, since $r^{18}a_{49}>L^2a_7$ and the jumps of length 7 up to 343 cost $L^2a_7$. For a jump within the new block, the induction on $t$ and the prefix $q$ scale its candidate as required. For a jump from the preceding block write the input as $49q-d$. If $d\ge38$, its cost alone is at least $r^{q-1+12}a_{38}>13r^{q-1}$. This exceeds both the possible deficit to $C(49q-1)$ and the proposed new gain together, bounded by $r^{q-1}(7+5)$ by the previous blocks. This exclusion works also at $q=1$. For $1\le d\le37$ the deficit scales exactly by (4) and the preceding instance of (5), and the cost of the jump scales by $r^{q-1}$. This proves (5), since the same retained candidates occur in the second block. Consequently
$$
 B_3=V+(L-1)W>24.267 . \tag{6}
$$

## 3. All higher digits

Define
$$
 D(t)=\max\big(0,\min\{a_{t+1},r^{-1}(\beta r^{-t}-\alpha r^{-2})\}\big),
 \quad E_k=\sup_{t\ge0}\big(C(t)-r^{6k-1}D(t)\big).
$$
We claim
$$
 B_{k+1}\ge L B_k-(L-1)E_k . \tag{7}
$$
Take $N=j7^k$ for $1\le j\le6$. For $0\le t<7^k$ use induction in (2) to show
$$
 C(N+t)-C(N-1)\ge r^j(C(t)-E_k).
$$
A jump with input at least $N$ works by induction. For an input $N-1$ the cost is $r^{j-1+6k}a_{t+1}$. For an input $N-d$, $d\ge2$, the cost minus the deficit to $C(N-1)$ is at least
$$
 r^{s(N-d)}(a_{d+t}-a_{d-1}).
$$
This is nonnegative. Now $s(N-d)\le j-2+6k$, $a_{d+t}\ge\beta r^{2-d-t}$ and $a_{d-1}\le\alpha r^{-d}$ since $g(d-1)\le d+2$. Thus when the difference inside the following parentheses is positive we have the lower bound
$$
 r^{j-2+6k}r^{2-d}(\beta r^{-t}-\alpha r^{-2}).
$$
This gives at least $r^{j-1+6k}D(t)$ in every case. The definition of $E_k$ completes the induction. Summing at the successive block ends gives (7).

Here are the remaining scalar estimates.
$$
 \begin{array}{c|ccc}
 k &3&4&5\\\hline
 E_k\text{ upper bound} &2.52&3.30&3.92\\
 \text{maximizing }t&16&19&28
 \end{array}
 \qquad E_k\le 3.16+5k/4\quad(k\ge6). \tag{8}
$$
For the table substitute the first 49 values of $C$ from Section 2 in the definition. For the tail note
$$
 C(t)\le3.16+5t/24,\qquad D(t)\ge\beta r^{1-t}\quad(t\ge12).
$$
The first bound follows from jumps of length six, since $a_6<3.16$ and every further jump from a positive multiple of six costs at most $r^6a_6=5/4$. For the second use $\alpha r^{10}<\beta(1-r^2)$. At $t=49$ the bound $3.16+5t/24-\beta r^{30-t}$ is negative and it decreases from there. This justifies the cutoff for the table. For $k\ge6$ and $t=6k+u$ with $u\ge0$, use $\beta r^{-u}\ge 5u/24$ by $\beta \exp(1)\log(7/6)>5/24$. This proves (8).

Finally divide (7) by $L^k$, and sum using (6)–(8). Every resulting ratio is at least
$$
 \frac{24.267}{L^2}-(L-1)\left(\frac{2.52}{L^3}+\frac{3.30}{L^4}+
 \frac{3.92}{L^5}\right)
 -\frac{1}{L^5}\left(3.16+\frac{15}{2}+\frac{5}{4(L-1)}\right)>1.0059.
$$
This proves (3). $\square$

## 4. Intervals of the last passage function

Use a record limit $f$ from [CriticalSpeed](../../all_bases/notes/comparison/CriticalSpeed.md) for (1) with $f(0)=0$. Let $g$ be its last passage function, on $0\le y<f(A)$ for the chosen final clock $A$. Write $M$ for the continuous digit mass of [DigitDelay](../../all_bases/notes/comparison/DigitDelay.md) at $b=7,r=6/7$. We obtain
$$
 M(7g(y))-M(7g(x))\ge (201/200)\big(M(y)-M(x)\big),\qquad 0\le x<y<f(A). \tag{9}
$$

First take grid levels $x,y$ with denominator $7^l$. In the approximating paths at scale $P=7^h$, consider each intervening position cell $[eQ,(e+1)Q)$ with $Q=7^{h-l}$. Choose disjoint traversals in increasing position order. For instance start the count at clock $g(x)P$ up to rounding, where the record is at most $xP+o(P)$. For each cell stop at the first subsequent attainment of its upper end and use the last uninterrupted segment from its lower end or above after the preceding stop. An entry by a crossing has excess $O(\log P)$ by the size bound in CriticalSpeed. The first cell allows initial excess $o(Q)$. No entire cell can be skipped at this fixed $l$. All these traversals end by $(g(y)+\epsilon)P$ for each fixed sufficiently small $\epsilon>0$ and large $h$. If an endpoint clock is at the start of the path use its first available input.

The cost inequality on a cell in Section 1 and (3) charge at least
$$
 r^{s(e)}\big((201/200)L^{h-l-1}-o(L^{h-l})\big)
$$
to that traversal. The initial cost is negligible since $C(u)\le a_1\sum_{j<u}r^{s(j)}$ and a segment of length $o(Q)$ has weight $o(L^{h-l})$ by two aligned blocks. Divide by $L^h$, remove the alternating factors by Section 1, and let $\epsilon$ decrease to zero. Summing over cells gives (9) since $M(7z)=LM(z)$. The result for nongrid levels follows by taking grid points inside the interval and using monotonicity of $g$ and continuity of $M$. $\square$
