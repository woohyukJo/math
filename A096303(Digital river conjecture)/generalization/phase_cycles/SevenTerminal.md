# A single large carry joins both phases on a growing interval in base seven

Let $s=s_7$, $F(x)=x+s(x)$, $T_e(x)=F(x)+e$. In [SevenFirstMeeting](SevenFirstMeeting.md) and [SevenLaunch](SevenLaunch.md) the starts have prescribed digits. Here a whole interval of incoming positions is allowed, with an additional interval near the end of the first row. The two distinct passage times in [SevenExit](SevenExit.md) make the construction possible.

## 1. The terminal interval

Let $l\to\infty$, and take
$$
 h=7^l-l^2,\quad H=6h,\quad P=7^h,\quad B=P^2,\quad d=P-H-1 .
$$
Write $q(h)=o(H)$ for any nonnegative allowance and fix any $A>0$. Use the two sets of nonnegative offsets
$$
 \mathcal I=[0,H+q(h)]\ \cup\ [P-h^A,P+H+q(h)] . \tag{1}
$$

**Theorem.** There is an explicit integer $d'=246l+O(\log l)$ with $d'\equiv1\bmod6$ such that, for every fixed $e\ge0$ and all sufficiently large $l$, the following holds. For any prefix $M\ge1$ with
$$
 s(M)+e=d,\qquad s(M+1)+e=d', \tag{2}
$$
all starts $MB+x$, $x\in\mathcal I$, $3\nmid x$, visit the same point under $T_e$ by time $P+2$. Prefixes (2) exist. The choice of $d'$ is independent of $e,A,q$.

On the first interval, shifted residues $2$ and $4$ modulo 6 visit this point in $P+1$ and $P+2$ steps, respectively. In particular every pair of starts from these two respective residues in the first interval meets with the prescribed one-step difference.

The theorem also allows arrivals from earlier positions that can be written in the form $MB+x$ from (1). A reduction of arbitrary earlier orbits to this form would imply the full assertion on the nonzero label.

## 2. Positions at the boundary

Use local coordinates on the block of width $B$ with drift $d$. For a position $Z=iP+y$ let $i$ be its assigned row. On a unit advance of the assigned row the formulas are
$$
 y'=\begin{cases}
 F(y)+s(i)-H-1,&0\le y<P,\\
 y+s(i-1)-1-s(-1-y),&-P<y<0 .
 \end{cases} \tag{3}
$$
A position with $y<0$ lies in the physical row just before the assigned row, so $i\ge1$ there. In that part put $v=-1-y$ at clock $i-1$. This gives $v'=F(v)+1-s(i-1)$, with the new clock normally $i$. At an output $v'\ge P$ keep the old assigned row and subtract $P$ from the tentative $v'$. This counts one row repetition.

Start from $x$ in the left interval of (1), assigned to row zero. At the first output we have $y=F(x)-H-1$. If it is negative, the comparison starts at clock zero with a checkpoint of height $H-F(x)$. Otherwise it is $o(H)$, and the next update gives a checkpoint of height $H-o(H)$ at clock 1. On the initial comparison the phase is
$$
 p\equiv-2(x+d)\pmod6 .
$$
Indeed $v_i-i\equiv-(Z+d)\bmod6$ at local comparison clock $i$, with $Z$ the position after $i+1$ steps. Thus $p=2,4$ on the allowed starts. In particular $p=x+d$ on the two even residues modulo 6.

For the right interval start in assigned row one with $y=x-P$. A negative $y$ already gives a nonnegative comparison at clock zero. If its phase is not yet aligned modulo 6, take its first step. The output at clock 1 is nonnegative and at least 1 by the rule, and has an aligned nonzero phase. For a nonnegative $y$, the first assigned advance gives $F(y)-H$. If negative, the comparison at clock 1 has height $H-1-F(y)$. Height zero here would have displacement $-1$, impossible since one physical update has aligned the phase. If the first output is nonnegative, it is $o(H)$, and the second gives a checkpoint at clock 2 with height $H-o(H)$. All these starts use polynomially bounded heights and clocks. The label condition uses $P\equiv1$, $d\equiv0\bmod6$ and $s(M)+e=d$.

In both cases use SevenExit. For an output at comparison clock $a=P-t$ with value $P+w$, the new assigned row is $a$ and $y=-1-w$. The remaining $t$ assigned advances use the two rows below:
$$
 \begin{array}{c|rrr}
 p&t&w&z_1\\\hline
 2&228&4&-22\\
 4&186&8&-24
 \end{array}
 \qquad z_1=-2-F(w)-s(t).
$$
Indeed $s(a-1)=H-s(t)$, so (3) gives $y=H+z_1$ after the next step. Thereafter use $y=H+z$. If $u$ advances remain, a positive input has
$$
 z'=z+s(H+z)-1-s(u-1). \tag{4}
$$
The number of such updates is $t-1$, independent of $l$. Thus throughout them $|z|=O(l)$ by first crossing, since $H+z$ has $l+O(1)$ digits in that range. All these coordinates lie strictly between 0 and $P$. No further repetition or skip occurs, and there is no earlier arrival at $B$.

Since $H=6\cdot7^l-6l^2$, in the whole range of (4) we have
$$
 s(H+z)=6l+5-s(6l^2-1-z)=6l+O(\log l).
$$
This gives the two actual endpoints $B+u_p$ with
$$
 u_2=H+227\cdot6l+O(\log l),\qquad
 u_4=H+185\cdot6l+O(\log l). \tag{5}
$$
The exact offsets are obtained by (4) starting at the table values. Each endpoint is reached at time $P+1$ from the first interval and $P$ from the second. All points up to that last update are within the block.

## 3. The next drift

Take
$$
 d'=u_2-F(u_4).
$$
By (5) and the same digit formula at $u_4$ we have $d'=41\cdot6l+O(\log l)$. The local starts 2 and 4 in the left interval reach the two respective offsets in the same number of steps. The residues of $B+u_2+d$ and $B+u_4+d$ are doubles of one another modulo 6. Since $B\equiv1\bmod6$, this gives $d'\equiv d+1\equiv1\bmod6$.

For large $l$ put $\tau=(d+1-d')/6$, take any positive $N$ with nonzero units digit and $s(N)=d'-e$, and set $M=N7^\tau-1$. This gives (2). At the boundary the actual step from $(M+1)B+u_4$ is exactly to $(M+1)B+u_2$. All claimed starts therefore meet. $\square$

## 4. Larger ranges with a small exceptional set

The proof works whenever a checkpoint occurs at a polynomially bounded clock and height, with the same indexing. For example fix $0<\epsilon<1$. In $[0,H^{2-\epsilon}]$ the fraction of nonzero-label starts not covered by this argument is $O_\epsilon(H^{-\epsilon}\log H)$. This concerns one and the same prefix from (2).

Indeed put $n=\lfloor x/H\rfloor$, so $n\le H^{1-\epsilon}$. Exclude a strip of width $C(n+1)\log H$ at each end of $[nH,(n+1)H)$, with $C$ a sufficiently large fixed constant. During the first $n+1$ updates of the positive branch in (3), each step differs from subtraction of $H$ by $O(\log H)$ as long as the input is present. Thus the first $n$ outputs remain positive by the lower strip, and the next gives a negative input with $-1-y\ge n$ by the upper strip. Its phase is aligned and the comparison begins at a checkpoint at clock $n$. This argument includes the last partial interval by excluding its intersection with the same strips. Summing the widths proves the estimate. All the retained points still meet by time $P+2$.

The immediate preceding block of width $B$ has coefficient 2 when $M=N7^\tau-1$ and $\tau\ge1$. Controlling the positions that it can deliver to the terminal interval is an additional requirement for a global proof. The special family (1) and the density estimate in this section do not imply such control.
