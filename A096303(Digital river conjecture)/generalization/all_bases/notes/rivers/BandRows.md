# Physical meeting intervals from the fast band

**Status.** Hand proof candidate. Let $b\ge128$, $D=b-1=2^\alpha m$, $m$ odd, $s=s_b$, $F(x)=x+s(x)$. Take a large power $P=b^h$,
$$
           Q=P/b,\qquad R=Q/b,\qquad H=Dh,\qquad
             d=P-H-A,\qquad T_d(x)=F(x)+d .
$$
A label is a doubling cycle of $x+d\bmod m$. Use a nonzero label. Write
$$
    A_{\min}=\lfloor3D/4\rfloor+4,\qquad
    A_{\max}=\lfloor39b/50\rfloor+1
$$
as in [FastBand](../comparison/FastBand.md). The allowances below can be taken common to all these labels and to all the indicated coefficients at a fixed base.

## 1. The two intervals

There is a fixed $\epsilon_b>0$ such that for every $A_{\min}\le A\le A_{\max}$, on the pairs of nonnegative integers
$$
               0\le i\le\epsilon_b P,\qquad |x-iP|\le\epsilon_b P,
                                                                    \tag{1}
$$
one has, with $N=Q+1$,
$$
 \boxed{\quad T_d^{N-i}(x)=T_d^{N-i'}(x')
          \quad\Longleftrightarrow\quad
        2^{-i}(x+d)\equiv2^{-i'}(x'+d)\pmod m .\quad}               \tag{2}
$$
All steps use one fixed drift. This is the conclusion of [LinearRows](LinearRows.md) on the present explicit base and coefficient range.

There is a larger left interval at the cost of more steps. Take an integer $J\ge1$ and iterate $j\mapsto\lceil3j/10\rceil$ from $J$ until reaching one. Let $k$ be the number of iterations, zero if $J=1$. Whenever
$$
                A_{\min}+k+2\le A\le A_{\max}-J,                    \tag{3}
$$
we may replace (1) by
$$
             0\le i\le\epsilon_b P,\qquad
                   -JQ\le x-iP\le\epsilon_b P                     \tag{4}
$$
and take $N=(k+3)(Q+1)$ in (2). For every $b\ge256$ one may take
$$
             J=\lfloor b/100\rfloor,\qquad A=A_{\min}+k+2 .
$$
In particular $JQ>P/150$. Indeed $A_{\max}-A_{\min}>0.03b-3.25$. For $J=2$ this is greater than four. For $J\ge3$ it gives at least $3J-3$ by integrality, and $k\le J-2$ since three goes straight to one. Thus (3) holds, and $k+3<b$ in all cases of (3).

The left width is a fixed fraction of the distance between rows, independent of how large the base is. Both versions leave gaps and the corrected phase in (2) is essential.

## 2. Reaching the fast comparison from both sides

Write a physical position as
$$
                              (t+1)P-1-y .
$$
In cell $p$ of length $Q$ put $t=pQ+u$ and $a=A-p$. For $-P\le y<P$ use the tentative rules
$$
 y'=\begin{cases}
       F(y)+a-s(u), &y\ge0,\\
       y+H+a-s(u+1)-s(-1-y),&y<0 .
     \end{cases}                                                    \tag{5}
$$
These are exact for $0\le u<Q$ since $p+1<b$. If $y'\ge P$, keep $t$ and use $y'-P$ at that clock. This is a hold. Otherwise advance $t$. The normalized comparison residue before division by the clock rotation is
$$
                 y-u+a-1\equiv-(x_{\rm current}+d)\pmod D .
$$
It doubles on each physical update. On a fresh negative portion, the deficit $-1-y$ stays $O_b(h)$ until the end of the cell or a return. Indeed it starts at $O_b(h)$ and complementing the clock in $h$ digits gives a fixed decreasing-clock coefficient. Use [AnyStride, (2)](../comparison/AnyStride.md).

We record the two facts from the delayed start argument of LinearRows needed here. Suppose $A_{\min}\le a\le A_{\max}$ and the phases are stable. For sufficiently small $\eta_b>0$ they read as follows.

* From $0\le u_0\le\eta_b Q$ and $-\eta_b P\le y(u_0)<P$ there is a first tentative hit of $P$ by the end of the cell with positive lead, staying in the signed chart until the hit.
* If also $y(u_0)\le\eta_b P$, that hit uses the unique bounded pair of FastBand for its deadline tag.

We spell out the uses of earlier estimates so that no unspecified lower cutoff in $b$ is imported. The upper estimate for the second assertion is FastBand, Section 3, applied on each nonnegative portion. It excludes a hit before the last coarse interval and gives excess $O_b(h)$ at the penultimate cut $(I,bI)$, $I=(b-1)R$, if present. Require $\eta_b<\theta/b^3$ for $\theta$ in FastBand. Fresh heights after a sign change are $O_b(h)$.

For the lower argument use [BoostedShift, Sections 1–2](../comparison/BoostedShift.md) on a nonnegative portion with any clock shift $U$ a power of $b$. Its line estimate (4) uses $a-1\ge\lceil b/2\rceil+8$, true here. On negative inputs (5) is at least the signed rule there, with extra amount $1+s(u)-s(u+1)\ge0$. Choose a fixed exponent $l\ge2$ such that $a+Dl-2$ suffices for [FastStride, Section 3](../comparison/FastStride.md) at stride $b^3$. Its cutoff on the coefficient is finite at every fixed base. Put $U_0=Q/b^{l+3}$, $V=U_0/b$ and require $u_0\le V$, $y(u_0)\ge-V/10$ by decreasing $\eta_b$.

If still below zero at $V$, the deficit there is at most $V/2$ by AnyStride with the clock complemented below $V$ as in LinearRows, Section 2. Until recovery from this deficit $y+V$ has lower coefficient $a+D(h-\log_b V)-1$ on the clock from $V$. [SpeedB, part 1](../comparison/SpeedB.md) forces return by $V+V/b+1$. Fresh deficits through $U_0$ have size at most $D\log_b U_0+o(h)$ by AnyStride. At $U_0$ a negative position recovers in at most two further steps. A nonnegative initial position of arbitrary height below $P$ needs just the fresh deficit estimate.

Start the shifted line at $U_0$ unless there has already been a hit. Shorten $U$ to $U/b$ at the times $b^l(U_0+\cdots+U)$ until $U=O_b(h)$. The proof of BoostedShift uses the boost $a+Dl-2$ over $2bU$ in space during $U/b$ clocks, for which $b^3U/b>2bU$ here. The reverse coefficient at each new power in (5) of that note is fixed. All remaining bounds there require only that the least $U$ exceed a sufficiently large constant times $h$, which is ensured by its stopping rule. The result gives $y\ge bu-O_b(h)$ on the final half before a hit.

For clarity, this error yields a start at clock at most two over the penultimate pivot, unless there was already a hit. Use the earlier cut $I'=(b-2)R$ first. Its deficit of size $O_b(h)$ recovers within a bounded number of inputs since each gain below $bI'$ is $D(h-1)-O_b(\log h)$ there. At a sufficiently large fixed power shift $W$ after $I'$ every fresh fall has size $O_b(1)$ and returns within two clocks. Begin the shifted barrier of SpeedB with clock $u-W$, as in [FiniteClasses, Section 1](FiniteClasses.md). At $I$ either $bI$ has been reached, or its deficit is bounded. Indeed a recovery in progress at the latter time would involve an already attained level $Z$ in $[b(I-W)-6b,bI)$, whose order is bounded since $bI$ has unbounded order. Its recovery bound is $3D\nu_b(Z)$, also bounded. If $bI$ has been attained and subsequently lost, use the decreasing comparison at $-a-D$ up to $I$ under that pivot, giving a deficit at most $D(h-2)+o_b(h)$. This uses only the digit identities for the simple multiple $bI=(b-1)Q$ and the clock $I$. In either case the local crossing above $bI$ is by clock two.

The excess at that start is below $Q$ if the final target has not yet been hit. On the last interval it obeys the exact rule at $a$ until a hit. FastBand, Section 4, gives a hit with positive lead, with arbitrary starting height. Under the additional upper hypothesis the excess starts at $O_b(h)$, and Section 5 there gives the prescribed bounded pair. This proves the two facts.

## 3. The effect of a hold

We establish the reduction in (4). In one cell assume the incoming nonnegative depth is at most $jQ+O_b(h)$ for some $1\le j\le J$, allowing instead a negative input as in Section 2. Assume also $a+j\le A_{\max}$. There is a hold by Section 2, and the first hold is at local clock at least
$$
                               (b-j)R-O_b(1).                       \tag{6}
$$
Indeed take the last nonnegative excess over $jQ$ through the tentative crossing. After removing $jQ$ it has exact coefficient $a+j$ and target $(b-j)Q$. Its entry has size $O_b(h)$. The bounded-lead upper projection in Section 3 of FastBand applies to this simple multiple too. For a hit by the deadline remove the matching prefixes of the last cell of length $R$ before $(b-j)R$. The preceding excess bound is $O_b(h)$ there, and one obtains the same first hit of $Q$ by clock $R$ from a polynomial floor. If $b-j=1$ no removal is needed. The hold itself has index one less than the tentative hitting clock.

After the hold the new depth is $O_b(h)$. If earlier than $(b-j)R$, it remains of that size up to this clock by (6). Subtract $(b-j)R$ from time on the remaining portions. Each nonnegative portion now starts at $O_b(h)$ and has actual coefficient
$$
                 a-b+j\le A_{\max}-b\le 1-0.22 b .
$$
Consider any such portion until the end or a second proposed hold. Apply [FastBand, (2)](../comparison/FastBand.md) with $\lambda=5.5/b$ and scale $Q$ in time. The available local clock extends at most to $jR$. For the normalized peak $z$ in units of $P$ we obtain on every subsequential limit
$$
           V_\lambda(z)\le e^{-1.21} V_\lambda(j/b)
                                    <0.30 V_\lambda(j/b).          \tag{7}
$$
For $k'=\lceil3j/10\rceil$ the grid formula gives $V_\lambda(k'/b)\ge(k'/j)V_\lambda(j/b)$ by concavity on the grid. Thus the actual peak is strictly below $k'Q$ at all large heights. In particular no second hold occurs.

When $j=1$ apply (2) instead at scale $R$ in time. The clock now has length at most $R$, and every limiting peak $z'$ in units of $Q$ satisfies $V_\lambda(z')<0.30$. Since $V_\lambda(\theta)\ge1-e^{-0.44}>0.30$, the entire peak after the hold is below $\theta Q$. All bounds are uniform by the same subsequence argument, including arbitrary times of a last sign change.

The cell after this last reduction begins at positive depth at most $\theta Q$ or with a fresh negative allowance $O_b(h)$. It again has one hold with positive lead. Use the cap of FastBand at scale $R$ on all $b$ intervals of that length. In the last such interval the tentative hit of $P$ cannot occur by local time $\lceil0.86b\rceil R/b$ from its left endpoint. Earlier intervals cannot reach $P$ by the cap. Thus on every remaining clock after the hold the first two time digits have sum at least
$$
                         D+\lceil0.86b\rceil ,
$$
since the hold uses the clock before the tentative output. On each of the remaining intervals of length $R/b$ the new upper coefficient is at most $a-D-\lceil0.86b\rceil\le-\lceil D/2\rceil-3$. The unrestricted linear bound of SpeedB keeps all depths $O_b(h)$, applying it afresh over at most $b$ intervals. This excludes any second hold and gives the small initial allowance for the final cell.

## 4. Positions and times

For $i\ge1$ initialize $t=i-1$ and $y=iP-1-x$. At $i=0$ use one physical step first, giving $t=0$ and $y=H+A-1-F(x)$. If needed advance a further $\alpha$ steps for stability. These boundedly many steps change the depth by $O_b(h)$, with no hold, when $\epsilon_b$ is sufficiently small and $h$ is sufficiently large. Take $\epsilon_b$ small enough that the allowed starting time and negative depths fit Section 2, and that the small positive allowance there holds in (1). In (4) the positive allowance in the first cell is $JQ+O_b(h)$.

For (1) use the canonical pair in the first cell. For (4) the first $k$ holds reduce the integer allowance to one, and the next two cells give the small entry for the final cell as just proved. In both cases write $l$ for the total number of cells, $1$ or $k+3$. The coefficient of the final cell is in the band by (3) or (1). Its canonical pair $(\tau,w)$ is read at position
$$
                              (lQ-\tau)P-1-w
$$
after exactly $l(Q+1)-i-\tau$ physical steps. The extra $l-1$ steps before the last cell are the holds of the preceding cells. Before projection modulo $m$, the deadline tag is stable, and after projection it equals $-2^{l(Q+1)-i}(x+d)$. Two equal corrected residues therefore give the same tag and the same pair. Advance by their common $\tau$ further steps to prove sufficiency in (2). Necessity follows by doubling the phase. $\square$

The [integer checks](../comparison/verify_fast_band.py) include the row rule, the powers after resetting, the count of cells and the final correction. The proof does not identify distinct corrected residues at these clocks.
