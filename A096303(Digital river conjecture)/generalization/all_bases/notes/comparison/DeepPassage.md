# An explicit early-clock exclusion without a compactness cutoff

**Status.** Hand proof for $b\ge128$. We give a finite descent in digit sums. It replaces the limiting line extraction of [BernoulliLines](BernoulliLines.md) for one upper estimate. The large order in this note will overlap the upper range of a different, short-word argument. No array of this size has to be computed.

Use $D=b-1$, $s=s_b$, $F(x)=x+s(x)$ and
$$
 A=\lceil D/2\rceil+3,\qquad
 q=\lfloor b/2\rfloor+2+\lceil3b/8\rceil,\qquad
                 0\le a\le\lfloor b/2\rfloor+1.
$$
Fix integers $h$ and $S=b^h$ and allow a nonnegative portion of
$$
                    x(t+1)\le F(x(t))+a-s(t)                       \tag{1}
$$
with arbitrary entry clock in $[0,S]$ and height at most $H=3b(h+2)^{13}$. No phases are required.

**Theorem.** If $h\ge b^{b^{11}}$, the portion cannot reach $bS$ by clock $qS/b$.

Here is the idea. If the output covered too much mass, there would be an entire tree of clock intervals on which every small interval covers too much. Within this tree we mark clock locations at successive spatial levels. Adding a single digit of value one in space then requires at least two more units of digit sum in time. The exceptional possibility of spending just one unit would require passage at speed $b^v$ for some $v\ge2$ at too low a coefficient.

## 1. A bound for a short time budget

For $0<z<1$ write $L_z=\sum_{j=0}^D z^j$ and write $W_z([u,v))$ for $\sum_{u\le l<v} z^{s(l)}$ on integer intervals. A block with index $i$ and length $b^d$ has mass $z^{s(i)}L_z^d$. We use the same mass for clock and position.

We record two elementary estimates. Consider (1) at a possibly different coefficient $C$, using local nonnegative inputs and clock. On $[0,b^m)$ call a level $y$ good if
$$
                   s(x)\le s(y)+2D+(y-x)/b\quad (0\le x<y).
$$
For $z=e^{-1/T}$, $T\ge b$, the exceptional mass fraction is at most
$$
              E_z=\frac{bD}{L_z^3(1-1/L_z)^2}.                     \tag{2}
$$
Indeed at a violation with highest differing place $k$ we have $s(x)-s(y)\le Dk-1$, so $k>2$ and $y\bmod b^k<bD(k-2)$. Sum the suffix probabilities as in [FastLines, Section 1](FastLines.md). Here **the two in the definition of good stays fixed** for all speeds. A positive jump of length $l$ at clock $t$ pays for the newly crossed good levels in $(x,x+l]$ with total mass at most
$$
              z^{s(t)}\,\frac{T}{1-1/b}\exp((C+2D)/T-1).             \tag{3}
$$
Use $l\le s(x)+C-s(t)$ and maximize $l\exp(-(1-1/b)l/T)$. This argument applies until a target is first reached and counts every needed positive level at least once. In applying it we discard the initial interval including the initial height.

**Crude estimate.** With $R=b^p$, from an entry of height at most $R-1$ in $[0,R]$, a peak $Y$ at coefficient $C$ satisfies
$$
                         Y/(bR)\le[100(b+C_+)]^2,\qquad C_+=\max(0,C).
                                                                    \tag{4}
$$
For $Y\ge R$ use $b^m\le Y<b^{m+1}$ and $T=b+C_+$. We have $L_z\ge b e^{-D/(2T)}\ge0.60b$ and $E_z<0.04$. Apply (3) through $b^m$, discarding mass at most $L_z^p$ on entry. This gives $L_z^{m-p}\le100 T$. Use $L_z^2>b$.

**Fast estimate.** Let $2\le v\le11$. From height less than $b^{m-10}$ at any clock on $[0,b^{m-v}+b^{m-v-10}]$, reaching $b^m$ by the end requires
$$
                             C>0.91 b^v                             \tag{5}
$$
when $m\ge v+10$. Use $T=b^v$. Now $L_z\ge b-1/2$, $E_z<0.009$. The clock mass is at most $L_z^{m-v}(1+L_z^{-10})$. Thus
$$
 (1-E_z-L_z^{-10}) L_z^v\le
          (1+L_z^{-10})\frac{b^v}{1-1/b}\exp((C+2D)/b^v-1).
$$
The logarithmic losses from $E_z$, from the two small mass allowances together, from $1-1/b$, from $vD/(2b^v)$ and from $2D/b^v$ are respectively below $0.010,0.001,0.009,0.008,0.016$. This proves (5).

## 2. Finding a whole tree with large mass increments

Put
$$
 \lambda=1.15\log b/b^2,\quad r=e^{-\lambda},\quad L=L_r,\quad
                      W=W_r,\qquad N=b^{10}.
$$
We use $r^D>0.95$, $L\ge b e^{-\lambda D/2}>0.97b$ and
$$
                   r^{-A-a}<1.05 .                                \tag{6}
$$
They follow by decreasing $\log b/b$ from $128$ and using $A+a\le b+4$. Until a proposed first hit the height is below $bS$, so every upward step used is at most $H$. Denote by $X$ the running maximum, constant at the entry height before entry, clipped at $bS$ and constant after the hit. For a clock interval $I=[l,t)$ define
$$
                  \rho(I)=\frac{W([X(l),X(t)))}{L W(I)}.
$$
These ratios average with weights $W(I)$. A hit by $qS/b$ gives $\rho>1.07$ on the interval of clocks up to that time, since the initial mass is at most $H$, $q/b\le0.90$, and the clock mass fraction is at most $q/L$. Thus some aligned first-digit interval has ratio above $1.07$.

We detail a bound that applies on **any** aligned interval $I=[iR,(i+1)R)$, $R=b^p$, $p\ge h/2$. The following two assertions suffice.
$$
 \begin{aligned}
                    &\rho(I)<b^{16},\\
 \rho(I)>1.07\quad &\Longrightarrow\quad
 \text{the output contains a full aligned cell at some depth }w\le2\\[-2pt]
 &\hspace{22mm}\text{with } -A<a+s(j)-s(i)\le b^4 .                \tag{7}
 \end{aligned}
$$
Here a full cell at depth $w$ has length $bR/b^w$, index $j$, and is contained in $[X(iR),X((i+1)R))$.

Decompose that output interval into maximal aligned cells, starting at depth zero. At each positive depth at most $2b$ cells are needed, from the two incomplete cells of the previous depth. Stop at depth $\lfloor p/2\rfloor$. The two remaining pieces together contribute at most $2L^{-\lfloor p/2\rfloor}r^{-D(h-p)}<b^{-3}$ to the ratio. A full cell contributes $L^{-w}r^{C-a}$ with $C=a+s(j)-s(i)$.

For each such cell $C>-A$. In fact, remove its spatial origin and $iR$ in time, on the last nonnegative excess leading to the right end. The entry height is at most $H$, and the coefficient at most $C$ by subadditivity. If $C\le-A$, [SpeedB, Section 1](SpeedB.md) bounds the entire excess by $3bH$, smaller than the cell length. In particular all full cells of depths $w\ge3$ together contribute at most $2b\cdot1.05 L^{-3}/(1-1/L)<0.001$.

For whole cells at depth zero with a specified $C$, their number is at most $2+[100(b+C_+)]^2$. Apply (4) from the leftmost such origin through the end of the recorded increase, using the last nonnegative excess reaching that end. Its height on entry is at most $H<R$ and the upper comparison with coefficient $C$ still holds past later carries. This bounds the count. The contribution at depth zero with $C>b^4$ is less than $0.001$. Indeed it is bounded by the sum of $10^5 C^2 b^{-C/b^2}$ over these integers. For $C\ge b^4$ one has $C^2\le b^{C/(2b^2)}$, by checking the endpoint and using decreasing $\log C/C$. Sum the geometric tail using $(1-b^{-1/(2b^2)})^{-1}\le2b^2$. At depths one and two the same tail estimate suffices, with at most $2b$ cells per depth. The remaining coefficients from $1-A$ to $b^4$ give the first bound in (7) by the count above and (6). The discarded terms have total below $0.01$, proving the second bound.

Starting with the first-digit interval, move to a descendant at most $N$ places deeper if any such descendant has ratio below $1.06$. Specifically, use **another** interval at that same depth of higher ratio. The small one has relative clock mass at least $(r^D/L)^N\ge b^{-2N}$. Therefore the new ratio can be taken at least $(1+b^{-3N})$ times the old one. By (7) this process ends in fewer than $b^{4N}$ moves. Indeed $(1+b^{-3N})^{b^{4N}}\ge1+b^N$, and $1+N b^{4N}<h/2$. Hence we obtain $I$ as in (7) with $\rho(I)>1.07$ and
$$
         \rho(I')\ge1.06\quad\text{for every aligned descendant
                           through depth }N.                         \tag{8}
$$

## 3. Marking a clock at a prescribed level

Inside $I$ write the physical clock as $(i+t)R$, $0\le t<1$, and express global position in units of $bR$. For a terminating number $y$ let $s(y)$ mean the digit sum after clearing its denominator by a power of $b$. Use the full cell given by (7), starting at $y_0=j b^{-w}$. Put
$$
                 M=N-5,\qquad \eta=b^{-M-2}.
$$

At an aligned spatial level $y$ of depth at most $M-40$ with $[y,y+\eta]$ inside the chosen closed cell, one can mark an input clock $t=t(y)$ in $I$ such that
$$
 \begin{gathered}
             y\le X((i+t)R)/(bR)<y+\eta,\qquad
             s(\lfloor b^M t\rfloor)\le a+s(y)-s(i)+A .              \tag{9}
 \end{gathered}
$$
Indeed use the interval of inputs from the first attainment of $y$ in the running maximum on $I$ up to, but excluding, the first attainment of $y+\eta$. It is nonempty since $H\ll bR\eta$, and its starting excess is at most $H$ in integer coordinates. If (9) fails throughout, split these inputs at clock multiples of $R_*=R/b^M$. On a nonnegative excess in each part the coefficient is at most $-A$ after removing the spatial origin and the whole clock prefix. The bound $3bH$ again applies up to the end of that part. This bound can be repeated with the original floor $H$. On the last $3bH$ input clocks before a boundary the low clock digit sum is at least
$$
      D\big(p-M-\lceil\log_b(3bH)\rceil\big),
$$
larger than the digit sum of any such excess. Thus a continuing excess decreases by at least one on every one of these steps and a fresh crossing enters at most at $H$. If a first partial block ends earlier than $3bH$ steps from its start, the same decrease argument applies throughout it. The estimates use only $p\ge h/2$ and $h\ge b^{b^{11}}$, in particular $p-M>10\lceil\log_b(3bH+1)\rceil+100$. Consequently the second level cannot have been reached. This proves (9), also for paths with downward steps allowed by (1).

## 4. The descent

Begin with $y_0$. At each stage use a position $y$ obtained by adding individual digits equal to one at strictly increasing depths. The number of additions needed will be less than $2b^4$. Consequently (9) permits at most $4b^4$ nonzero digits of the marked time through depth $M$, by (7). Choose $d$ past the last spatial digit, at least 40 places past the preceding chosen $d$ if there was one, with the next 32 time digits after $d$ all zero. This is possible by trying consecutive groups of 40 places. Even $2b^4$ selections using $40(4b^4+2)$ places each fit before $M-80$. Put
$$
           u=b^{-d}\lfloor b^d t\rfloor,\qquad
           C=a+s(y)-s(i)-s(u),\qquad R_d=R/b^d .
$$
Thus $C\ge-A$. Initially $C\le b^4$. We prove it decreases by at least one at every stage. In particular we may assume $C\le b^4$ in the step below. The next position $y'=y+b^{-d}$ and its small marker interval remain inside the chosen cell since the sum of all the added powers is less than half its length.

Take any mark $t'=t(y')$ from (9). We have $t'>t$ and $u\le t<u+b^{-d-32}$. Suppose that
$$
                    t'\ge u+b^{-d-m},\qquad 0\le m\le10 .
$$
Apply (8) by summing over aligned clock intervals on
$[u+b^{-d-30},u+b^{-d-m})$ in the local time variable. The output there is contained in $[y,y'+\eta]$ in normalized position. The first spatial block has length $bR_d$ and the following piece costs at most $L^{-30}$ times its mass since $s(y')=s(y)+1$. The clock block has mass $r^{s(i)+s(u)}L^{p-d-m}$ before deleting the short prefix. Thus
$$
            1.06(1-L^{-20})\le L^m r^{C-a}(1+L^{-30}).             \tag{10}
$$
For $m=0$ this contradicts (6), so $t'<u+b^{-d}$.

The first 20 digits of $t'-u$ **after place $d$** must sum to at least two. To see this put $\delta=(t'-u)b^d$. If $\delta<b^{-10}$, the passage of $bR_d$ above $y$ would require $C>0.91 b^{11}$ by (5). Indeed on the last nonnegative portion above $y$ after the mark $t$, subtract $y bR$ from position and $(i+u)R$ from time. The initial excess is at most $\eta bR+H$ and the coefficient at most $C$. The time digits add on the needed inputs, and no actual start or crossing can supply a larger entry. This contradicts $C\le b^4$.

If the first 20 digits sum to at most one, we now have
$$
                 b^{-m}\le\delta\le b^{-m}+b^{-20}
                     \quad\text{for some }1\le m\le10 .
$$
The same use of (5) gives $C>0.91 b^{m+1}$ since $b^{-20}\le b^{-m-10}$. But (10) then fails. In fact
$$
             L^m r^{C-a}\le
             b^{m-1.15(0.91 b^{m-1}-a/b^2)}<1 ,
$$
first at $m=1$ and then by the larger successive decrements. This proves the digit assertion.

As $u\le t'<u+b^{-d}$, the new clock has the prefix $u$ and has gained at least two units of digit sum by position $d+20$. The space digit sum has increased by only one. At the next choice the coefficient is therefore at most $C-1$. Fewer than $2b^4$ such steps force a value below $-A$, contradicting (9). This finishes the proof. $\square$

The [arithmetic checks](verify_mesh_passage.py) include the uniform margins, the placement of the digit groups and the comparison of the time and spatial masses. The argument applies to a finite trajectory at the given height. It does not use differentiation or an unspecified rate of convergence in a limit theorem.
