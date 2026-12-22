# A decimal clock advancing by two

Write $s=s_{10}$, $F(x)=x+s(x)$ and $\rho(i)=s(2i)$. At step $i$ call $t=2i$ the even clock. In
$$
 w'=F(w)+c-\rho(i),\qquad p=2^{-i}(w-2i+c-2)\pmod9 \tag{1}
$$
the phase $p$ is unchanged. Split the units modulo 9 into
$$
 A=\{1,4,7\},\qquad B=\{2,5,8\}.
$$
Negation and doubling each interchange the two sets. A clock translation by an even multiple of five **steps** preserves the two sets. In particular removing a prefix of length $10^n$ in even clock units, $n\ge2$, rotates phases by $2^{10^n/2}\equiv4\bmod9$.

**Exit theorem.** Let $E=d10^n$, $1\le d\le9$, $n\ge1$. In (1) take $c=2$, $p\in A$. If $t\equiv0,2,4\bmod10$ and $t\le w<E$, then the path reaches $w\ge E$ by even clock $E$ without any intervening negative input.

This local restriction on the starting clock matters. For example $(t,w)=(18,20)$ has phase in $A$ but the loss there requires separate treatment. We will exclude its history when starting on the stated clocks.

## 1. Reverse estimates

Let $R_c(H)$ denote the unrestricted peak of
$$
 X'=\max(H,G(X)+c-s(t)),\qquad
 G(X)=\max_{0\le x\le X}F(x),
$$
from floor $H$, on all even descending words $t=10^n-2,10^n-4,\ldots,0$. As usual this also permits arbitrary starts and restarts up to the floor. We use
$$
 s(10^n-2-2i)=9n-1-\rho(i)\qquad (0\le2i<10^n).
$$

**Raising a coefficient.** If $R_{c-1}(H)\le10^\ell$, $\ell\ge1$, take $c\ge0$ and $n$ with $9n\ge13.5\ell+c+2$ and $10^n>18n+c+1$. Then
$$
 R_c(H)\le H+(18n+c)10^n<10^{2n}. \tag{2}
$$
For a descending word of depth $m\ge n$ from a ceiling $10^\ell$, the total gain before reaching the floor on an initial $u\le10^\ell$ updates is at most
$$
 (9\ell+c+1-9m)u+\sum_{i<u}\rho(i)\le-u .
$$
Indeed $\rho(i)=s(\lfloor i/5\rfloor)+2(i\bmod5)$. On this prefix every lower digit of $\lfloor i/5\rfloor$ has mean at most $4.5$ by complete periods and the increasing final part. The leading digit at position $\ell-1$ has mean at most $1/2$, and the doubled remainder has mean at most 4. The decrease both justifies the input ceiling and gives agreement with the floor-started comparison by $10^\ell$ steps. As in [Note 02](../../all_bases/papers/BeyondTernaryRivers/BeyondTernaryRivers.tex), split a word of depth $m+1$ into ten words of depth $m$. All but the last have coefficient at most $c-1$, hence return below $10^\ell$ after the initial decrease. The last uses the depth induction hypothesis after agreement. For depths up to $n$ use first crossing of $10^{2n}$ and the increment bound $18n+c$. This proves (2).

For floor 100 these are the five-step ends on $98,96,\ldots,0$ with incoming value $V$. For $G(X)$ try $X$ and all nonnegative $10^a\lfloor X/10^a\rfloor-1$ by the highest differing digit.

| $V$ | $c$ | Ends | Peak among outputs |
|---:|---:|---|---:|
|117|$-3$|105, 106, 107, 108, 109, 110, 113, 114, 115, 117|117|
|129|$-2$|106, 107, 108, 109, 110, 113, 114, 115, 117, 129|129|
|154|$-1$|140, 130, 120, 110, 113, 114, 115, 117, 129, 154|154|
|154|0|143, 133, 123, 113, 114, 115, 117, 129, 154, 196|196|
|196|$-8$|168, 126, 102, 103, 104, 105, 106, 107, 108, 109|187|
|196|1|210, 213, 214, 215, 217, 229, 254, 296, 337, 391|391|

We obtain
$$
 R_{-3}(100)\le117,\quad R_{-2}(100)\le129,\quad
 R_{-1}(100)\le154,\quad R_0(100)\le196,\quad R_1(100)\le391 .
$$
For the first four use the extra unit of cost on every nonfinal block. For the last, a block whose prefix has digit sum at least two returns to 154 from 154. A prefix of weight one can give 196. If this prefix exceeds 1 then its successor in decreasing order has weight at least 9, restoring 154. Otherwise only the last block remains.

In particular
$$
 R_1(9(p+1))\le10^p/2\qquad (p\ge3). \tag{3}
$$
Indeed $R_2(100)<10^7$ by (2) with $\ell=3,n=5$. Taking the pivot $10^r$ gives $R_1(10^r)\le10^r+R_2(9r)$ since $G(10^r-1)=10^r+9r-1$. This proves $R_1(10^r)\le10^{4r}$ for $2\le r\le11$. At $r\ge12$ put $v=\lceil\log_{10}(9r)\rceil$, apply strong induction at $v$, and raise once at $\ell=4v$, $n=6v+1$. Then $2n\le4r-1$ by $v\le2+\log_{10}r$. This proves the power bound for all $r$. For (3) use floor 100 up to $p=10$, the sharper bound $R_1(1000)<1000+10^7$ up to $p=110$, and the power bound at $\lceil\log_{10}(9(p+1))\rceil$ thereafter. A fixed number of further raises also shows that $R_c(H)$ is polynomially bounded in $H$ for any fixed $c$.

## 2. Long carries

Call $w\ge t$ a checkpoint. Equality is impossible by the phase. At a checkpoint let $k$ be the highest position at which $t$ and $w$ differ. For $k=0$ the gap doubles. Otherwise put
$$
 t=C-u,\qquad w=C+z,\qquad H=9k,\qquad r=C-w ,
$$
where $C$ is the next multiple of $10^k$ after $t$. Then $u$ is even, $\nu_{10}(C)=k$, $C+10^k\le E$, and $s(w)=s(C)+s(z)$ by the common higher prefix.

At $k\ge2$ give priority to the following passage. If $u\le H+10$ and the next value is below $C$, continue until a checkpoint **at or after** $C$, ignoring intervening checkpoints. Outside this rule a checkpoint is preserved. Indeed when $w'\ge C$ we have $w'\ge t+2$, and otherwise $u>H+10$ and the formula below gives $w'\ge C-H+4>t+14$.

Before $C$ put $j=u-2$. The updates are
$$
 r'=\begin{cases}
 H-4-F(-r)-s(j),&r\le0,\\
 F(r-1)-2-s(j),&r>0 .
 \end{cases} \tag{4}
$$
In particular $r-1$ on its nonnegative portions has peak bounded by $R_{-3}(H-5)$. The nonpositive displacements also stay local. After the first priority step $r>0$. For $k\ge3$, later inputs $C+z\ge C$ before $C$ satisfy $z\le2+s(u)$ by (4). Indeed entry from below has this bound, and then $F(z)\le H-2$ preserves it at the next clock. For $k=3$ use $s(u)\le10$ on even $u\le37$. For $k\ge4$ use $s(u)\le9+(H+10)/10$. At $k=2$ the weaker $z\le13$ suffices since $F(z)\le18$ there and $s(u)\le9$ on even $u\le26$ after the first step.

At $t=C+j$, $j\ge0$ even, the positive displacements obey
$$
 r'=F(r-1)-H+s(j). \tag{5}
$$
We claim a nonpositive displacement occurs by $j=6$. For $2\le k\le6$ take $R=0$ and for even $j$ from the largest one at most $H+8$ down to zero use $R'=\max(H-4,G(R-1)-2)-s(j)$, omitting empty $G$. This permits a fresh first loss at every such clock. Then use (5) with $G$.

| $k$ | Outputs through $C$ | Outputs after $C$ |
|---:|---|---|
|2|6, 8, 10, 14, 7, 7, 9, 11, 15, 9, 8, 10, 14, 16|3, $-12$|
|3|16, 18, 20, 17, 15, 17, 19, 23, 18, 16, 18, 20, 26, 22, 21, 23, 25, 28|9, $-9$|
|4|24, 26, 28, 23, 23, 25, 27, 29, 26, 24, 26, 28, 32, 29, 29, 31, 35, 38, 37, 37, 39, 45, 50|26, $-2$|
|5|34, 36, 29, 31, 33, 35, 37, 32, 32, 34, 36, 38, 35, 33, 35, 37, 41, 40, 42, 44, 46, 51, 52, 54, 56, 61, 71|39, 6, $-31$|
|6|42, 44, 37, 39, 41, 43, 45, 38, 40, 42, 44, 46, 41, 41, 43, 45, 47, 44, 42, 44, 46, 50, 51, 53, 55, 58, 66, 66, 68, 74, 80, 93|52, 10, $-32$|

For $k\ge7$ use the following pivots on $r-1$. The last two columns bound $r$ and $s(r-1)$ respectively.

| $H$ | Pivot | $V$ | $S$ |
|---|---:|---:|---:|
|63 through 105|0|118|18|
|106 through 205|100|230|20|
|206 through 305|200|355|27|
|306 through 404|300|497|27|
|405 through 1000|1000|1130|27|
|$H>1000$, $P=10^p\le H<10P$|$dP$|$dP+P/2+1$|$9(p+2)$|

In the first five rows use the floor 100 after removing the pivot, increasing $-3$ by the pivot's digit sum. In the last row take $d$ least among $1,2,3,4,10$ with $dP\ge H$. Each injection into the excess is at most $9(p+1)$ by the digit bound at $dP-1$. Its coefficient is at most 1, so (3) applies. In all cases $V<10^k$ and $3(H+1-S)-6>V$, using $p\ge3$ in the last row. Therefore three positive-input steps of (5) suffice, and the estimates validate the two adjacent blocks by first crossing.

For $x=-r\ge0$ at $j\le6$ with $x<j$ the only pairs $(j,x)$ are $(2,1),(4,2),(6,2),(6,5)$. Indeed $x-j\equiv(-1)^{j/2}\bmod3$ since $C/2$ is even. With $x'=F(x)+2-s(j)$ the last pair gives $6,6,13$ through $j=12$. The first three lie on
$$
 (2,1)\to(4,2)\to(6,2)\to(8,0)\to(10,-6)\to(12,H-11).
$$
For $k\ge3$ this is a checkpoint. For $k=2$ the value 7 at 12 continues as $13,14,14,12,15,19,25,26,26,33$, reaching a checkpoint at $j=32$. Thus each priority passage ends by $C+12$ or at exactly $C+32$. All original states remain nonnegative and all clocks used before recovery are below $E$.

## 3. The short loss and its predecessors

At $k=1$ a loss requires $u+z=2$ or 4. Indeed larger separations cannot lose by (4), and the gap 3 is excluded. The cases $(u,z)=(2,2),(4,0)$ have successive displacements $w-C$ given by $-1,9$ and $-3,-2,7$ respectively. The uninspected interior states of these short returns lag their clocks by at most two.

Suppose a first inspected loss with $u=2,z=0$ occurs. Then $C/10$ is even since the gap 2 requires odd $t/2$ modulo the parity rule for $A$. Write $L=100\lfloor C/100\rfloor$. Thus $C-L=20,40,60$ or $80$. The clocks $C-6,C-4$ are available by the starting-clock condition.

Neither predecessor is an uninspected input of a priority passage. The boundary of such an earlier completed passage must be at most $L$. One ending by $L+12$ is too early. One ending at $L+32$ would skip the purported loss at $L+18$, and would end before both predecessors in the three other cases. Consequently the predecessors are both at least $L$ by the checkpoint or short-return bounds.

Inside $[L,L+100)$ a predecessor $w=C+x$ at $C-u$ satisfies
$$
 F(C+x)-C-s(C)=w'-C+7-u .
$$
The left side is $2x$ on $0\le x<10$ and $2x+9$ on $-10\le x<0$. It is at most $-4$ farther left in the block, and at least 11 farther right. Thus at $C-4$ the required right side 3 forces $x=-3$, and at $C-6$ the next required right side $-2$ is impossible.

Take the last of the two predecessors outside the block. It is at least $L+100$ and is an inspected checkpoint. Its highest differing position is at least two, and its next state is below its boundary $C'\ge L+100$. That next state is at most the predecessor clock plus 4 by the preceding calculation. Thus the nonpriority alternative is excluded, whereas a priority passage would skip the alleged loss. This contradiction excludes the last short case. Advancing from checkpoint to checkpoint proves the theorem. $\square$
