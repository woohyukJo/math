# Three pairs in the decimal unit cycle

> **Historical note.** These three pairings give an explicit one-step difference. [DecimalMeeting](../../base10/notes/DecimalMeeting.md) joins all six unit phases.

Let $s=s_{10}$, $F(x)=x+s(x)$ and $T_e=F+e$ with $e$ a fixed nonnegative integer. A permitted start is a nonnegative integer with $x+e>0$. As before write $x\sim_e y$ for intersection of forward orbits with independent iteration counts. Let $R_{10}(e)$ denote the total number of meeting classes.

**Theorem.** We have
$$
 3\le R_{10}(e)\le5 .
$$
More precisely, on each of an unbounded sequence of initial ranges the starts with $3\nmid x+e$ meet one of $X+1,X+4,X+7$ for a suitable $X$ with $9\mid X+e$. With this same choice,
$$
 X+1\sim_e X+2,\qquad X+4\sim_e X+8,\qquad X+7\sim_e X+5 .
$$
In each displayed pair the left start uses exactly one more iteration to reach the meeting point.

The other two classes are known: the [zero cycle](../../zero_cycle/notes/AlignedZero.md) and the [cycle of 3 and 6](../../base10/notes/DecimalThree.md). The remaining question is whether the three representatives in the unit cycle meet. This note uses the six-representative reduction in [DecimalUnits](DecimalUnits.md) and a second clock with rows of width twice a power of ten, following the approach of [the base-four proof](../../base04/papers/BaseFour.tex).

## 1. A local meeting with one extra iteration

Take $h=k_j$ from [UnitSigned](UnitSigned.md), $j\ge3$, sufficiently large. Put
$$
 k=h-1,\quad P=10^k,\quad B=2P,\quad K=9k+1=9h-8,\quad
 d=B-K-2,\quad M=3P/2 .
$$
In this section the local map is $T_d$. For each $r\in\mathcal U=\{1,2,4,5,7,8\}$ modulo 9 take any $0\le x_r\le9k+o(k)$ with $x_r+d\equiv r$. With $A_1=\{1,4,7\}$ and $A_2=\{2,5,8\}$ we prove
$$
 T_d^{M+1}(x_r)=T_d^M(x_{2r})\qquad(r\in A_1). \tag{1}
$$
Indices here are residues modulo 9, and every meeting takes place below $10P^2$.

Use $Z=qB+y$, and let $\rho(q)=s(2q)$. For $0\le y<B$ one has $s(qB+y)=\rho(q)+s(y)$, since the units digit of $2q$ is even and the upper digit of $y$ in units of $P$ is at most one. For $-B\le y<0$, $q\ge1$, use $s(B-1-w)=K-s(w)$ with $w=-1-y$. A tentative advance of row $q$ by one therefore gives
$$
 y'=\begin{cases}
 F(y)+\rho(q)-K-2,&y\ge0,\\
 y+\rho(q-1)-s(-1-y)-2,&y<0 .
 \end{cases} \tag{2}
$$
The phase $\chi=2^{-q}(Z+d)\bmod9$ is preserved by this advance. On the negative side, $w$ uses step $i=q-1$ and
$$
 w'=F(w)+2-\rho(i),\qquad
 2^{-i}(w-2i)\equiv-2\chi\pmod9 .
$$
Indeed $Z+d\equiv 2q+y-1$. If $w'\ge B$ then
$(q+1)B-1-w'=qB-1-(w'-B)$, so we repeat the row with a small new negative value and double $\chi$. Multiplication by $-2$ preserves the residue modulo 3, whereas doubling interchanges $A_1,A_2$.

All positive portions have polynomial size in $k$. To see this use $\rho(q)=9k+8-\rho(5P-1-q)$, so the positive rule is the reverse comparison with coefficient 5 on the even clock. Each fresh positive entry has size at most $9k+6$ by (2), and the original starts fit under $10k$ for large $k$. Thus $R_5(10k)$ of [StrideExit](../../base10/notes/StrideExit.md) suffices. This excludes all skips. Each fresh negative entry has $w\le K+1$ and after a repeated row $w\le K+2$. These bounds justify the asserted ranges up to any first possible violation.

If $r\in A_1$, the first negative entry is at $i=0$ or 1. A first output still nonnegative is $o(k)$ by (2), so in the latter case the entering value of $w$ is $K-o(k)$. Hence this is a checkpoint $w\ge2i$ in phase set $A_1$. StrideExit forces an upper exit through $B$ at even clock at most $B$, without an earlier negative value of $w$. The row consequently repeats by row $P$. The new phase lies in $A_2$.

For $r\in A_2$ from the outset, and for all paths after this repetition, [StrideForward](../../base10/notes/StrideForward.md) gives a polynomial bound for $w$ on all negative portions. No further row repetition occurs. In particular, by row $M-U(K)>P$ the two paths in (1) have the same assigned phase $2r$. Their actual counts differ by one.

At $q=M-t$, $1\le t\le U(K)$, we have
$$
 \rho(q)=K-\rho(t-1),\qquad \rho(q-1)=K-\rho(t)
$$
by complementing below $3P$. Thus (2) is precisely the signed rule of [StrideSeed](StrideSeed.md) with $\epsilon=1$ and phase $2^t(y-2t+2)=\chi$ modulo 9, using $6\mid M$ and $2M\equiv3\bmod9$. The input magnitude is at most $W(K)$ by the polynomial bounds. Since $K=9h-8$, [StrideSigned](StrideSigned.md) gives agreement at row $M$. This proves (1), and the position is below $MB+B<10P^2$.

## 2. Placing the ordinary intervals

Set
$$
 D=10^h=10P,\qquad c_0=D-9h-2,\qquad
 \tau=(c_0-d)/9=(8P-8)/9.
$$
Take $L$ to be the decimal repunit with $d-e$ ones, which is positive for large $h$. Let
$$
 W=L10^\tau-1,\qquad V=10W+1,\qquad J=10V .
$$
Then $s(W)+e=c_0-1$ and $s(V)+e=c_0$. The intervals of width $D^2$ with prefixes $J-1,J,J+1$ therefore have local drifts $D-9h-c$ at $c=-6,2,1$. This is the sequence of DecimalUnits.

Consider all permitted unit-label starts up to $(J-2)D^2$. By the digit length bound $d-e+\tau+3+2h$ below this cutoff, the first overshoot at it is less than $D^2$. The interval with prefix $J-2$ has $s(J-2)+e=c_0+7$, so the overshoot at $(J-1)D^2$ is at most $D+9h+5$. This is within the entry bound of DecimalUnits. At each prefix the shifted residue of the actual point agrees with its local coordinate plus its local drift. Thus the proof there applies unchanged, with
$$
 X=(J+1)D^2 .
$$
Every unit-label start on this range meets one of the six artificial starts $X+j$, $j\in\mathcal U$. We have $X+e\equiv0\bmod9$.

## 3. The carry and the pairing

Continue the six artificial starts through the 89 consecutive intervals of width $D^2$ with prefixes
$$
 J+10l+b,\qquad 0\le l\le8,\quad 0\le b\le9,
$$
beginning at $(l,b)=(0,1)$. The coefficient is $2-l-b\le1$. This follows since $V$ ends in 1, and the last prefix is $100(W+1)-1$.

Each interval takes $D$ steps and returns a nonnegative coordinate at most $9h+o(h)$ when started in row zero with this bound. Indeed the positive estimate of DecimalUnits and the negative bound of [UnitForward](../../base10/notes/UnitForward.md) apply for every coefficient here, uniformly over the finite list. They exclude repetitions and skips. For the endpoint take a polynomial number of final rows exceeding the bound on the negative magnitude by a factor of $h$. In these rows $s(q-1)\ge9h-O(\log h)$. Thus an old negative portion must end, and a new negative entry of size $O(\log h)$ returns in one step. A last positive-branch output can be negative only at $c=1,y=0$ in row $D-1$. That input has shifted residue zero, excluded here. This proves the endpoint assertion.

We have reached
$$
 Y+x_{4j},\qquad Y=100(W+1)D^2=L10^{\tau+2}D^2
$$
from $X+j$, with $0\le x_{4j}\le9k+o(k)$. Indeed $s(Y)+e=d$ and $2^{89D}\equiv4\bmod9$, so $x_{4j}+d\equiv4j$. In the entire suffix of width $10^{\tau+2}D^2$ beginning at $Y$, the global map is $T_d$ on the local coordinate. Apply (1) to $r=4j$ for $j=1,4,7$. These residues are in $A_1$ and their doubles correspond exactly to $j=2,8,5$ respectively. The common positions fit inside the suffix.

This proves the three stated pairings. The six unit-label representatives therefore cover at most three classes on the initial range, and the cutoffs are unbounded. If there were four global unit-label classes, a sufficiently large cutoff would contain a representative of each. This contradiction proves the upper bound. $\square$
