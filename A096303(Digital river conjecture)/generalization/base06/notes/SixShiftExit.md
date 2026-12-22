# A second coefficient-two exit in base six

Write $s=s_6$, $F(x)=x+s(x)$ and $A=\{1,4\}$ modulo 5. [SixExit](SixExit.md) gives a coefficient-two exit for the other phase set. The following version will be used inside the coefficient-three comparison in [SixHalf](SixHalf.md).

**Lemma.** Let $E=d6^k$, $1\le d\le5$. For
$$
 x'=F(x)+2-s(i),\qquad x-i+1\equiv2^i p\bmod5,\quad p\in A ,
$$
a nonnegative input $i-1\le x<E$ at $0\le i<E$ reaches at least $E$ by clock $E$ without an intervening negative input.

**Proof.** Put $w=x+1$. The extra term is now attached to the state:
$$
 w'=F(w)+1-s(i)+5\nu_6(w),\qquad w-i\equiv2^i p\bmod5 .
$$
The formula is valid for $w\ge1$. A checkpoint is $w\ge i$, necessarily strict by the phase.

While $w<E$, follow Section 2 of SixExit. At a checkpoint use the highest digit position $l$ where $w$ differs from $i$, and for $l\ge1$ use the next multiple $C$ of $6^l$ after $i$. Write $H=5l$, $i=C-u$, $w=C+z$ and $r=C-w$. Then $\nu_6(C)=l$, $C+6^l\le E$ and
$$
 r'=H-2-F(z)-s(u-1)-5\nu_6(w).
$$
There is no loss at $l=0$. At $l=1$ the case $z=0$ has the full boost 5 and cannot lose the checkpoint. For $z\ge1$ the only loss is $u=z=1$, leading to $r=1$ at $C$ and recovery at $C+1$.

While lagging before $C$, the positive displacement obeys
$$
 r'=F(r-1)-s(u-1)-5\nu_6(w).
$$
Consequently the unboosted pre-boundary bounds in SixExit apply. After $C$, at local clock $t=i-C$ with $0<r<6^l$, we have $\nu_6(w)=\nu_6(r)$ and hence
$$
 r'=F(r)-H-1+s(t). \tag{1}
$$
This is at most the unboosted right-hand rule in that note. In particular for $l\ge8$ the first nonpositive displacement is reached by $t=10$. The bounds used there also ensure $r<6^l$ by first crossing. For smaller indices the arithmetic using (1) is as follows.

| $l$ | Bound on $r_C$ | Latest $t$ with first $r\le0$ | Possible lags at that return, $(t,w-C)$ |
|---:|---:|---:|---|
|2|11|2|none|
|3|22|3|none|
|4|34|3|none|
|5|52|3|$(2,1)$|
|6|64|3|$(2,1)$|
|7|64|3|none|

The last two columns are upper allowances. Use the positive integers through the displayed bound congruent to 1 or 4 modulo 5, since $4\mid C$. For example at $l=5$ it is $r_C=34$ or 39 that permits $(2,1)$. At that lag the local state goes from 1 to 1 to 0, then to $H+1-s(4)$, a checkpoint.

For completeness take any first right-hand lag $0\le y=w-C<t\le10$ at $l\ge8$. At $y=0$ the next value is $H+1-s(t)$, a checkpoint. At $y>0$ use
$$
 y'=y+s(y-1)+2-s(t).
$$
The following paths include all the positive inputs with $y-t\equiv2^t p\bmod5$ in this range, allowing starts on a suffix of a row. Stop at a checkpoint, at zero or below zero.

| First $t$ | Local values |
|---:|---|
|2|$1,1,0$|
|4|$3,3,2,4,7,7,6,8,6,11,15$|
|5|$2,0$|
|6|$5,10$|
|7|$5,9$|
|8|$2,2,1,-2$|
|8|$4,6,9,9,8,10,13,13,12,14,12,17,21$|
|9|$1,-1$|
|10|$4,4,3,5,8,8,7,4,2,2,1,-2$|

An output $-1$ or $-2$ has $r\le2$ at $t\le21$, so (1) gives a checkpoint on the next step for $H\ge40$. All repairs take place within the adjacent blocks and maintain $w\ge1$. To check the few suffix starts explicitly, the allowed positive values at clocks $2,\ldots,10$ are respectively $\{1\},\{1\},\{3\},\{2,3\},\{2,5\},\{4,5\},\{2,4,7\},\{1,2,6,7\},\{1,4,6,9\}$.

Continue from checkpoint to checkpoint. If $w=E$ is attained early, the original value $x=E-1$ may still need one more step. The costs at clocks $i<E$ are at most $s(E-1)$, so that step reaches $E$. If no earlier crossing occurs, the checkpoint at $i=E-1$ already has $w\ge E$. This proves the assertion. $\square$
