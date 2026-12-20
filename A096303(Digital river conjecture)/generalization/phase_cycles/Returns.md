# Single-digit crossings in nonzero doubling cycles

Write $D=b-1$ and $F(x)=x+s_b(x)$ for $x\ge0$. For the local comparison
$$
 w_{i+1}=F(w_i)+c-s_b(i) \tag{1}
$$
put $g_i=w_i-i+c-1$. Then $g_{i+1}\equiv 2g_i\pmod D$. The two cases $c=1$ and $c=0$ have different critical displacements even when the residue cycle is the same.

## 1. A reflection identity in all bases $b=3m+1$

Here $m=(b-1)/3$ need not be odd. In this section take $c=1$ and assume $w_i-i$ is congruent to $m$ or $2m$ modulo $D$. A checkpoint is an input with $w_i\ge i$.

Suppose at a checkpoint the highest differing digit of $w_i$ and $i$ has position 1, with units at position 0. Write
$$
 i=C-u,\qquad w_i=C+z,\qquad C=bQ,\qquad b\nmid Q,
$$
where $1\le u\le b$, $z\ge0$, and the digits above position 1 agree. Put $g=u+z$. If the checkpoint is lost in one update, then necessarily
$$
 g=m,\qquad 1\le u\le m,\qquad z=m-u. \tag{2}
$$
Indeed for $g\ge b$ the carry formula gives
$i+1-w_{i+1}=D-1-g-s_b(z)-s_b(u-1)<0$. For $g<b$ the next gap is $2g-D$ by direct calculation, and the only allowed positive gap less than $D/2$ is $m$.

**Reflection lemma.** If (2) holds and $Q\ge\lceil u/2\rceil$, the next checkpoint occurs no later than clock $C+u$. All intervening states are nonnegative. In particular this gives a return within $2m$ updates independent of the number of digits in $Q$.

Define
$$
 a_r=\lfloor(3r-1)/2\rfloor,\qquad
 a_0=-1,\quad a_{2l}=3l-1,\quad a_{2l+1}=3l+1 .
$$
The lag $t-w_t$ before the next checkpoint is bounded above, at $t=C-u+j$, by
$$
 m a_{\min(j,2u-j)}\qquad(0\le j\le2u).
$$
The last term is $-m$. If the last base-$b$ digit of $Q$ is at least $\lceil u/2\rceil$, this is an equality at every clock up to and including $C+u$. The lag first increases and then reads the same list in reverse.

**Proof.** For a nonnegative integer $x<C+b$, write $x=C-\ell b+r$ with $0\le r<b$. Here $0\le\ell\le Q$. Use the auxiliary weight
$$
 \sigma(x)=s_b(C)-\ell+r .
$$
Since $s_b(Q)\le s_b(Q-\ell)+s_b(\ell)\le s_b(Q-\ell)+\ell$, one has $s_b(x)\ge\sigma(x)$. Equality holds if $\ell$ is no larger than the units digit of $Q$. Also $x+\sigma(x)$ is nondecreasing on each residue class modulo $D$. When $D$ is added, the increase in this function is either $D$ or $2D$.

The identity $s_b(t)=\sigma(t)$ holds on $C-u\le t\le C+u$ since $b\nmid Q$. Replace the state digit sum in (1) by $\sigma$. At clock $t$ take a proposed input $x=t-ma_r$, so
$$
 \ell=\left\lceil\frac{C-t+ma_r}{b}\right\rceil .
$$
The output lag divided by $m$ is
$$
 2a_r+3\mathbf1_{t<C}-3\ell. \tag{3}
$$
The following four substitutions use only $u\le m$.

| Clock | Index | $C-t+ma_r$ | $\ell$ | (3) |
|---|---|---|---|---|
| $C-u+r$, $0\le r<u$ | $r=2l$ | $lb+u-m-3l$ | $l$ | $a_{r+1}$ |
| $C-u+r$, $0\le r<u$ | $r=2l+1$ | $lb+m+u-3l-1$ | $l+1$ | $a_{r+1}$ |
| $C+u-r$, $1\le r\le u$ | $r=2l$ | $lb+l-m-u$ | $l$ | $a_{r-1}$ |
| $C+u-r$, $1\le r\le u$ | $r=2l+1$ | $lb+m+l+1-u$ | $l+1$ | $a_{r-1}$ |

The proposed trajectory is nonnegative because $\ell\le\lceil u/2\rceil\le Q$. At the first input it equals the actual trajectory. At any subsequent input before recovery the actual value lies below $t<C+b$. It is at least the comparison value and congruent to it modulo $D$, since $\sigma(x)\equiv x\pmod D$. The monotonicity just proved and $s_b\ge\sigma$ give the next lower bound. At $t=C+u$ the comparison value is $C+u+m$, so recovery has occurred. The extra hypothesis on the final digit of $Q$ makes the comparison itself exact. $\square$

For example, in radix ten the loss at $i=C-3$, $w_i=C$ has exact lags
$$
 -3,\ 3,\ 6,\ 12,\ 6,\ 3,\ -3
$$
when the tens digit of $C$ is at least 2. A proof restricted to the two immediately adjacent ten-element blocks misses this return. In radix seven the only losses have $u=1,2$, so even $Q=1$ is sufficient.

## 2. A decimal obstruction at coefficient zero

Set $b=10$ and $c=0$. Restrict to the phase
$$
 w_i-i-1\equiv 6(-1)^i\pmod9 .
$$
Call $w_i\ge i+1$ a checkpoint. For highest differing position 1 write $i=C-u$ and $w_i=C+z$ as before. A loss now requires $u+z=4$ and $u$ odd, hence $u=1$ or 3. Indeed the normalized gap is $g=u+z-1$ and for $u+z\le10$ it updates to $2g-9$. Larger separations cannot lose the checkpoint. The residue condition forces $g=3$ and $i$ odd. When $u=1$ the next value is $C-2$ and the following value is $C+5$, a checkpoint.

The only remaining one-digit loss starts at
$$
 (i,w_i)=(C-3,C+1).
$$
If $C=100a+10$ with $a\ge1$, the successive displacements from $C$ are $-4,-6,-11,5+9(\nu_{10}(100a)-2)$. Indeed the third value is $100a-1$, so the extra high digits in its sum force recovery at $C+1$.

Suppose instead $C=100a+10l$ with $2\le l\le9$. For a predecessor at clock $C-u$, put
$$
 f=w_{C-u+1}-C+9-u .
$$
An input $C+z$ in the same block of length 100 must satisfy
$$
 F(C+z)-C-s(C)=f .
$$
For $-10\le z<0$ the left side is $2z+9$, and for $0\le z<10$ it is $2z$. On the remaining parts of the same block it is at most $-4$ for $z<-10$, and at least 11 for $z\ge10$. Thus, if all predecessors stay within this block, they are forced as follows.

| $u$ | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|
| $f$ | 6 | 7 | 2 | 3 | $-2$ |
| $w_{C-u}-C$ | 3 | $-1$ | 1 | $-3$ | impossible |

Consequently a path that includes clock $C-8$ and suffers this loss must have entered the 100-element block from outside during the last five steps. For $C=10$ the same table rules out entry from within $[0,100)$, and there are no nonnegative states below this block.

This is a local restriction on the possible history. It is not an exit theorem on its own. In particular, an input from above a larger carry can fall into the displayed chain.
