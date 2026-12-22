# Explicit comparison constants for sparse clocks

Fix $b\ge2$, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$. This note supplies elementary constants for [the counting argument](SparseClocks.md). It uses the pivot and checkpoint ideas of [CriticalSpeed](../comparison/CriticalSpeed.md) and [AnyStride](../comparison/AnyStride.md) for stride one. No phase restriction is required.

## 1. A ceiling in both clock directions

Set $A=27D$. Let the clock arguments form a finite sequence of consecutive nonnegative integers in increasing or decreasing order. At each step allow a restart in $[0,H]$ or the update
$$
 x'\le F(x)-A-s(t).
$$
A negative output ends that portion. For every integer $H\ge1$, starting in $[0,H]$, every nonnegative value is at most $3bH$.

Use strong induction on $H$. If $H\le b^{27}$ then every $x\le H$ satisfies $s(x)\le27D$, including the power itself. The interval is invariant. Otherwise put
$$
 k=\lceil\log_b(2H)\rceil,\quad M=b^k,\quad J=Dk+1,\quad
 V=3bJ,\quad r=\lceil\log_b(V+2)\rceil,\quad L=b^{2r}.
$$
Here $k\ge28$, $J<H$ and
$$
 V+LD(k+1)\le20 b^7 k^3 < b^{k-1}/2 < H.
$$
Indeed $V+2\le4b^2 k$ and $L\le16b^6 k^2$. The strict exponential comparison follows at $b=2,k=28$ and persists by increasing $b$ or $k$.

Divide the arguments into blocks $t=qL+u$, $0\le u<L$. In a block with $q\ge1$, the nonnegative excess $v=x-M$ has
$$
 v'\le F(v)+1-A-s(q)-s(u)\le F(v)-A-s(u)
$$
by subadditivity. Any crossing from below injects at most $Dk$ into the excess. Induction at floor $J$ therefore bounds the excess by $V$ on a block or partial block entered with excess at most $J$ or none.

For $L-V-1\le u<L$ the cost is at least $Dr$ by complementation, and every nonnegative excess up to $V$ has digit sum at most $Dr$. A continuing excess decreases by at least one on each of these $V+1$ steps. Any fresh crossing has excess below $J$.

* On an increasing clock, block zero cannot reach $M$ from a start up to $H$ because $H+LDk<M$. Every later block ends with excess at most $J$ or none when its last argument is used. If the initial entry is partway through the last $V+1$ steps, it starts below $M$.
* On a decreasing clock, the first partial or full block with positive prefix starts from below $M$. Subsequent positive-prefix blocks may start with excess up to $V$. Their first $V+1$ steps keep it at most $V$ and return it to at most $J$ or below the pivot. Induction then applies on the remainder. A partial final block may stop during either part.

Block zero on a decreasing clock contributes at most $L$ steps after the positive-prefix blocks. Starting at most at $M+V$, this gives the bound $M+V+LD(k+1)<M+H<b^{k+1}$ by first crossing, since the digit sum below $b^{k+1}$ is at most $D(k+1)$. All bounds are at most $3bH$.

## 2. A tighter ceiling

At coefficient $-a=-30D$ the peak from $H$ is at most $3H/2$ in either direction. For $H\le b^{27}$ the old floor is invariant. Otherwise let $k=\lceil\log_b H\rceil$ and round $H$ up to a multiple $P$ of $b^{k-3}$. Then $P\le b^k$, $s(P)\le3D$ and $P\le5H/4$. The excess over $P$ has coefficient at most $-27D$, by subadditivity, and fresh entries are at most $Dk$. Section 1 bounds it by $3bDk\le H/4$. The last inequality follows from $H>b^{k-1}$ and $k\ge28$.

## 3. A forced first crossing

Consider the exact comparison
$$
 w_{t+1}=F(w_t)+a-s(t),\qquad a=30D,\qquad 0\le w_0<P=b^h .
$$
For large $h$ this reaches $P$ by clock $bP$, without an earlier negative state.

Call $w_t\ge t$ a checkpoint. Equality preserves a checkpoint. If $w_t>t$, choose the highest digit at which they differ, at position $k$ counting from zero. Let $B$ be the next multiple of $b^k$ after $t$. Write $t=B-u$, $w_t=B+z$. Then $1\le u\le b^k$, $s(w_t)=s(B)+s(z)$ and $s(t)=s(B)-1+Dk-s(u-1)$. In particular $B\le w_t$. For $K=Dk$,
$$
 B-1-w_{t+1}=K-a-2-F(z)-s(u-1).
$$
Losing the checkpoint requires this deficit to be at least $u-1$, so $k\ge30$ and $u\le K$.

Until the clock reaches $B$, the continuing nonnegative deficit $v=B-1-w$ has the exact update
$$
 v'=F(v)-a-s(B-1-t).
$$
Section 2 bounds it by $3K/2$. This validates the digit formula by first crossing, since
$$
 2Dk\le b^{\lfloor k/4\rfloor}\qquad(k\ge30).
$$
For this inequality the minimum of $b^{\lfloor k/4\rfloor}/(b-1)$ is attained at $b=2$. Check $30\le k\le33$ and increase $k$ by four. In particular the deficit remains below $B-1$ and its digit sum is at most $K/4$. An earlier return to or above $B$ restores a checkpoint.

At clock $B+j$, $j=0,1$, a remaining nonnegative deficit satisfies
$$
 v'=F(v)-K+1-a+s(j).
$$
The first update gives at most $3K/4+1-a$ and, if needed, the second at most $3-2a<0$. If the position has reached $B$ but still trails the clock by one or two, the next update restores the checkpoint since $s(B)\le s(B+u)\le s(B)+2$ for $0\le u\le2$ and $a\ge30$.

Thus every loss is repaired and, before the first hit, any lag is at most $3Dh/2+3$ since $B\le w_t<P$ at the checkpoint initiating the loss. A path not reaching $P$ through clock $bP$ would therefore have final value at least $bP-3Dh/2-3>P$, a contradiction.
