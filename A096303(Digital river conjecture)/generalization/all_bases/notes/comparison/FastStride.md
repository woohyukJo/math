# Recovery with coefficient equal to the stride plus a logarithmic margin

Let $b\ge2$, $D=b-1$, $F(x)=x+s_b(x)$, $s=s_b$, and $q\ge1$ an integer. In [AnyStride, Section 2](AnyStride.md) the lower comparison starts at a clock below $q$. Here we make the margin explicit in order of magnitude.

**Theorem.** For a sufficiently large constant $C_b$, assume
$$
 a\ge q+C_b\log(2+q).
$$
Take $t_0\in[0,q)$, $y_0\ge0$ and integer steps
$$
 t'=t+q,\qquad y'\ge F(y)+a-s(t).
$$
Every state is nonnegative and
$$
 y\ge t-O_b\big(q+\log(2+t)\big).
$$
The constant in the error does not depend on $q$ or $a$.

## 1. A reverse bound during a loss

Put $K=Dk$ for a positive integer $k$. When $k$ is sufficiently large, for all $a\ge q$ the reverse comparison of stride $q$, coefficient $-a$ and floor $K$ stays at most at $5K/4$.

If $D\lceil\log_b(K+1)\rceil\le a$, the floor is invariant. Otherwise $q\le a=O_b(\log K)$. Round $K$ up to a multiple $P$ of $b^{l-4}$ where $l=\lceil\log_b K\rceil$, so $s(P)\le4D$ and $P\le9K/8$. The nonnegative excess over $P$ obeys an upper comparison with coefficient at most $4D$ by subadditivity, and an entry from below has height at most $Dl$. The variable-stride bound of [GrowingStride](GrowingStride.md) gives
$$
 R_{4D,q}(Dl)\le b^{O_b((1+\log\log K)^2)}=o(K)
$$
uniformly under this restriction on $q$. This proves the assertion, including the case of restarts.

## 2. Checkpoints at carries

The first step need not put the state above the clock when $t_0$ is close to $q$. We first deal with this initial delay. Choose $C_b$ large enough that
$$
 s(j)\le a-q-1\qquad (0\le j\le 100(q+1)^2).
$$
While the state lags, each such step gains at least $q+1$. Hence a checkpoint $y\ge t$ occurs within $q$ steps, with nonnegative earlier states and lag at most $q$.

At a checkpoint, equality of $y,t$ suffices to continue. Otherwise let $k$ be the highest digit where $y$ and $t$ differ, and let $B$ be the next multiple of $b^k$ strictly above $t$. Write $t=B-u,\ y=B+z$ with $1\le u\le b^k,\ z\ge0$. The digit at $k$ increases without a carry above it, so $s(y)=s(B)+s(z)$ and $s(t)=s(B)-1+Dk-s(u-1)$. For $v=B-1-y$ we obtain
$$
 v'\le K-a-2-F(z)-s(u-1),\qquad K=Dk.
$$
A loss of the checkpoint needs $v'\ge u-q$, so $u\le K+q$ and $K\ge a-q+3$. By increasing $C_b$ we may therefore use Section 1 and assume
$$
 b^k>100(K+q+1)^2 .
$$
In particular the whole argument remains near a single carry. An output still at least $B$ can lag only if the new clock exceeds $B$.

When $y<B$ and $t<B$, $v$ satisfies $v'\le F(v)-a-s(B-1-t)$. The bound $v\le 5K/4$ holds up to and including the first input with $t\ge B$ if still below $B$. This validates the complementary digits and ensures positivity since $B\ge b^k$. Any earlier return to $B$ restores the checkpoint.

At $t=B+j$ with $0\le j<2q$ and the state still below $B$ the update satisfies
$$
 v'\le F(v)-K+1-a+s(j).
$$
Since $s(j)\le a-q-1$, the first step gives $v'\le K/3-q$ for sufficiently large $K$, using $s(v)=O_b(\log(2+K))$. A second step if necessary gives $v'\le-K/2-q$. In particular we reach $y\ge B$ no later than a clock $B+j$ with $j<3q$. All these estimates allow an earlier checkpoint.

Whenever the clock is at $B+j$ and $B\le y<B+j$, write $y=B+z$. For $j\le 100(q+1)^2$ the spacing condition above gives exact digit separation and
$$
 y'-y\ge a+s(z)-s(j)\ge q+1.
$$
The remaining lag of at most $3q$ is repaired in at most $3q$ steps. This applies also if the first loss or the step crossing the clock boundary left $y\ge B$. During the entire loss the lag is $O_b(K+q)$ and the clocks are at least $B-K-q\ge b^k/2$. Return to the next checkpoint and iterate. This proves the theorem. $\square$

## 3. Scaling the clock

For $V=b^j$, $j\ge0$, replacing the clock $t$ by $Vt$ leaves the cost unchanged. Therefore a comparison at stride $q$ and coefficient at least $qV+C_b\log(2+qV)$, starting before clock $q$, gives
$$
 y\ge Vt-O_b(qV+\log(2+Vt)).
$$
We use this estimate for the rapid departure to the right of a terminating clock in [GridTimes](GridTimes.md). The multiplier being a power of the base matters in this last assertion.
