# Two explicit margins for consecutive clocks in bases at least eleven

Write $b\ge11$, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$. The margins below leave room to use the same two-drift construction for **every** positive multiple of $D$ when combined with [Brackets](../rivers/Brackets.md).

## 1. An upper margin of $D$

On any finite interval of nonnegative increasing or decreasing consecutive clocks, allow restarts below or at $H\ge1$ and nonnegative portions of
$$
 x'\le F(x)-D-s(t).
$$
Then every height is at most $3bH$.

Only the start of the strong induction in [ExplicitCeilings, Section 1](../rivers/ExplicitCeilings.md) needs to change. We give the details. For $H\le b^{27}$ use the extremal values
$$
 M_0=0,\quad n_j=\lfloor(M_{j-1}+j+1)/D\rfloor,\quad
 M_j=M_{j-1}+b^{n_j}
$$
of [SparseBoundary, Section 1](../rivers/SparseBoundary.md). The first $j_0=\lceil D/2\rceil$ gives $n_{j_0}\ge1$, and subsequent exponents grow by at least one. Thus $M_{j_0+2}\ge b^3$ and $n_{j_0+3}\ge27$, since $b^3/D>27$ and $j_0+3\le D$. In particular $M_D\ge b^{27}$. The construction in [RowSpeed, Section 1](RowSpeed.md) gives $H\le Y\le(b+1)H$ with $\max_{0\le x\le Y} F(x)\le Y+D$ (take $Y=1$ for $H=1$). This is an invariant ceiling.

For $H>b^{27}$ put $k=\lceil\log_b(2H)\rceil$, $M=b^k$, $J=Dk+1$, $V=3bJ$, $r=\lceil\log_b(V+2)\rceil$, $L=b^{2r}$. As in ExplicitCeilings, $J<H$ and $V+LD(k+1)<H$. In a length-$L$ block of positive prefix $d$, the excess above $M$ has coefficient at most $1-D-s(d)\le-D$ on the suffix clock. Therefore the induction gives peak $V$ from entries through $J$, which include all new crossings. At the largest $V+1$ suffix clocks the cost is at least $Dr$ and every continuing excess up to $V$ strictly decreases. This gives return to at most $J$ or below the pivot on increasing blocks. For decreasing blocks it handles an initial excess up to $V$ before applying the induction on the remainder. Partial end blocks obey the same peak bound. In block zero an increasing clock cannot reach $M$ from $H$, and on a decreasing clock a final run in this block stays below $M+V+LD(k+1)$ by first crossing. All bounds are at most $3bH$.

## 2. A lower margin of $3D$

On clocks $t=0,1,\ldots$ from any nonnegative start, suppose
$$
 y'\ge F(y)+3D-s(t).
$$
Then every state is nonnegative and $y\ge t-O_b(1+\log(2+t))$. We use the checkpoint argument of [FastStride](FastStride.md), now with absolute margins.

At a checkpoint $y\ge t$, equality causes no loss. For $y>t$ let $k$ be the highest differing place and $B$ the next multiple of $b^k$ above $t$. Write $K=Dk$, $t=B-u$, $y=B+z$. Then
$$
 B-1-y'\le K-3D-2-F(z)-s(u-1).
$$
A loss needs $B-1-y'\ge u-1$, so $k\ge4$, $u\le K$, and the deficit at the loss is below $K$. Before clock $B$ a continuing deficit $v=B-1-y$ obeys $v'\le F(v)-3D-s(B-1-t)$, hence $v\le3bK$ by Section 1. This validates complementation and positivity, since $3bDk+10b<b^k$ for $b\ge11,\ k\ge4$ (check $k=4$ and multiply by $b$).

At clock $B+j$ with $0\le j\le8b$ an input below $B$ gives
$$
 v'\le F(v)-K+1-3D+s(j).
$$
Here $s(j)\le2D$. If $K\le b^3$, then throughout the preceding deficit we could keep the original ceiling $K$ by $s(v)\le3D$. In fact the bound at the loss $K-3D-2$ was preserved. At $j=0$ this gives $v'<0$.

If $K>b^3$, then $s(v)\le K/4$ for $v\le3bK$. Indeed
$$
 D(1+\log_b(3bK))\le K/4
$$
holds at $K=b^3$ for $b\ge11$ and the ratio of the left side to $K$ decreases thereafter. The deficit decreases by at least $K/2$ whenever present, so the return to at least $B$ occurs by $j=6b+1$. After that return, while still below the clock, $s(y)\ge s(B)$ and the gain over the clock is at least $D-1$ per step. Thus a checkpoint returns by $j=8b$, since $(6b+1)/(D-1)+1\le2b-1$. The loss is $O_b(1+k)$ at clocks at least $B-K\ge b^k/2$. This proves the claim.

These explicit margins are for the auxiliary comparisons. The control step between the two coefficients is justified only under the additional hypothesis in [TwoDriftSeparation](../rivers/TwoDriftSeparation.md).
