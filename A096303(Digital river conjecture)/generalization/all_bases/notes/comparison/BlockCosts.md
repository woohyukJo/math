# A crossing cost for a complete digit of time

**Status.** Hand argument plus a rational certificate. The test uses the same block rule on all stable nonzero phases. It supplies a margin for the weighted upper calculation in [ShortBand](ShortBand.md).

Let $D=b-1$, $s=s_b$, $F(x)=x+s(x)$ and $m$ the odd part of $D$. For the exact comparison
$$
                 x(t+1)=F(x(t))+a-s(t)
$$
require $x(t)-t+a-1$ to be a nonzero stable residue modulo $D$, i.e. nonzero and divisible by $D/m$. Stop on a negative output.

**Theorem.** For $11\le b\le16$, $a\le2$, on $0\le t\le P=b^h$, no nonnegative portion from $o(P)$ at an arbitrary clock can attain $bP-o(P)$ along unbounded orders. Thus the exact speed-$b$ line coefficient on every nonzero orbit is at least three in this range.

This improves [UniformSpeedGap](UniformSpeedGap.md) in the coefficient in the stated range for equality. We retain an entire digit of the exact comparison on each edge of a minimum cost problem. An edge may start a new phase, but the phases within the digit must follow the given doubling rule.

## 1. The minimum cost

Put $r=5b/(5b+7)$, $L=\sum_{i=0}^D r^i$. For $x\ge0$ and any **integer** $u$ with $x+1-u$ a nonzero stable residue, allow an edge from $x$ to every integer $y>x$ reached or exceeded within the following block, with cost $r^u$:
$$
       z_0=x,\qquad z_{i+1}=F(z_i)+2-u-i,\qquad 0\le i<b.           \tag{1}
$$
Stop at a negative output. Use $C(0)=0$ and let $C(y)$ be the minimum cost from zero. This cost is nondecreasing by truncating a path at its first passage. In fact from every $x$ some $-3D\le u\le-2D$ is allowed, and every step then advances by at least $D$. Consequently
$$
         C(x+d)-C(x)\le r^{-3D}(1+d/(bD))\qquad(d\ge0).             \tag{2}
$$
For a fixed $y$ this also makes the minimum a finite problem. Very negative $u$ cost more than an available path and very positive $u$ do not give a forward edge before $y$.

A clock block starting at $bt$ in the original comparison is (1) with $u=s(t)+2-a$. The phase is correct since $bt\equiv s(t)\bmod D$. Its possible positive cost increase up to its peak is at most $r^{s(t)}$, also if the path ends partway through the block. All such blocks through clock $P$ have total available cost at most $L^{h-1}$. At the beginning one may omit a partial block, since at most $b$ steps from $o(P)$ still give $o(P)$.

For use near endpoints, we have $C(y+1)-C(y)\ll_b r^{s(y)}$. Choose $u$ in the interval $[s(y)-D,s(y)-1]$ with the required phase, so even the first step goes forward. Thus moving either endpoint by $o(P)$ costs $o(L^{h-1})$ by a cover with two aligned intervals of a power length. It suffices to bound $C(b^{h+1}-1)/L^{h-1}$ strictly above one.

## 2. Joining adjacent cells

Write $B_k=C(b^k-1)$ and set
$$
        H_k=b(Dk+2+b(k+4)),\qquad E_k=C(H_k),\qquad k\ge4 .
$$
We claim
$$
                       B_{k+1}\ge L B_k-(L-1)E_k .                 \tag{3}
$$
In fact take $N=j b^k$, $1\le j\le D$. Inducting on $0\le t<b^k$ gives
$$
              C(N+t)\ge C(N-1)+r^j(C(t)-E_k).
$$
The claim for $t\le H_k$ follows by monotonicity. For larger $t$, take the last edge, from $x<N+t$, and follow (1) until its first crossing of $N+t$. If $x\ge N$ and the block stays at least $N$ until this crossing, remove $N$ and use $u-j$ in (1). Its phase is allowed since $N\equiv j\bmod D$. The edge in local coordinates costs $r^{-j}$ times the original charge, so the induction hypothesis suffices.

In every other case there is an input below $N$ and the remaining advance exceeds $H_k$. Until the first crossing every digit sum is at most $j+Dk$, so, with $n=j-u$, each gain is at most $Dk+2+n$. Hence $n>b(k+4)$. Both $t$ and $(N-1-x)_+$ are at most $b(Dk+2+n)$. By (2) the entire desired difference is paid by this one edge if
$$
                   r^{-n}\ge 2r^{-4D}(1+k+(2+n)/D).               \tag{4}
$$
This holds at $k=4,n=8b$ as checked by the certificate. On increasing $n$ by one the left side grows by factor $1+7/(5b)$, larger than the right side's factor. At the lower endpoints $n=b(k+4)$ the left side grows by factor $r^{-b}>18/5$ on increasing $k$ by one, whereas the right side's factor is at most two. This proves (4) and the induction. Summing the cell increments gives (3).

## 3. The integer certificate

The [checker](verify_block_costs.py) computes the minimum through $b^4-1$. In calculating it, $u>4D+2$ cannot give a positive jump while below that limit. We may also omit $u<-6b$. Indeed (2) supplies a cheaper advance of length at most $b(4D+2-u)$, since
$$
                r^{-6b}>(1+(4D+2+6b)/D)\,r^{-3D}
$$
and the left side increases faster when $-u$ increases. These integer edges include every local prefix parameter needed for the minimum, including negative ones.

The checker uses a common integer denominator for all edge costs. For one $x$ it tests $u$ in decreasing order. Only newly covered endpoints can improve a cost at this origin, since the new edge costs more than earlier ones. The tentative costs are nondecreasing from the start, so the improved part forms a final interval among the newly covered endpoints. All predecessors are smaller and have final cost when processed.

The values $H_k$ through $k=12$ fit below $b^4$. For $k\ge13$ use $E_k\le r^{-3D}(3k+8)$ by (2). Summing (3) after normalization gives, for $h\ge3$,
$$
 \frac{B_{h+1}}{L^{h-1}}
 \ \ge\ \frac{B_4}{L^2}
       -\sum_{k=4}^{12}\frac{(L-1)E_k}{L^{k-1}}
       -\frac{r^{-3D}}{L^{11}}\left(47+\frac3{L-1}\right)
 \ >\frac{23}{20}.
$$
The last inequality holds in the six rational tests, with minimum greater than $1.1545$. This proves the theorem. $\square$
