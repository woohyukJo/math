# Small terminal values independent of the reset parameter

Fix $b\ge2$, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$ and an integer $c$. Time $u$ runs down by one. Consider paths which, on nonnegative inputs, satisfy
$$
 y_{u-1}=F(y_u)+c-s(u-1). \tag{1}
$$
On a negative input allow an arbitrary reset to a value at least $W$, where $W=b^l$. There is no upper bound on the reset.

**Theorem.** There are fixed positive integers $f,p$ such that for every large $l$, on the clock $b^fW,\ldots,0$ all terminal values in $[0,W/2]$ belong to a common finite list $\mathcal L(c,l)$ of size $O_{b,c}((l+1)^p)$. The list is independent of the starting value and all reset choices. The same list works for any earlier history giving a path through this final clock interval.

## 1. A last entrance

Take $f\ge2$ large enough that $A=Df-c$ is at least the recovery coefficient in [FastStride](../comparison/FastStride.md) at stride one. With $i=b^fW-u$ and $z_i=W-1-y_u$, while $0\le y_u<W$ the exact update is
$$
 z_{i+1}=F(z_i)+A-s(i). \tag{2}
$$
If the entire path stayed in that interval, recovery would give $z_{2W}\ge2W-O(\log(2+W))>W$, impossible. For a path with terminal value in $[0,W/2]$ there must therefore be a last entrance into $[0,W)$. The preceding value cannot be negative by the reset rule, so is at least $W$. Since $s(u-1)\le D(l+f)$ this entrance has $0\le z_i\le H=D(l+f)+|c|+2$. Through the end of the path (2) is exact, with $z_{b^fW}\ge W/2-1$.

## 2. A finite list

Mark the integers $i$ of digit sum at most $p_0=A+27D$, increasing $f$ first if necessary to have $p_0>0$. Record the first mark at or after the last entrance, or the final time if earlier. If the updates before this record are nonempty they lie in one open gap of the marks. In such a gap after mark $j$, $s(i)=p_0+s(i-j)$ by [SparseClocks, Section 2](SparseClocks.md). Thus (2) has coefficient $-27D$ on the translated clock. By [ExplicitCeilings, Section 1](ExplicitCeilings.md), the record has $0\le z_i\le3bH$. For large $l$ the record must occur before the final time.

For every mark below $b^fW$ and every integer in $[0,3bH]$ run (2) to the end, discarding a failure to stay in $[0,W)$. Keep the terminal values of $W-1-z$ in $[0,W/2]$. This is one possible $\mathcal L(c,l)$. There are at most $\binom{l+f+p_0}{p_0}$ marks, so $p=p_0+1$ works. The long clock in this construction may make enumeration expensive. $\square$

## 3. At an ordinary carry

For example, take the physical rule $T_e(X)=X+s(X)+e$, put $P=b^h$ and let
$$
 Y=A_0 P^2,\qquad b\nmid A_0,\qquad e+s(A_0)=P-Dh-a
$$
with fixed $a$ and with the digit length of $A_0$ at most a fixed multiple of $P$. For any fixed $r>1$ take $W$ a power of $b$ between $2h^r$ and $2b h^r$. For large $h$, all first arrivals from below $Y-P^2$ at offsets
$$
 2Dh\le X-Y\le h^r
$$
belong to $\mathcal L(-1-a,\log_b W)$. In particular their number is polynomial in $\log h$. One common $W$ and list can be used over $h\in[H,2H]$ by using $2(2H)^r$ in the lower bound for $W$, with the corresponding factor $b$ for the upper bound.

Indeed, every jump below $Y$ has size $O(P)$ by digit length, so the path visits the preceding block before its last $2b^fW$ rows.

Within the block use the coordinates $X=Y-uP+y$, $0\le y<P$. The tentative step is (1) with $c=-1-a$. A negative output repeats the row with offset $P-O(\log W)$ in the final $2b^fW$ rows. An output at least $P$ skips one row with new offset at most $Dh+O(1)$. After a skip, every subsequent ordinary nonnegative portion stays at most $Dh+o(h)$ by [AnyStride](../comparison/AnyStride.md), since the clock in (1) decreases. If a repetition intervenes it may produce a large offset again. Consider the **last** skip or repetition in the final $2b^fW$ rows, including the step entering row zero. A last skip cannot yield the specified terminal range by the same reverse estimate. A last repetition in the final $b^fW$ rows would need a decrease of order $P$ in only $b^fW$ steps of loss $O(\log W)$ each, also impossible. Hence the final $b^fW$ clocks are present with rule (1) and the theorem applies.
