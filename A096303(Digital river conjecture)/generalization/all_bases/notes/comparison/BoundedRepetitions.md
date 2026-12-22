# A bounded number of repeated rows in every base

Let $b\ge2$, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$. Fix a positive integer $q$, an integer $c$ and $A>0$. Take
$$
 P=b^h,\qquad B=qP,\qquad d=B-Dh-c,\qquad X_{n+1}=F(X_n)+d.
$$
We let $h$ tend to infinity. Suppose $0\le X_0\le B+O(h)$. No restriction on the initial phase or on divisibility of $q$ into $b$ is made.

**Theorem.** There is a constant $C$ independent of $h$ such that throughout $0\le n\le AP$,
$$
 -CP\le X_n-nB\le B+o(P). \tag{1}
$$
The upper bound may be replaced by $O(h)$ if $X_0=O(h)$. In the signed rows of [RowSpeed](RowSpeed.md), there are at most $C$ repetitions and at most one skip on the indicated interval, increasing $C$ if necessary.

**Proof.** As in RowSpeed set $z_n=(n+1)B-1-X_n$. At $z_n\ge0$ we have
$$
 s(X_n)+s(z_n)\ge Dh+s(q(n+1)-1)\ge Dh+s(q(n+1))-1,
$$
and hence $z_{n+1}\le F(z_n)+c+1-s(q(n+1))$. At $z_n<0$ we have $z_{n+1}\le Dh+|c|$. Equation (2) of [LinearComparison](LinearComparison.md), with initial and restart bound $B+Dh+|c|$, gives $z_n=O(P)$ from above. This proves the lower bound in (1).

For clarity, at a nonnegative $y_n=X_n-nB$,
$$
 y_{n+1}\le F(y_n)+Dk-c-s(b^{h+k}-1-qn)
$$
with any fixed $k$ such that $b^k>qA+1$. Any entry from below has size $O(h)$ since $X_n=O(P^2)$ by first crossing with a sufficiently large constant. Apply [AnyStride](AnyStride.md) to the decreasing arguments of the costs to obtain the upper bounds.

Start at $i_0=\lfloor X_0/B\rfloor$, and write $X_n=i_n B+y$ in the range $-B\le y<B$. Tentatively advance one row. Repeat the old row if the resulting coordinate is below $-B$, and skip a row if it is at least $B$. Either correction leaves a coordinate of magnitude $O(h)$. After an adjustment or a sign change, any nonnegative portion starts at most at $O(h)$. The reverse estimate just used applies to it with advancing row index $i_n$ in place of $n$ and $k$ enlarged since $i_n\le 2AP+1$. It cannot skip a row. Thus only the first nonnegative portion can skip.

If there are $r$ repetitions and $u$ skips then $i_n=i_0+n-r+u$, so (1) and $|y|\le B$ give the uniform bound for $r$. $\square$

### Spacing for divisors of the radix

When $q\mid b$, a negative portion has the simpler coordinate $v=-1-y$ with update
$$
 v'=F(v)+c-q+1-s(q(i_n-1)).
$$
Every new entry after a sign change or a repetition has size $O(h)$. Thus reaching $B$ on such a portion requires at least $\eta P$ steps for some fixed $\eta>0$ by (2) of LinearComparison. In particular, each two consecutive repetitions are separated by at least $\eta P$ steps.

### What the bound controls

These statements allow a finite set of possible time corrections in each fixed-length comparison of this type. They say nothing about which correction a given trajectory takes, or the diameter of the positions with a fixed correction. In particular they do not imply finiteness of the number of meeting classes in an arbitrary base.
