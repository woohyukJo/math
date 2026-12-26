# Growth of a surviving comparison at powers of the base

Use $b\ge3$, $D=b-1$, $q\mid b$, $s=s_b$, $F(x)=x+s(x)$ and $L_n=b^n/q$. Let $m$ be the odd part of $D$. We study a nonnegative infinite path with coefficient $a$,
$$
 x_{i+1}\le F(x_i)+a-s(qi),\qquad
 x_i-qi+a-q\equiv 2^i p_0\pmod m . \tag{1}
$$
It may begin at any finite index $i_0$ and has no restarts. Write $t=qi$ for its clock and $X_n=x_{L_n}$ when present. Assume $p_0$ belongs to a phase set $\mathcal P$ invariant under multiplication by $2^{L_s}$ for some fixed depth $s$. We use the function $E_{*}(r)=(r+1)^{3/4}(\log(r+2))^{1/4}$ of [NearLinear](NearLinear.md).

**Theorem.**

1. Without the congruence or any additional hypothesis, the maximum through clock $t$ is $t^{1+o(1)}$.
2. Suppose the bounded test of [FiniteBounds](../common/FiniteBounds.md) succeeds for coefficients through $a-1$ on $\mathcal P$. Then
   $$
   \lim_{n\to\infty}\frac{X_n}{b^n}\in\{0\}\cup\{b^j:j\in\mathbb Z\}. \tag{2}
   $$
   If the limit is $b^j$, then for all large $n$
   $$
   -O(n^{2+o(1)})\ \le X_n-b^{n+j}\le O(n).
   $$
3. Under the same bounded-test hypothesis the path satisfies, for every sufficiently large clock $t$,
   $$
   t\exp\!\big(-O(E_{*}(\log\log t))\big)\le x_i\le O(t).
   \tag{3}
   $$
   In particular even the zero-limit possibility in (2) requires $x_i\ge t/(\log t)^{o(1)}$.

The constants in the upper estimates may depend on the path's initial state. These are statements about the auxiliary clock. They do not count the meeting classes directly.

## 1. Running maximum

Let $M_t$ be the largest state up to the given clock, enlarged to at least 2. Since $s(x)\le D(1+\log_b M_t)$ on this range, summing the upper increments gives
$$
 M_t\le M_{qi_0}+t\big(D(1+\log_b M_t)+|a|\big).
$$
This implies $M_t=O(t\log(2t))$. For the lower estimate at $t=b^n$, take $r=n-O(E_{*}(n))$ with $N_r\le n$ in Section 2 of NearLinear. A path which has stayed strictly below $b^r$ throughout the last $L_{t_r}$ steps would have terminated. This terminal segment is available for large $n$ since $N_r-t_r\to\infty$. Thus $M_{b^n}\ge b^{n-O(E_{*}(n))}$. Monotonicity between powers proves part 1.

## 2. Quantization of the limit

From now on assume the stated bounded test. On the interval $b^n\le t<b^{n+1}$, translate the clock by $b^n$. Since $s(b^n+u)=1+s(u)$ for $0\le u<Db^n$, the coefficient becomes $a-1$ and the phase stays in $\mathcal P$. Hence the linear alternative in NearLinear gives
$$
 X_{n+1}\le b X_n+O(n^{2+o(1)}). \tag{4}
$$
Here and below, when the floor is small one can replace it by a fixed larger floor and enlarge the constant. The logarithms of the states are $O(n)$ by part 1.

After division by $b^{n+1}$ the positive increments are summable. Thus $X_n/b^n$ converges to some $\xi\ge0$, and summing the remaining positive increments gives
$$
 X_n\ge \xi b^n-O(n^{2+o(1)}).
$$

The pivot argument yielding the linear bound gives another useful consequence. If $P$ is a power of $b$ with $\log P=O(n)$ and $X_n\le P-n^3$, then
$$
 x_i\le P+O(n)\qquad (b^n\le qi\le b^{n+1}). \tag{5}
$$
Indeed on the translated clock the excess over $P$ has upper coefficient $a$ and fresh entries of size $O(n)$. The gap delays all entries beyond the near-linear threshold $n^{1+o(1)}$, since each gain up to the crossing is $O(n)$. Apply the late bound.

If $b^j<\xi<b^{j+1}$, take $P=b^{n+j+1}$. For large $n$ the hypothesis of (5) holds. At $b^{n+1}$ it gives $\xi\le b^j$, a contradiction. If $\xi=b^j$ use (5) at the preceding power with pivot $b^{n+j}$. The input is asymptotic to $b^{n+j-1}$, so this proves the remaining upper error in part 2. The same interval bounds also give $x_i=O(t)$ throughout, directly from (4)'s peak estimate.

## 3. A fixed height that cannot be crossed permanently

The next observation improves a lower bound for a maximum to a pointwise estimate. Choose a sufficiently large constant $C$. We claim that if $h$ is large,
$$
 n-h\ge C E_{*}(\log(h+2)),\qquad
 X_n\le P-h^3,\qquad P=b^h, \tag{6}
$$
then no infinite continuation of (1) is possible. The argument keeps $P$ fixed while the clock goes through successive powers.

Under (6), the proof of (5) with the gap $h^3$ gives $x\le P+C_0 h$ on the entire interval from $b^n$ to $b^{n+1}$. The constant $C_0$ is independent of $n,h$: after translation the crossing size is $O(h)$ and so is the linear peak for late entries. We will restore $X_{n+1}\le P-h^3$.

Set $y=P-1-x$, $W=b^{n+1}$ and write the clock as $W-qu$. On the final segment $0<qu<W$ the upper comparison on $x$ gives
$$
 y'\ge
 \begin{cases}
 F(y)+A-\rho(u-1),&y\ge0,\\
 y+D h-1-s(-1-y)+A-\rho(u-1),&y<0 ,
 \end{cases}
 \qquad A=D(n+1-h)+1-q-a,\quad \rho(i)=s(qi).
 \tag{7}
$$
In the negative case use $x=P+(-1-y)$ and $s(x)=1+s(-1-y)$ since $-1-y\le C_0h<P$. The clock cost is $D(n+1)-(q-1)-\rho(u-1)$ on both signs.

Take $l=\lceil\log_b(2h^3)\rceil$, $B=b^l$, with the crossing parameters $t_l,A_l$ from Section 1 of NearLinear. Increasing $C$ in (6) ensures
$$
 A\ge A_l,\qquad
 A\ge D(t_l-l)+D\lceil\log_b(Dt_l+1)\rceil+2 . \tag{8}
$$
Both requirements are $O(E_{*}(\log(h+2)))$. We use the final $b^{t_l}/q$ steps, together with a fixed number of earlier steps. This is a polynomial number in $h$, whereas the available interval has length at least $b^h$ in clock units. Throughout this segment $\rho(u-1)=O(\log h)$.

If an old negative state is present just before these final steps, (7) gives a gain of at least $Dh/2$ per step while negative, since $y\ge-1-C_0h$. Allow $\lceil 4(C_0+1)/D\rceil+2$ preceding steps for this. New negative entries by (7) have magnitude $O(\log h)$. For such entries
$$
 y+Dh-1-s(-1-y)\ge0.
$$
Consequently in the final word the clipped coordinate $z=\max(0,y)$ satisfies
$$
 z'\ge F(z)+A-\rho(u-1).
$$
The crossing lemma forces $z\ge B$, hence $y\ge B$, at some point in the word.

To check retention to the end put $Z=\max(0,Dt_l-A)$. A step from $y\ge B$ gives $y'\ge B-Z$. If $y=B-d$ with $1\le d\le Z$, then $s(y)=Dl-s(d-1)\ge Z$ by (8), so $F(y)\ge B$. This again gives $y'\ge B-Z$. Thus the endpoint has $y\ge B-Z\ge h^3$ for large $h$. This restores the gap in (6) at $n+1$. Iterating gives a uniform bound $P+C_0h$ on the whole tail, which is impossible since the clock costs are unbounded. This proves the claim.

## 4. Pointwise lower bound

Take $h=n-\lceil C E_{*}(\log(n+2))\rceil$. Then the first inequality in (6) holds. For an infinite path the second must fail, so $X_n>b^h-h^3$. Finally let $b^n\le t<b^{n+1}$, and use the translated comparison at coefficient $a-1$ starting at this particular input. Its uniform linear bound gives $X_{n+1}\le C_1(x_i+1)$. Applying the lower bound at $n+1$ proves (3). $\square$

In particular the result applies at the first coefficient in the exponential alternative of GrowthGap. The only bounded test used is at the preceding coefficient. [GrowthEquivalence](GrowthEquivalence.md) now supplies an infinite path at the first coefficient, without asserting that every value in (2) occurs.
