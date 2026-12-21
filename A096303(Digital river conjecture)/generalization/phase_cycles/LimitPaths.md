# Slopes and intercepts of limiting comparisons

Fix $b\ge2$, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$, a positive integer stride $q$ and an integer $a$. On the increasing clock consider the **exact** rule
$$
 x_{i+1}=F(x_i)+a-s(qi). \tag{1}
$$
For $P=b^h$, suppose the path is nonnegative through $0\le qi\le A P$ and $x_0\le C P$, for fixed $A,C>0$. Interpolate $x_i/P$ linearly at $t=qi/P$ and extend constantly on the final fraction of a step. The initial positions may vary with $h$.

**Theorem.** These functions are precompact in the uniform norm. Every limit $f$ along $h\to\infty$ is continuous and nondecreasing. At every interior point $t$ where $0<f'(t)<\infty$,
$$
 f'(t)=b^j,\qquad f(t)-b^j t\in \mathbb Z[1/b]
 \quad\text{for some }j\in\mathbb Z . \tag{2}
$$
Here $\mathbb Z[1/b]$ consists of the fractions with a power of $b$ as denominator. In particular this is a statement about the tangent line at an individual point. We do not assume that $f$ is affine on any neighborhood.

The power restriction in [ClockRates](ClockRates.md) concerns values sampled at powers under a preceding-coefficient hypothesis. Here there is no such hypothesis. In exchange, (2) concerns local slopes of continuous limits. It does not exclude zero derivatives, singular increases or changes between different lines.

## 1. Compactness and one-sided motion

By [LinearComparison](LinearComparison.md), Section 1, all $x_i$ are $O(P)$. Choose a fixed $k$ with $B=b^kP$ larger than the clocks and with $B-1-x_i\ge P$ for every state. The complementary values $y_i=B-1-x_i$ satisfy
$$
 y_{i+1}=F(y_i)-a-s(B-1-qi).
$$
Consequently (3) of LinearComparison, applied to $x$ and to $y$ over $n\ge1$ steps, gives
$$
 |x_{i+n}-x_i|\ll n\big(1+\log(2+P/n)\big).
$$
This gives equicontinuity after scaling: for points at distance $\delta$, the bound at grid points uses $n\le \delta P/q+2$, and a single grid increment is $O((1+\log P)/P)$. This suffices on the tail of the sequence, with finitely many smaller scales handled by continuity. Uniform subsequential compactness follows, for example by diagonal extraction on a countable dense set and using this uniform continuity bound.

On the complementary path the clock decreases. By [AnyStride](AnyStride.md) with floor $y_i$,
$$
 y_{i+n}\le y_i+o(P)
$$
uniformly in the starting index and $n$, since $P\le y_i=O(P)$. Thus no limit can have a decrease.

## 2. Comparing two digit prefixes

We give a local bound on the digit sums of prefixes of the two coordinates. Use the grid of squares of side $B_0=b^{-k}$, $k\ge0$. Let
$$
 I=[d B_0,(d+1)B_0],\qquad J=[e B_0,(e+1)B_0]
$$
be a clock and a state interval, with nonnegative integer indices $d,e$. Fix $0<\eta<1$. Suppose there is a closed interval $I'\subset \operatorname{int} I\cap(0,A)$ of length at least $\eta B_0$, with $f(I')$ inside the interior of $J$ and of diameter at least $\eta B_0$. Then
$$
 |s(e)-s(d)|\le C_\eta , \tag{3}
$$
where the constant may depend on $b,q,a$ but is independent of $k,d,e$ and of the particular limit.

To prove this, keep the square fixed and take the approximating paths far out in the subsequence. Put $Q=P B_0$. On the relevant grid points of $I'$ subtract $dQ$ from the clock and $eQ$ from the position. Both new coordinates $u,z$ are in $[0,Q)$, so the update there has the form
$$
 z'=F(z)+c-s(u),\qquad c=a+s(e)-s(d).
$$
The local clock still has stride $q$ with a possibly different residue. The net increase on these grid points is at least $\eta Q/2$ for all large $P$.

**Lower bound on $c$.** Choose a fixed $r$ with $b^{-r}<\eta/16$. Place a pivot $L$ at a multiple of $Q/b^r$ strictly between the initial and final values of $z$, at distance at least $\eta Q/8$ from both. Its digit sum is at most $Dr$. On the final nonnegative portion of $z-L$ the first entry has size $O(\log Q+|c|)$ by the size of a single jump. Its subsequent upper coefficient is $c+s(L)$ by subadditivity. Estimate (6) of LinearComparison at any fixed positive weight parameter $\lambda$, with $\sigma$ as there, gives
$$
 \eta Q/8\ \ll\ 1+\log Q+|c|+e^{\lambda(c+Dr)/\sigma}Q .
$$
The implicit constant is independent of $c$. Divide by $Q$ and let $P\to\infty$ with the prefixes fixed to get a lower bound on $c$.

**Upper bound on $c$.** Inside the local clock interval choose an entire aligned subinterval of length $Q/b^r$, with $r$ as above. Remove its prefix, of weight at most $Dr$. On this subinterval write the local clock as $v$ after subtraction. Replace $v$ by $b^{r+1}v$ without changing its digit sum. The new clock begins in $[0,qb^{r+1})$, has fixed stride $qb^{r+1}$ and runs up to $b Q-O_{q,r}(1)$. If $c$ exceeds $Dr$ plus the constant in the recovery lemma of Section 2 of AnyStride at this stride, then $z$ reaches at least $Q$ during the subinterval by that lemma. This is impossible. Together the two bounds prove (3).

## 3. Looking from nearby grid points

Fix an interior point $t$ with positive finite derivative $v$ and write the tangent as $L(x)=v x+c_0$. Since $f$ is nonnegative and nondecreasing, $f(t)>0$. For each large integer $n$ choose $j_n$ with
$$
 |j_n-b^n t|\le 2b,\qquad b\nmid j_n .
$$
We can, for instance, choose $j_n$ congruent to 1 modulo $b$ and also use $j_n+b$ by first choosing $j_n$ within distance $b$. Put
$$
 K_n=\lfloor b^n L(j_n/b^n)\rfloor,\qquad
 \beta_n=b^n L(j_n/b^n)-K_n.
$$
On any subsequence with $\beta_n\to\beta\in[0,1]$ we have, uniformly for $|x|\le1$,
$$
 b^n f((j_n+x)/b^n)-K_n\longrightarrow \beta+vx . \tag{4}
$$
This uses differentiability at $t$, because all arguments are within $(2b+1)b^{-n}$ of $t$.

We describe the uniform use of (3) on this line. Fix $l\ge0$ and consider a square of side $b^{-l}$ in the coordinates of (4). If the line passes through its interior for a clock interval of length at least $\delta b^{-l}$, then a closed middle part of that interval works in (3) for all sufficiently large $n$ in the subsequence. One may take $\eta=\delta\min(1,v)/4$ by (4). In the original coordinates the indices are $b^l j_n$ and $b^l K_n$ plus the respective grid indices of this square. We use a single sufficiently small $\delta>0$ depending only on $b,v$, for example
$$
 \delta=\min(1,1/v)/(8b).
$$
The threshold on $n$ can depend on the fixed square. The constant in (3) does not.

We claim first that $\beta$ is a fraction with denominator a power of $b$ of **bounded** exponent depending only on $b,q,a,v$. This is immediate for 0 and 1, so suppose $0<\beta<1$. At depth $l=0$ the line remains inside the vertical range $(0,1)$ for the required length on at least one side of $x=0$. The clock index is $j_n$ or $j_n-1$. Because $b\nmid j_n$, $s(j_n-1)=s(j_n)-1$. Hence
$$
 |s(K_n)-s(j_n)|\le C_\eta+1. \tag{5}
$$

Whenever $\{b^l\beta\}\ge1/b$, where braces denote fractional part, use the square just to the left of $x=0$ with vertical index $\lfloor b^l\beta\rfloor$. The line is in its interior for at least $\delta b^{-l}$. Its original clock index has sum
$$
 s(b^l j_n-1)=s(j_n)-1+Dl .
$$
The vertical index has sum $s(K_n)+s(\lfloor b^l\beta\rfloor)$. By (3) and (5),
$$
 s(\lfloor b^l\beta\rfloor)\ge Dl-O_{b,q,a,v}(1). \tag{6}
$$
If $\beta$ has no finite expansion there are arbitrarily large such $l$, at the positions preceding nonzero digits. But the deficit $Dl-s(\lfloor b^l\beta\rfloor)$ is nondecreasing and unbounded unless the digits are eventually all $D$, which itself represents a number with a finite expansion. This proves finiteness.

Let $m$ be the least depth with $b^m\beta$ an integer. Use (6) at $l=m-1$. At $l=m$ use the square immediately to the **right** of zero and above the line's value at zero. Its clock sum is $s(j_n)$ and its state sum is $s(K_n)+s(b^m\beta)$. This gives $s(b^m\beta)=O_{b,q,a,v}(1)$ by (3) and (5). The two estimates bound $m$ uniformly. This proves the claim, including uniformity over the choice of the nearby grid points.

## 4. Determining the slope and the intercept

Apply the claim to the choices $j_n,j_n+b$ on a common convergent subsequence for both fractional parts. Their difference is $bv$ modulo 1. Hence $v\in\mathbb Z[1/b]$, say $v=d/b^r$ with $r\ge0$ and $d$ a positive integer.

In fact $s(d)=1$. To see this, retain one of the preceding subsequences with limit $\beta$. For any positive integer $h$, take
$$
 x=\sum_{i=1}^h b^{-l_i}>0
$$
with the first position and then the spacings so large that $x<1/2$, $vx<1/2$, and the copies of the digits of $d$ in $vx$ are disjoint and all lie after the last fractional digit of $\beta$. Take $l$ so large that $b^l x$ and $b^l(\beta+vx)$ are integers and the square immediately to the right and above this point fits in $0<x<1$ in the horizontal coordinate. Its clock sum in (3) is $s(j_n)+h$. Its state sum is
$$
 s(K_n+\lfloor\beta\rfloor)+s(\beta_{\rm frac} b^l)+h s(d),
$$
where $\beta_{\rm frac}=\beta-\lfloor\beta\rfloor$. The sum of the first two terms differs from $s(j_n)$ by a bounded amount independent of $h$. For $0<\beta<1$ use (5) and the bounded depth. For $\beta=0$ or 1 use the depth-zero square immediately to the right and above the value at zero, which gives $|s(K_n+\beta)-s(j_n)|\le C_\eta$. Thus $h(s(d)-1)$ is bounded for arbitrary $h$. The choices of $h,l$ are made before passing sufficiently far along the subsequence, so no simultaneous convergence on infinitely many squares is used. Since $d>0$, we obtain $s(d)=1$ and $v=b^j$ for some integer $j$.

Finally, for every sufficiently large $n$ choose $j_n$ as in Section 3. Every limit of the fractional parts of $b^n c_0$ belongs, modulo 1, to a single finite grid $b^{-M}\mathbb Z/\mathbb Z$. Indeed subtract $v j_n$ from $K_n+\beta_n$ and use the uniform bound on the depth of all limit points of $\beta_n$ together with $v=b^j$. Thus
$$
 \operatorname{dist}(b^{n+M}c_0,\mathbb Z)\longrightarrow0 .
$$
Once these distances are smaller than $1/(2b)$, each next distance is $b$ times its predecessor. They must therefore be eventually zero. This proves $c_0\in\mathbb Z[1/b]$ and completes (2). $\square$
