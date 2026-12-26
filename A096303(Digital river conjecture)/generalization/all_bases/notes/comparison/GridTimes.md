# What a terminating clock can see

Let $b\ge2$, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$. On nonnegative integer states use the **exact** comparison
$$
 x'=F(x)+a-s(u),\qquad u'=u+q , \tag{1}
$$
with fixed $a\in\mathbb Z$ and positive integer $q$. Take $P=b^h$ tending to infinity and a uniform limit $f$ of $x/P$ against $u/P$ on a fixed interval, using linear interpolation. Work in the interior of this interval. By [LimitPaths](LimitPaths.md) these limits exist along subsequences for bounded initial ratios, and are continuous and nondecreasing. For a nonnegative $z\in\mathbb Z[1/b]$ let $S(z)$ be the digit sum of any integer $b^k z$ clearing the denominator. Such numbers will be called terminating.

[CriticalSpeed](CriticalSpeed.md) shows that when a terminating level is attained and subsequently exceeded, its last time is terminating. The converse question involves two different one-sided behaviors.

**Theorem.** Suppose $t$ is a terminating clock, and $y=f(t)$.

1. If $y$ is terminating then $|f(t+v)-y|=O_{a,b,q,t,y}(|v|)$ as $v\to0$.
2. If $y$ is not terminating then
$$
 \lim_{v\downarrow0}\frac{y-f(t-v)}v=0,\qquad
 \lim_{v\downarrow0}\frac{f(t+v)-y}v=+\infty . \tag{2}
$$
3. In particular all constant intervals have terminating height. On any such interval and for every terminating $t$ which is not its right endpoint,
$$
 a+S(y)-S(t)\le C_{b,q}.
$$

The lower bound proving the right limit in (2) needs equality in (1), or an appropriate lower inequality. We do not transfer it to arbitrary upper comparisons. The theorem does not assert that (2) actually occurs.

## 1. The left side

Take $t>0$, $B=b^{-n}$ small with $t/B$ integral, and consider $[t-B,t)$. Put $Q=BP$. For fixed $n$, all digit formulas below hold for sufficiently large $h$. The clock cost on this interval is
$$
 s(u)=s(t/B-1)+s(u-(t-B)P),\qquad
 s(t/B-1)=Dn+c_t
$$
for a constant $c_t$ independent of $n$ (complement the final zero digits after the terminating expansion of $t$).

For any terminating level $z<y$ with $f(t-B)<z$, a crossing from below injects $O(h+1)$ into the excess above $zP$, by the digit length bound. On its last uninterrupted nonnegative portion, up to the first clock at or above $tP$, that excess satisfies the upper comparison on the translated clock with coefficient
$$
 a+S(z)-Dn-c_t . \tag{3}
$$
This uses subadditivity, and the limiting excess at the end is $y-z>0$. We may use a grid input just before or just after the left endpoint since the inequality there is strict.

If $y$ is not terminating, put $e_n=\lfloor y/B\rfloor$ and $d_n=Dn-s(e_n)$. Then $d_n\to\infty$ since the fractional digits are not eventually maximal. With $k=\lfloor d_n/(2D)\rfloor$ take
$$
 z=b^{-n-k}\lfloor b^{n+k} y\rfloor.
$$
We have $S(z)\le s(e_n)+Dk$. Hence (3) tends to $-\infty$. An upper comparison with sufficiently negative coefficient has peak $O_{b,q}(H)$ from floor $H$, by [CriticalSpeed, Section 1](CriticalSpeed.md). If $f(t-B)<z$ this gives peak $O(h+1)=o(P)$ at fixed $n$, a contradiction. Thus
$$
 0\le y-f(t-B)\le B b^{-k}.
$$
Monotonicity between successive $B$ proves the first limit in (2).

If $y=0$ the left side is constant. For terminating $y>0$, take $z=y-MB$ for a fixed positive integer $M$ and sufficiently small $B$. Now
$$
 S(z)=Dn+c_y-s(M-1)
$$
by another complementation. Coefficient (3) is bounded above independently of $M$. By [LinearComparison](LinearComparison.md) the peak of the excess over $zP$ from a crossing is at most $C(h+1+BP)$ for a constant independent of $M,n$. If $f(t-B)<z$, passage to the limit would give $MB\le CB$. Choose $M>C$ to exclude this. The linear bound from the left follows again by monotonicity.

## 2. The right side

If $y$ is terminating, start on $[t,t+B)$ with the excess over $yP$. Where nonnegative it has upper coefficient $a+S(y)-S(t)$ on clock $u-tP$. The initial excess is at most $o(P)$ and every fresh entry is $O(h+1)$. The same linear comparison gives the bound from the right.

For the lower estimate take $V=b^j\ge b$ fixed. With $e_n=\lfloor y/B\rfloor$ let $e=\max(0,e_n-1)$ and
$$
 m_n=\min_{0\le d\le V+3}s(e+d).
$$
If $y$ is not terminating, then $m_n\to\infty$. Indeed, for each fixed prefix length the finitely many perturbed truncations have the same high prefix for all large $n$, since $y$ lies strictly inside its prefix cell. The sums of those prefixes tend to infinity. If $y$ is terminating then $m_n\ge S(y)$ eventually. For $y>0$ the number just below the exact boundary has an increasing string of maximal digits, and the others begin at that boundary without a carry. For $y=0$ the inequality is immediate.

Suppose for some such $n$ the limiting increase over $[t,t+B]$ is less than $(V-2)B$. Then along the approximating paths the coordinate $z=x-eQ$ is nonnegative and less than $(V+3)Q$ on this interval for large $h$. The lower bound follows from the one-cell margin below $y$ when $e>0$, or directly from $x\ge0$. Therefore
$$
 s(x)\ge s(z)+m_n-D\lceil\log_b(V+4)\rceil .
$$
This follows by splitting off the last $\log_b Q$ digits of both integers. At the first grid point of the progression at or after $tP$, the translated clock $u-tP$ is below $q$. Thus whenever
$$
 a+m_n-S(t)-D\lceil\log_b(V+4)\rceil
 \ge qV+C_b\log(2+qV), \tag{4}
$$
[FastStride, Section 3](FastStride.md) applied to $z$ gives $z\ge VQ-o(P)$ by the last grid point of the interval. This contradicts the strict bound on the increase since $y<(e+2)B$. Hence (4) forces $f(t+B)-y\ge(V-2)B$.

For nonterminating $y$, (4) holds eventually for every fixed $V$. Use monotonicity between successive $B$ and then let $V$ grow, obtaining the second limit in (2). A constant interval contains a terminating clock with room to its right. Its value must therefore terminate, and using fixed $V=b^2$ in (4) proves assertion 3. $\square$

## 3. An upper error in the original integer coordinates

Suppose $t,y>0$ are terminating and $f(v)<y$ for all $v<t$ sufficiently close to $t$. Let $u_h$ be the first actual clock at or above $tP$. Then on the subsequence giving this limit,
$$
 x(u_h)\le yP+O(h+1). \tag{5}
$$
To prove this, fix $n$ so large that (3) with $z=y$ is below the threshold for the low-coefficient upper bound. At $t-B$ the strict inequality ensures that the approximating paths start below $yP$. Any crossing on the final interval therefore gives the same $O(h+1)$ upper bound as in Section 1. This proves (5) even though $y$ itself was excluded in the argument for (3). There is no lower error estimate in (5).

## 4. The physical river

Take $q=1$ for clarity. Let $P=b^h$, $d=P-Dh-a>0$ and $X_{i+1}=X_i+s(X_i)+d$, with $0\le X_0\le C P$ for fixed $C$. On a fixed compact time range put
$$
 z_i=iP-1-X_i,\qquad t_i=i/P .
$$
Take a uniform limit $f$ of the linearly interpolated $z_i/P$. These limits are continuous and nondecreasing. Indeed [BoundedRepetitions](BoundedRepetitions.md) gives a bound $|z_i|=O(P)$ (for a larger starting range shift the row count by a fixed integer as detailed below). The two complementary upper comparisons of [DepartureTimes](DepartureTimes.md) then apply.

Here are details that avoid a restriction on the initial row. Take a fixed integer $J>C+2$. On nonnegative portions of $z_i+JP$, subadditivity applied to $X_i+z_i+JP=(i+J)P-1$ gives
$$
 z_{i+1}+JP\le F(z_i+JP)+a-s(i+J-1).
$$
An entry from below has size $O(h+1)$ by $z_{i+1}-z_i\le Dh+a$. Thus the linear upper bound gives $z_i\le O(P)$. For $Y_i=X_i-iP$ on nonnegative portions,
$$
 Y_{i+1}\le F(Y_i)+Dk-a-s(b^{h+k}-1-i)
$$
with $k$ fixed so that $b^k$ exceeds the time range. A crossing from below has height $O(h+1)$ by the digit length at its input. The reverse estimate of AnyStride gives $Y_i\le O(P)$ and bounds every subsequent increase above a nonnegative starting height by $o(P)$, allowing fresh entries. To cover negative $Y_i$ as well, shift to $\tilde Y_i=Y_i+J'P$ with a fixed larger $J'$ making this coordinate nonnegative throughout. For $i\ge J'$ use $X_i=(i-J')P+\tilde Y_i$ in the same estimate, now with clock $i-J'$. The initial $J'$ steps have total change $O(h+1)$. With the corresponding large $J$ in the first comparison, [LinearComparison, estimate (3)](LinearComparison.md) on both coordinates gives equicontinuity as in LimitPaths. This proves compactness and monotonicity of the limits.

On any open interval where $j<f(t)<j+1$ for a fixed integer $j$, take $v_i=z_i-jP$ and $u=i-j-1$. Then
$$
 X_i=uP+(P-1-v_i),\qquad v_{i+1}=F(v_i)+a-s(u).
$$
This holds on every compact subinterval for sufficiently large $h$ and the shift of the time axis is $O(1/P)$. Thus the theorem applies to $f-j$ there. In particular **every constant piece of the physical lag has terminating height**, including pieces on integer levels. At a terminating time strictly inside a row, a nonterminating height forces (2). At a terminating height in the open row approached strictly from below, (5) also applies, allowing a bounded clock shift at cost $O(h+1)$.

## 5. One list of possible intervals for finitely many trajectories

Fix a time interval of positive length, a positive integer $r$, a bound $C$ for the starts as in Section 4, and $\epsilon>0$. There is a **finite** list of data
$$
 ([u,v],\,L_1,\ldots,L_r)
$$
with $u<v$ terminating and interior to the given time interval, and
$$
 L_i(t)=c_i+v_i t,\qquad c_i\in\mathbb Z[1/b],\qquad
 v_i\in\{0\}\cup\{b^k:k\in\mathbb Z\},
$$
such that for all large $h$ any $r$ physical paths with this common $d$ admit one item of the list for which
$$
 \left|z_n^{(i)}/P-L_i(n/P)\right|<\epsilon (v-u)
 \qquad(1\le i\le r,\ u\le n/P\le v). \tag{6}
$$
One may additionally ask for $z_n^{(i)}\le P L_i(n/P)+O(h+1)$ at the endpoints $n/P=u,v$ on every **nonconstant** line. The implicit constant can be chosen uniformly for the list.

Indeed take any simultaneous subsequential limit of the $r$ paths. On each path the interiors of constant and affine intervals form a dense open set. To see this, any nonconstant interval contains a smaller nonconstant interval with values strictly within one row. Apply [CriticalSpeed, Section 3](CriticalSpeed.md) there to get an affine piece with the required slope and intercept. Section 4 above treats the constants. Intersect these finitely many dense open sets. Choose a closed interval of positive length with terminating endpoints in the intersection, shortening it so that the nonconstant lines avoid all integer levels even on a slightly larger interval. This gives (6) along the subsequence. For a nonconstant line the endpoint values are terminating and approached strictly from below, so Section 3 gives the stated upper errors.

To see the finiteness assertion without assuming an effective convergence rate, enumerate the countable possible data together with an integer allowance for the implicit constant. If no initial segment works eventually, choose scales tending to infinity and tuples missing successively longer initial segments. Compactness gives a simultaneous limit and hence an item with some fixed allowance working eventually on this subsequence, a contradiction. $\square$

The relative tolerance in (6) is important because the interval can be short. Its lower length bound and the list can depend on $\epsilon$ and $r$. Even equality of two limiting lines on the interval does not establish an actual meeting of the integer trajectories.
