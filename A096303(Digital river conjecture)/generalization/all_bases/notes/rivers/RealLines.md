# Uniform exclusion of witnesses near real lines

Fix $b\ge2$, $D=b-1=2^\alpha m$ with $m$ odd, $F(x)=x+s_b(x)$ and $T_d(x)=F(x)+d$. An edge $x,x+m$ is rising if $F(x+m)>F(x)$. Its first gap is $m$ or $2m$ by [RisingEdges](RisingEdges.md).

The quantitative estimate in [AffineWindows](AffineWindows.md) has restrictions on rational denominators. Here we obtain a qualitative statement uniform over **all** real slopes in any fixed bounded interval. The argument also gives exact limiting joint laws for fixed numbers of digit positions and input times.

## 1. Result

Let $I$ be any interval of $L$ consecutive nonnegative integer drifts. For fixed $C,W\ge0$ let $E(I,\theta,A,N)$ consist of the drifts $d\in I$ admitting a nonnegative integer $x$ such that
$$
 |x-(A+\theta d)|\le W,\qquad F(x+m)>F(x),\qquad
 T_d^N(x)\ne T_d^N(x+m).
$$
Then
$$
 \boxed{\displaystyle
 \lim_{N\to\infty}\ \limsup_{L\to\infty}\quad
 \sup_{I,\,|\theta|\le C,\,A\in\mathbb R}
 \frac{|E(I,\theta,A,N)|}{L}=0.} \tag{1}
$$
In particular one may take any common time $N(L)$ tending to infinity. The intercept, slope and choice of $x$ within the allowed distance can depend on the interval. The last choice can depend on the individual drift.

The width in (1) is fixed. The growing neighborhoods in AffineWindows still have uses for rational slopes. We now give a proof of (1) without using rational approximation rates.

## 2. Fixed rational directions

Write $u$ for a parameter in a long interval of consecutive integers and take
$$
 x=x_0+c u,\qquad d=d_0+r u,\qquad r\ge1,
$$
with fixed integer $c,r$, arbitrary integer intercepts and nonnegative positions and drifts throughout. First let $c\ne0$. For every fixed $n$ consider the empirical distribution of the first $n$ inputs $Y_i=T_d^i(x)$, $0\le i<n$, as elements of the group $G$ of [CarryAction](CarryAction.md). At the next parameter the update is $S_a$ with $a_i=c+ir$. Compactness permits taking subsequential weak limits. The marginal on coordinate zero is invariant under adding $c$. It is absolutely continuous with respect to Haar measure. Indeed at modulus $b^k$ the translation has at most $|c|$ cycles of equal size, so every atom of the projection has mass at most $|c|/b^k$. This domination passes to the whole group.

The first shift after $q$ updates is $qc$, regardless of the signs or zeros of the later shifts. Thus [CarryAction, Sections 3 and 4](CarryAction.md) gives the product of the first marginal and independent Haar digits at all subsequent inputs. In particular the law of the inputs at times $1,\ldots,n-1$ modulo any fixed power tends to the uniform product, uniformly in the intercepts. Otherwise a subsequence with discrepancy bounded away from zero would have a weakly convergent subsequence with the same discrepancy.

For $c=0$, begin the sample at $Y_1=F(x_0)+d$. Its first shift is $r$ and the subsequent shifts are $2r,3r,\ldots$. If $r=1$, even the marginal at time 1 is uniform in the limit. It is this last case we need for constant starts below.

## 3. Irrational limiting directions

Suppose $L\to\infty$, $\theta_L\to\theta$ irrational, and $x(d)=\lfloor A_L+\theta_L d\rfloor$ is nonnegative on $I$. Include the base coordinate $t_d=\{A_L+\theta_L d\}$ on the circle. For every fixed $k$,
$$
 (t_d,\ x(d)\bmod b^k)
$$
tends in law to a uniform circle coordinate and an independent uniform residue. In fact $(A_L+\theta_L d)/b^k$ is equidistributed modulo one. At each nonzero integer frequency $j$ the average is bounded in modulus by $2/(L|1-\exp(2\pi i j\theta_L/b^k)|)$ by geometric summation, which tends to zero. Trigonometric approximation and the partition into $b^k$ equal arcs give the assertion. This argument is uniform in $A_L$ and in the left endpoint of $I$.

Use the circle rotation $t\mapsto t+\theta$ modulo one and the vector
$$
 a_i(t)=\lfloor t+\theta\rfloor+i,\qquad 0\le t<1 .
$$
At the finite samples this formula uses $\theta_L$ in place of $\theta$. Its integer part agrees with the limiting one except on a fraction tending to zero, since the discrepancy is confined to shrinking neighborhoods of finitely many points and the base marginal tends to Lebesgue measure. The rotations themselves are uniformly close. For continuous tests of the base, replacing one rotation by the other thus incurs $o(1)$ error. The first shift after $q$ updates is $\lfloor t+q\theta\rfloor$, tending to infinity in absolute value uniformly in $t$. Again [CarryAction](CarryAction.md) applies to every weak limit, this time with the entire list of inputs and the base coordinate independent and uniform.

## 4. Uniformity and absorption

Consider arbitrary sequences of the data in (1), taking a subsequence on which the slopes converge. For each fixed integer $v$ with $|v|\le W+1$ use the start $\lfloor A+\theta_L d\rfloor+v$. This covers every candidate. Retain the subinterval on which the start is nonnegative, ignoring it if its length is $o(L)$. On further subsequences of positive limiting relative length, Section 3 applies if the limiting slope is irrational.

If the limit is rational $p/q$ in lowest terms, $q>0$, write $d=d_*+q u$ separately on each progression modulo $q$. The starting point equals
$$
 p u+\lfloor A+\theta_L d_*+v+(q\theta_L-p)u\rfloor .
$$
The last floor changes on at most $O(1+|q\theta_L-p|L)$ occasions. Hence we have $o(L)$ consecutive pieces across the progressions, each with one of the fixed directions of Section 2. For $p=0$ use $q=1$. The pieces below any fixed length contribute $o(L)$ samples. On the remaining pieces the error for a fixed residue test tends uniformly to zero as the length cutoff tends to infinity. Thus in every case the input vector from time 1 onward has the required limiting uniform law.

At a rising edge the signed gap at time 1 belongs to $\{m,2m\}$. For each candidate start and each of these two gaps use the failure test of [LocalMeeting, Section 1](LocalMeeting.md) from time 1, with $N-1$ updates and modulus $b^{\lceil2\log_b(N-1)\rceil}$. Until an overflow of the tested digits occurs the signed gap is computed exactly. Under independent uniform residues the probability of overflow or nonabsorption is $O_b(1/\sqrt{N-1})$ for these fixed gaps. Taking the union for both possibilities avoids conditioning on the rising event. At fixed $N\ge3$ the bound therefore passes to the limiting upper fraction with a factor $O(1+W)$. Compactness of the slope interval gives this bound for the supremum, proving (1). $\square$

## 5. Consequences for the exit test

Use the dyadic interval $X\le d<2X$, $X=2^v$, and the boundary of [RankDensity, Section 5](RankDensity.md). A witness means any rising edge of the specified label in the test domain with distinct exits. By the size of the boundary, for each fixed $N$ and all sufficiently large $X$ both paths stay below the boundary through $N$ steps. Hence such an edge belongs to the failure event in Section 1 whenever it lies within the stated distance of the line.

**Local lines.** Partition the drift interval into $o(X)$ consecutive pieces. On each piece allow a bounded number of lines with arbitrary real slopes bounded in absolute value by a fixed constant, arbitrary intercepts and a fixed tolerance. These choices can be made after seeing the exit data. The fraction of drifts with any witness in their union tends to zero. Indeed first choose $N$ and then a length cutoff in (1) making the fraction arbitrarily small on all longer pieces. The shorter pieces cover $o(X)$ integers.

**Small changes of slope.** Suppose real values $y_d$ have
$$
 \sum_{d=X}^{2X-2}|y_{d+1}-y_d|=O(X),\qquad
 \sum_{d=X+1}^{2X-2}|y_{d+1}-2y_d+y_{d-1}|=o(X).
 \tag{2}
$$
The fraction of drifts admitting a witness at distance at most a fixed $W$ from $y_d$ tends to zero. To see this, write $V$ for the second sum and choose an integer $H\to\infty$ so slowly that $H^2(1+V)=o(X)$. Divide into blocks of length $H$, discarding the final incomplete block. Discard blocks whose internal sum of absolute second differences exceeds $1/H$. Together they cost at most $H^2 V$ positions. In each remaining block the first differences differ from their average by at most $1/H$, so the line through its endpoints is within one unit of every point. The fraction in blocks with absolute average slope above $C$ is $O(1/C)$ by the first bound in (2). Apply the local statement with tolerance $W+1$ to the remaining blocks, then let $C$ grow.

For example, one can use $y_d=X f(d/X)$ with a fixed continuously differentiable $f$ on $[1,2]$. Its first differences are bounded, and the variations of adjacent first differences tend to zero uniformly by continuity of $f'$. Rounding $y_d$ to an integer merely enlarges the tolerance. One can also use any family of convex functions with bounded first differences, since their second differences telescope in absolute sum. These examples include sequences whose **rounded** first differences change a positive fraction of the time.

If the conjecture fails on a label, the rank argument requires witnesses on a fraction $1-o(1)$ of the drifts. Therefore no choice of those witnesses, even extended arbitrarily at missing drifts, can stay within bounded distance of a sequence satisfying (2) on a positive fraction of any dyadic subsequence. The [stationary obstruction](WitnessIncrements.md) treats a different case where the changes of slope need not be small. These restrictions leave open the existence of more irregular choices.
