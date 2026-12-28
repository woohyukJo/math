# Effective weighted bounds by finite subdivisions

**Status.** Hand proof candidate. The algorithm in this note is a terminating search for upper bounds with a strict margin. It does not require a numerical rate for differentiating a singular measure. Its application to the least coefficient of an exact line is in [PowerTrials](PowerTrials.md).

Fix $b\ge11$, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$, with the comparison rule, exact or upper, and the phase conventions of [BernoulliLines](BernoulliLines.md). Use an allowed set invariant under every sufficiently high power translation of the time coordinate, with a given starting order for that invariance. On a stable doubling cycle the latter is computable by finite iteration of the permutation. Allow both arbitrary entry clocks and stopping.

Fix $v\ge1$ and $U=b^v$. Write $c_-=1-\lceil D/2\rceil-3$. For each $w\ge v$ suppose we have an integer $l_w$ and the following **effective exclusion** through coefficient $l_w-1$. At each specified integer $c<l_w$ we can compute positive rationals $\delta\le\epsilon$, with $2\delta<1-\epsilon$, and an integer $n_0$ such that for every $S=b^n$, $n\ge n_0$, any portion on $[0,S]$ at coefficient $c$ entering below or at $2\delta b^wS$ has peak at most $(1-\epsilon)b^wS$. The constants may depend on $c,w$. For $w<v$ only the unrestricted linear bound below $c_-$ is needed.

Suppose that the coefficient $a=l_v$ under test satisfies
$$
     c_-\ge a+(w-v)p\quad(w<v),\qquad
     l_w\ge a+(w-v)p\quad(w\ge v)                                   \tag{1}
$$
at **two distinct** positive parameters $p$. The lower bounds need not be attained.

## 1. Effective late and early bounds

Put $k$ a fixed positive integer with $a+1-Dk<c_-$. At the coefficient $a$ we can compute rational $\theta,\eta,\delta_0>0$ and a cutoff on $S$ with the following properties.

1. A path in $[0,S]$ entering at height at most $\theta U S$ at any clock has no hit of $US$ by clock $(1-b^{-k})S$.
2. If $x(S)\le(1-\eta)US$, the peak on $[S,bS]$ is at most $(1-\eta)UbS$ when the path is continued. Only the part starting at $S$ is considered.
3. From any entry $t_0$ at or above the cutoff and $x(t_0)\le\delta_0 U t_0$, the peak through every power $S\ge t_0$ is at most $(1-\eta)US$.

The content is effectivity under the stated input bounds. In particular, if the line at $(a,v)$ does not exist, the calculation still terminates.

## 2. Initial data and a computable coarse bound

The inequality in [SpeedB, Section 1](SpeedB.md) gives peak at most $3bH$ from floor $H\ge1$ at every $c<c_-$. We will use a computable integer $K$ and a computable positive integer $e$ such that a portion at any coefficient $c$ from height at most $H$ in at most $N$ steps has peak
$$
                    K\big(H+1+(1+c_+)^e N\big)                     \tag{2}
$$
or less. Here $c_+=\max(c,0)$.

For an explicit way to get these constants, use Section 1 of [LinearComparison](LinearComparison.md) with $\lambda=1/(1+c_+)$, weights $r^{s(j)}$ for $r=e^{-\lambda}$ (the exponential function), and $L=\sum_{i=0}^{D}r^i>4/3$. Choose $k_*$ with $\sum_{j>k_*}2Dj(3/4)^j<1/4$. The good levels there in a power interval $[0,b^l)$ have total mass at least $3L^l/4$. Each step passes good mass at most $2(1+c_+)3^{Dk_*+1}$ times its clock weight by the geometric sum in that proof. Any interval of $N$ clocks has mass at most $2b N^\sigma$ with $\sigma=\log_b L$. Likewise the mass below or at $H$ is at most $2b(H+1)^\sigma$. For peak $M\ge1$ take $l=\lfloor\log_b M\rfloor$. All good levels above the input floor in that power interval have been passed. Hence
$$
             M^\sigma\le 10b^2\,3^{Dk_*+1}
                        ((H+1)^\sigma+(1+c_+)N^\sigma).
$$
Take $e$ large enough that $(4/3)^e\ge b$ and $K=(20b^2\,3^{Dk_*+1})^e$. Taking the $1/\sigma$ power after bounding the sum by twice its larger term proves (2).

The supplied exclusions can for example start at $l_w=b^w-wD$ for every $w\ge1$. Indeed [SharpLines](SharpLines.md) gives a computable strictly positive cost margin at each of these powers. Its bound $C(y+1)-C(y)\le r^{s(y)+l_w-1}$ shows that ignoring initial and final intervals of length $\epsilon b^w S+1$ loses at most $O(L^{w-j})$ in units of $L^n$ when $\epsilon=b^{-j}$, $n\ge j$. Explicitly for the cost of Section 1 there use at most four aligned intervals of length $b^{w+n-j}$ for the two ends together, so $4L^{w-j}$ suffices. Increase $j$ until this is below the margin, and take $\delta=\epsilon/4$. All real comparisons here have strict slack and can be checked by rational enclosures. This is only an initialization. A stronger exclusion can be used after a finite failed trial.

## 3. Constraints on nested time grids

Use continuous nondecreasing functions $f$ on $[0,b]$, taking values in $[0,M]$ for a fixed computable integer $M$. Take clock length $Q=b^{-k'}$ for $k'\ge0$, $i\ge0$ with $I=Q[i,i+1]\subset[0,b]$, and write $f_L,f_R$ for the values at the two endpoints. Use every position index $j\ge0$ and set
$$
                         c=a+s(j)-s(i).
$$
Impose the following closed constraints:
$$
 \begin{split}
 f_R&\le jQ+K\big((f_L-jQ)_++(1+c_+)^e Q\big),\\
 f_R&\le jQ+3b(f_L-jQ)_+\qquad(c<c_-).                              \tag{3}
 \end{split}
$$
For every $w\ge v$ with $c<l_w$ use the data at $c,w$ to require also, with $Y=jb^w Q$,
$$
  f_L<Y+\delta b^w Q\quad\Longrightarrow\quad
                      f_R\le Y+(1-\epsilon)b^w Q .                 \tag{4}
$$
This is a closed disjunction of two weak inequalities. The spatial grid in (4) has the **longer** unit $b^w Q$.

These conditions are inherited in the following sense. If we zoom to one clock cell and a single spatial cell of the same length, translate their origins to zero and scale that common length to one, the same constraints hold on all aligned subintervals in the interior of the new region, with coefficient changed by the prefix difference. Indeed the clock digit indices concatenate and so do the position indices. For (4) one uses a sufficiently fine mesh in the new region, of depth at least $w$, so the old spatial prefix is integral also in units of $b^w$ times that mesh. It is enough to use the tests with the new pivot inside the indicated spatial cell. Their parameters $c,w$ are then exactly the old test parameters, so the same $\delta,\epsilon$ apply. These assertions persist under uniform convergence on a closed subinterval inside that region.

Here is their connection with finite trajectories. Plot their running maxima at time and height scale $P=b^n$, with constant extensions as in BernoulliLines. Fix any finite set of tests. For all sufficiently large $n$ with a computable cutoff we have (3) with error at most any prescribed rational $\xi>0$ on the right and (4) unchanged.

Indeed first bound all states by $M P$ using (2) with $M$ strictly larger than needed for the initial allowances in Section 1 on $[0,b]$. Every fresh crossing of a pivot has size at most
$$
                       B_n=D(n+\lceil\log_b(M+1)\rceil)+|a|+2.
$$
For (3) remove $iQP$ in time and $jQP$ in position on a last nonnegative excess giving the increase. Use subadditivity in position, with initial excess bounded by $(f_L-jQ)_+P+B_n$. This gives the two bounds after normalization with error at most $(K+3b)(B_n+1)/P$. If there is no increase they hold directly. In (4), remove the clock origin and $YP$ up to a proposed first violation. The position digits add exactly up to the violation and all time digits add exactly. The new coefficient is $c$, with the allowed phase by the shifted clock. Any inherited entry in the spatial cell meets the allowance, and any fresh crossing does too as soon as $B_n\le\delta b^w QP$. The supplied exclusion applies. A later original start is covered since its entry was used for the constant initial extension. These arguments on aligned boundaries use integer clocks only. All cutoffs consist of the input cutoffs for $QP$, the phase translation order and elementary inequalities between polynomials and powers. They hold effectively for all sufficiently large $n$.

## 4. The weighted inequality for the enlarged class

For every function satisfying all these constraints and each of the two weights with $p=\log L_\lambda/\lambda$ in (1), we claim
$$
     V_\lambda(f(t_2))-V_\lambda(f(t_1))
                      \le L_\lambda^v
                           (V_\lambda(t_2)-V_\lambda(t_1)).         \tag{5}
$$
There is no assumption that the function is a true record limit.

Here are details adapting [BernoulliLines](BernoulliLines.md). Write $L=L_\lambda$, $r=e^{-\lambda}$, and $S(y)$ for the digit sum after clearing the denominator of a terminating base-$b$ fraction $y$. If $y$ is a terminating level strictly between the endpoint values on a clock interval, let $u$ be its last time. On every sufficiently fine time cell containing $u$ and extending to its right, $y$ is an integral multiple of the mesh. By the second line of (3) at this pivot,
$$
                      a+S(y)-s(\lfloor b^k u\rfloor)\ge c_-         \tag{6}
$$
at depth $k$. The left value is at most the pivot and the right value strictly above it. Thus $u$ terminates and $a+S(y)-S(u)\ge c_-$. This uses only (3) at arbitrarily small scales.

In the notation of Section 2 of BernoulliLines, the number of output cells at any given effective coefficient $c$ in (5) there is now at most $K(1+(1+c_+)^e)+2$ by the first line of (3). The small-coefficient tail bound (8) there follows from (6) here. Thus exactly the same summations give Lipschitz continuity in the weighted coordinates and concentration on bounded coefficients. This is the only use of the coarse bound (2).

At a positive derivative $\rho$ of $V_\lambda\circ f\circ V_\lambda^{-1}$ the zoom of Section 3 of BernoulliLines therefore gives a strictly increasing function $Y$ on an interior interval with values in $(0,1)$ and
$$
                  V_\lambda(Y(t))=d+\rho e^{\lambda(c-a)}
                                                   V_\lambda(t)    \tag{7}
$$
for a fixed integer $c$. That argument through equation (10) there uses just differentiability and the concentration already proved. By Section 3 here we have the inherited constraints at coefficient $c$ on this interval.

For precision we extract a line directly, without any smoothness of $Y$. Among terminating spatial levels $y$ in the interior of its image choose one minimizing
$$
                            c'=c+S(y)-S(u),\qquad Y(u)=y .
$$
Every such $u$ terminates and the minimum exists by (6) at coefficient $c$. For sufficiently large $k$ add $b^{-k}$ to $y$ after its last digit. The corresponding clock increase at $u$ also adds without carry since it tends to zero. Its digit sum is at most one by minimality, so it is $b^{-l}$ for some $l$. By (7) and the exact masses of these two increments,
$$
                  \rho e^{\lambda(c-a)}
                         =r^{S(y)-S(u)} L^{l-k} .
$$
In particular $w=l-k$ is independent of $k$. The two origins and (7) actually give $Y(u+t)=y+b^w t$ on a right neighborhood, by the translation identity for $V_\lambda$ and strict increase. At $w\ge v$ the test (4) on any sufficiently small such clock cell excludes $c'<l_w$. At $w<v$ we have $c'\ge c_-$. Thus (1) gives $c'\ge a+(w-v)p$. Substitution shows
$$
                     \rho=e^{\lambda(a-c')}L^w\le L^v .
$$
Integrating proves (5). The construction requires neither an algorithm for recognizing true limiting functions nor effective differentiation.

## 5. The finite search

Choose a fixed rational $\delta_0<1/b$ and use $M$ as in Section 3 for scaled entry heights at most $U$. Search simultaneously over small positive rational $\theta,\eta<1/4$ and finite depths $n'$ for infeasibility of the following three types of counterexample, using separate functions for each.

1. $f(0)\le\theta U$ and $f(1-b^{-k})\ge U$.
2. $f(0)=f(1)\le(1-\eta)U$ and $f(b)\ge(1-\eta)bU$.
3. $f(0)=f(1/b)\le\delta_0 U$ and $f(1)\ge(1-\eta)U$.

Every full family of constraints excludes these for sufficiently small fixed $\theta,\eta$. For 1 use (5) and let $\theta$ tend to zero. For 2 use the first line of [TwoWeights, (2)](TwoWeights.md) on $[1,b]$, which requires just (5) at both weights. For 3 use (5) starting at $1/b$ with $\delta_0<1/b$.

At finite depth take all time grids through $n'\ge k$, all position indices $j\le M b^{n'}$ and all $v\le w\le n'+v$. Use error $1/n'$ in (3) and exact (4). Require nondecreasing values in $[0,M]$ at all the grid points. This is decidable using rational linear inequalities and disjunctions. Alternatively, on each aligned cell take the minimum of all endpoint caps evaluated at its given left value, then also the cap obtained by composing the $b$ smaller intervals when present. Each cap is nondecreasing in the left value and at least that value. Every smaller terminal value down to the starting value is attainable by clipping the intermediate values above it. This follows inductively since clipping both ends to the same lower ceiling preserves all upper constraints. One can therefore process these cells in order with the largest allowed starting value, constant through the prescribed initial interval, and clip at the parent endpoints.

If a fixed choice of $\theta,\eta$ allowing no full counterexamples had feasible trials of unbounded depths, take a diagonal subsequence of the bounded values on the union of the grids. Use one type occurring infinitely often. All constraints on fixed cells pass to the limit by closedness. The limiting grid function extends continuously. Indeed at a cell of depth $l$ take the pivot $j b^{-l}$ with $j=\lfloor b^l f_L\rfloor$. Its digit sum is at most $D(l+1+\lceil\log_b(M+1)\rceil)$. The first line of (3) gives oscillation $O_{b,M,a}((1+l)^e b^{-l})$ at the endpoints, hence throughout that cell on the grid by monotonicity. This proves extension and contradicts the full assertion. Thus a finite certificate is found by enumeration. In particular this conclusion does not use a search that might wait forever on a bad choice of either parameter.

Section 3 converts the successful finite grids to a computable cutoff on the original scaling power. Trial 3 handles the first power through which a late start is observed, since the entry lies above $1/b$ times that power. Trial 2 gives every following power, and trial 1 supplies the early exclusion. This proves Section 1. $\square$

The [checks](verify_finite_weights.py) include the candidate grids, clipping, digit indices and the two power exponents. They do not attempt the general search at its first effective constants.
