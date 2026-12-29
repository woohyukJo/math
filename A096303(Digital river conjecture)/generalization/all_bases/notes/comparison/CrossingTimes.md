# Time spent on consecutive crossings in a single clock cell

**Status.** A fixed-base hand estimate with a [finite arithmetic check](verify_crossing_times.py). It combines the last-passage argument of [PhaseBridgeSubdivisions](../rivers/PhaseBridgeSubdivisions.md) with [BernoulliLines](BernoulliLines.md). Each spatial crossing consumes part of the time available for the next one. A lower bound on the total elapsed time also bounds individual crossings at the next subdivision.

Fix one minimal rotation orbit of a stable nonzero doubling cycle in base $b$. Take the exact rule at coefficient $a$ and any starting clock,
$$
 x(t+1)=x(t)+s_b(x(t))+a-s_b(t),\qquad
                 x(t)-t+a-1\equiv2^t p\pmod{b-1}.
$$
Use nonnegative portions only. Record limits are taken with constant extensions as in [CriticalSpeed](CriticalSpeed.md), in units $P=b^h$ of both clock and height as $h\to\infty$. They are continuous and nondecreasing.

## 1. Hypotheses and statement

Let $c$ bound all line coefficients from below, and bound from below all coefficients allowing a record limit that rises from zero. The exact finite-peak threshold of [ExactFloor](ExactFloor.md) is such a bound. Suppose $a_1\ge c$ is a unit line coefficient. For $r=\exp(-\lambda)$ assume at **all** coefficients $a$ the increment inequality
$$
 V_r(f(t))-V_r(f(s))\le r^{a_1-a}(V_r(t)-V_r(s))\qquad(s<t)           \tag{1}
$$
for every record limit $f$. Here $V_r$ is the cumulative digit mass of BernoulliLines and $V_r(j/b)=(1-r^j)/(1-r^b)$ at $0\le j\le b$. Write $m=a_1-c$.

Use any row of the following table with $b\lambda\ge18$ and $0<\lambda\le1/q$. The last column gives a certified lower bound needed in Section 4.
$$
\begin{array}{r|r|rr|c|c}
 q&\sigma&K&\text{iterations}&\mathcal J&\text{lower bound}\\\hline
 10000&0.82&180&10&5&0.827821\\
 100000&0.86&512&10&6,7&0.865992\\
 1000000&0.89&2400&16&8,9&0.892130\\
 4000000&0.90&4096&16&9,10&0.900960
\end{array}                                                        \tag{2}
$$
Set $(n_5,n_6,n_7,n_8,n_9,n_{10})=(800,2500,8000,25000,75000,230000)$. Let $U$ be an integer with $m+1\le U$ and $\lambda U\le\sigma$. Define the positive integer
$$
 W=\min_{j\in\mathcal J}
        \left(\left\lceil\frac{1.12}{s_j}\right\rceil
                 +2\left\lceil\frac{0.41}{s_j}\right\rceil\right),
           \qquad s_j=\frac{j}{\max(m,n_j)} .                       \tag{3}
$$

**Theorem.** At every integer coefficient $a\le c+U-1$ and for every record limit with $f(0)\le W/b$,
$$
                              f(U/b)<1 .                             \tag{4}
$$
In particular there is no attainment of $P$ by $UP/b+o(P)$ from height at most $WP/b+o(P)$ at large orders. The allowed starting clock is arbitrary. This requires compactness only at a fixed base and a fixed coefficient.

## 2. Consecutive levels and their last times

Let $A$ be an integer with $a_1\le A\le c+U-1$ such that no coefficient strictly below $A$ allows $f(0)=0$, $f(1)>1$. Such a choice is possible at $a_1$ by (1). At $A+d$, $d$ a nonnegative integer, let $M(d)$ be the minimum of $b$ and all $\lfloor b t_*\rfloor$ where a record limit from zero has $f(1)>1$ and $t_*$ is its last time at level one. All minima here are over integers. Put $v=\lambda(A-a_1)$. With $B=(1-r^b)\exp(-v)$, (1) at $t_*$ gives
$$
              \lambda M(d)\ \ge\ -\log(1-B e^{-\lambda d})-\lambda .
                                                                    \tag{5}
$$
Use the upper grid endpoint for $t_*$. When $M(d)=b$ the same inequality holds since $B\le1-r^b$.

More generally, consider a path at $A+s$ with $s$ an integer, which has reached height one through clock one. Use consecutive spatial levels $i/b$ above or equal to the starting height and through $(b-1)/b$. Write $t_i$ for the **last** time at level $i/b$ and set
$$
 u_i=\lfloor bt_i\rfloor,\qquad z_i=\lfloor b^2t_i\rfloor-bu_i,
        \qquad d_i=s+i-u_i-z_i .
$$
The $u_i$ are nondecreasing. For each step with $u_{i+1}=u_i$ we claim
$$
           d_i\ge0,\qquad z_{i+1}-z_i\ge M(d_i),\qquad
                      d_{i+1}\le d_i+1-M(d_i).                     \tag{6}
$$

Indeed remove the time prefix $(bu_i+z_i)P/b^2$ and position prefix $iP/b$. The integer portions approaching the limit give a new record from zero at coefficient $A+d_i$ in units $P/b$. The position is strictly above $(i+1)P/b$ by a fixed fraction of $P$ at a time just beyond $t_{i+1}$, still in the same second-digit clock cell as $t_{i+1}$. Shorten this extension as needed to stay below height one, possible because $i+1\le b-1$. Use the last nonnegative excess through this record after the removed clock prefix. Its initial height is $o(P)$ by the first-crossing bound, or because the limiting record at the prefix was still at most $i/b$. The clock prefix adds without carry on all these inputs, and the position prefix adds exactly since the original states remain below $P$. The phase belongs to the same orbit by the congruence and the high power in the time shift. This gives the claimed limit by compactness. Its last time at level one is strictly before clock $(z_{i+1}-z_i+1)/b\le1$ in the new units. This proves (6). The argument includes horizontal pieces in the original limit.

## 3. A sequence of thresholds

We keep numbers $0=T_1\le T_2\le\cdots\le T_{K+1}$ with the following meaning. For $k$ consecutive steps in (6), all with unchanged $u_i$, the first value must satisfy $\lambda d_i\ge T_k$. For more than $K+1$ steps use just the initial $K+1$ of them. By (5) and (6)
$$
       \exp(\lambda d_{i+1})
           \le \exp(2\lambda)(\exp(\lambda d_i)-B).
$$
At the last of the $k$ inputs $d_i\ge0$ by (6). Reading the inequality backwards gives the initial choice
$$
       T_k\le\log(1+(k-1)B)-2(k-1)/q .                             \tag{7}
$$
In particular lower roundings of this formula are allowed. The actual values used below are nonnegative and nondecreasing, and $2T_{K+1}+2/q<18$.

For these thresholds define
$$
 \Phi(x)=\int_{\max(0,x)}^{T_{K+1}}\frac{dt}{n(t)},\qquad
            n(t)=\max\{k\le K:T_k\le t\}.
$$
Take $\Phi(x)=0$ above $T_{K+1}$. A group of consecutive levels in a single first-digit clock cell can decrease $\Phi(\lambda(s+i-u_i))$ by at most $\lambda$. Indeed for $k$ steps in that group the initial argument is at least $\lambda d_i\ge T_k$, it increases by $k\lambda$, and $n(t)\ge k$ through the part that contributes to the integral. Use the zero bound if $k>K$. At a change of $u_i$ the argument cannot increase. In particular,
$$
                        \lambda M(d)\ge\Phi(\lambda d)-\lambda .   \tag{8}
$$
For this application use the levels $0,\ldots,b-1$ in units $1/b$ for a record attaining the minimum, and $s=d$. There are at most $M(d)+1$ groups. The first argument is at most $\lambda d$, the last at least $\lambda(b-1-M(d))$. If this last lower bound is below $T_{K+1}$, then $\lambda M(d)>T_{K+1}\ge\Phi(0)$ by the bound on $2T_{K+1}$. The case with no record is immediate.

To improve (7), keep $T'_1=0$. If at least $k\ge2$ steps fit in a group, then after the first step the new threshold $T'_{k-1}$ is necessary. By (6) and (8) the first argument $x=\lambda d_i$ satisfies
$$
                         x-\Phi(x)\ge T'_{k-1}-2/q .                \tag{9}
$$
The left side is strictly increasing on the nonnegative half-line. Solve at equality for a lower bound on $x$, or use zero for a vacuous test. Use the larger of this bound and $T_k$ as $T'_k$, with downward rounding. This induction uses the previous $\Phi$ throughout a pass. The last threshold need not increase and we keep it fixed. Each pass proves another set of necessary thresholds independently of any convergence statement.

## 4. Applying the bounds

In each row of (2) partition $\mu=\lambda m$ into intervals $[j/100,(j+1)/100]$ through $\sigma$. We have $v\le\sigma-\mu$. For (7) use the lower bound $(1-10^{-6})\exp(-\sigma+j/100)$ on $B$. Use
$$
       E_j=\min_{a\in\mathcal J}
          \frac{1.94}{a}\max((j+1)/100,n_a/q)+6/q .
$$
Then $\lambda(W+1)\le E_j<0.32$. After the indicated iterations the [arithmetic certificate](verify_crossing_times.py) gives
$$
                       \Phi(0)-E_j-1/q>\sigma                       \tag{10}
$$
on each interval. The last column of (2) rounds down the left side uniformly over the intervals.

First suppose there is a coefficient at most $c+U-1$ with a record from zero satisfying $f(1)>1$. Take the least such coefficient as $A$. Its last time $t_*$ at height one has terminating expansion and digit sum at most $A+1-c$ by CriticalSpeed, Section 2. Thus $\lfloor b t_*\rfloor\le U$ since $t_*<1$. But (8) and (10) give $\lambda M(0)>\sigma$, a contradiction.

We may therefore take $A=c+U-1$. At any $A+s$ with $s\le0$, suppose (4) fails. Begin the list of levels at $i=W+1$. This is legitimate since $\lambda(W+1)<0.32$ and $b\lambda\ge18$. The initial argument of $\Phi$ is at most $E_j$ and the final one might be smaller than in (8) because $s$ can be negative. If any step has unchanged clock cell, replace $s$ in the **potential only** by zero. At each such step the starting argument only increases, hence is still at least the threshold. The group bound and the bound for changes of cell are unchanged. This choice of potential works also if every step changes cell. Its final argument is at least $\lambda(b-1-U)>T_{K+1}$. Since $\Phi$ is one-Lipschitz the reduction needed is at least $\Phi(0)-E_j$, yet $U+1$ groups can pay at most $\lambda(U+1)\le\sigma+1/q$. This contradicts (10), proving (4). $\square$

## 5. Rounding in the certificate

Use units $10^{-12}$ for lower bounds on the knots and the values of $\Phi$. For the negative exponential use the alternating expansion through degree eleven. For the logarithm extract powers of two, round the remaining argument in $[1,2]$ down to a multiple of $2^{-16}$ and use the first thirteen positive terms of $2\operatorname{arctanh}((x-1)/(x+1))$, including at $x=2$. Compute the integral at its knots backwards by adding each interval length divided by its index, rounded down. Between knots the linear interpolation of the rounded values is still a lower bound, since the exact function for the current knots is affine there. Inverting $x$ minus this interpolation in (9) therefore gives a lower bound on the required threshold. The ordered search uses integer comparisons and rounds the inverse down. These directions justify the finite calculation over real parameters, including the endpoints of every interval.
