# Exact phase test in the transition interval

This is a local decidability result. It concerns a two-digit exit, not the decision problem for meeting of two infinite rivers.

Let $\alpha_0,\ldots,\alpha_{l-1}$ be a fixed nonzero rational doubling cycle of odd denominator $r>1$. Use $b\equiv1\bmod r$, $D=b-1$, $M=b^2$, $d_i=D\alpha_i$, and the threshold $\theta$ from [CycleThreshold.md](CycleThreshold.md). Fix a starting phase on the cycle and an integer $h$. Take
$$
 \delta=\lfloor\theta b\rfloor+h,\qquad x_0=\delta+d_0,\qquad
 x_{i+1}=x_i+s_b(x_i)+1-\delta-s_b(i). \tag{1}
$$
Stop on the first negative value or the first value at least $M$. In this note $h$ denotes only the fixed displacement of the cost.

**Theorem.** For all sufficiently large allowed radices, the first exit of (1) is determined by at most $l$ units blocks. In particular, with $h$ fixed, the choice between the two exits is eventually periodic in $b$. The test need not iterate over the $b$ digits in a block.

This completes the two-digit test for every fixed cycle at integral costs in the transition interval. On either side of the interval, the growth and boundedness results of the threshold note already apply. A high exit in this test need not imply escape through a third digit, as the [order-two example](OrderTwoThreshold.md) shows.

## 1. The test

Put $s=l/\gcd(l,b)$, the number of blocks needed to restore the initial phase. Write $\epsilon_i=\lfloor2\alpha_i\rfloor$. Start at $z_0=\delta$ and for $q=0,\ldots,s-1$ form the proposed block
$$
 \begin{aligned}
 Z_0&=z_q,\\
 Z_{t+1}&=Z_t+1-\epsilon_{qb+t}
       +\left\lfloor\frac{Z_t+d_{qb+t}}{b}\right\rfloor
       \qquad(0\le t<b),\\
 z_{q+1}&=Z_b-b,\\
 X_{q,t}&=t+\delta+q+d_{qb+t}
                +D(t+\delta+q-Z_t)\qquad(0\le t\le b).
 \end{aligned} \tag{2}
$$
We have $X_{q,b}=X_{q+1,0}$ where defined. These are integer formulas even if the proposed value has left the allowed range.

The test for the **high exit** is exactly
$$
 \boxed{\ \min_{0\le q<s,\ 0\le t\le b}X_{q,t}\ge0
         \quad\text{and}\quad z_s\le z_0.\ } \tag{3}
$$
If it succeeds, the high exit occurs by clock $M$. Otherwise a negative value occurs in a number of blocks bounded independently of $b$.

## 2. Why a bounded number of blocks suffices

We may continue (2) formally for $b$ blocks, always using $q$ as the high digit sum on inputs. It is exact up to and including the first exit by the coordinate identity in the threshold note. In particular there is no carry of the high clock digit before the final endpoint.

For every fixed number of blocks, each starting $z_q$ is $\theta b+O(1)$ uniformly in $b$. Indeed, starting at $z=\theta b+O(1)$, the time to reach $z+b$ differs from $b$ by $O(1)$ by (4) of that note and $J(\theta)=1$. The bounded step sizes and overshoot give the same bound on $Z_b-(z+b)$. This argument iterates a fixed number of times. The constants are allowed to depend on the number of blocks, the cycle and $h$.

No proposed state in any such fixed initial stretch reaches $M$ when $b$ is large enough. In fact $Z_0>0$ and every $l$ consecutive steps add at least 1 to $Z$. Thus $t+\delta+q-Z_t\le b(1-1/l)+O(1)$ and $X_{q,t}\le(1-1/l)b^2+O(b)$.

Let $G$ be the composition over one set of $s$ blocks, including the subtraction of $b$ at each seam. Each elementary map is nondecreasing and its increment is nondecreasing. So $G$ and $G(z)-z$ are nondecreasing as well.

If (3) holds, each later set of $s$ blocks starts at a $z$ no greater than in the preceding set. At the same local clock the phases agree. Every proposed value in the later set is at least the earlier one plus $sb$, as is seen in (2) by increasing $q$ by $s$. This applies also to a truncated final set. Hence there is no negative value before exit.

To ensure a high exit by $M$, observe that $V(\theta)<1$ for the right-continuous step function $V$ of the threshold note. Otherwise $J(\theta)<1$ because $V$ exceeds 1 on a positive part of the interval. Choose $\varepsilon>0$ so that $V(\theta+\varepsilon)<1$. During the first $2l^2$ steps of block zero the starting values of $Z_t/b$ lie below $\theta+\varepsilon$ for large $b$. In a period the increments are bounded above by the corresponding increments at $\theta+\varepsilon$, whose sum is at most $l-1$. Consequently $t+\delta-Z_t\ge2l$ by $t=2l^2$. Block zero therefore attains a proposed value of at least $2lD$. The last block whose index is a multiple of $s$ has index $q\ge b-s$. Its proposed value at the same clock is at least $qb+2lD\ge M$. This proves the high-exit assertion.

If the minimum in (3) is negative, the initial-stretch estimate already proves a negative exit. Suppose instead $G(z_0)>z_0$. Each set of $s$ blocks then increases its starting integer by at least one. In a bounded number of blocks we reach $z_q\ge z_*=\lceil\theta b+2000l^4\rceil$. At $z_*$ every single block map, including its seam, increases $z$ by at least two. Indeed $J(z_*/b)\le1-2000l^4/(6b)$ for large $b$, and the passage time from $z_*$ to $z_*+b+2$ is at most
$$
 b-2000l^4/6+2l+50l^3<b .
$$
Monotonicity of the increment gives the assertion for larger values. The block-start count $\delta+q-z_q$ is now decreasing by at least one per block. It was bounded when we first reached $z_*$. In a further bounded number of blocks it is at most $-3$, giving a negative proposed value. None of these boundedly many blocks could have reached $M$ first. This proves (3).

## 3. Why the test is eventually periodic

Fix $b$ modulo $l$ and the denominator of $\theta$, in addition to $b\equiv1\bmod r$. The value of $s$ and all block-start phases are now fixed, and $\delta$ is affine on this progression.

In the first $s$ blocks the increasing scalar walk stays in $[0,4b]$ for sufficiently large $b$. The locations of its possible changes of increment are the integers $kb-d_i$ in this interval. There are at most $4l+1$ pieces, with affinely varying endpoints. On each piece the increments repeat with period $l$ and a positive integral total per period. To leave a piece, take whole periods and then a final part of at most $l$ steps. The number of whole periods uses only integer division of the remaining distance by a fixed positive integer. The end of the block may truncate this computation, which uses the same operations on the remaining number of steps.

Within a piece the values $X_{q,t}$ at the same phase in successive periods form an arithmetic progression, by (2). To test the minimum it suffices to examine its first and last terms for each phase. Thus the whole test consists of a bounded number of additions, comparisons, integer divisions by fixed positive integers, and final products of affine expressions. Integer divisions of affine expressions become affine after a finite refinement of the residue classes of $b$. Each comparison of two polynomials has constant outcome for all sufficiently large $b$ in a fixed refined class, including the case of identical polynomials. Induction through the bounded computation therefore gives a finite modulus and an eventual decision on every residue class. $\square$
