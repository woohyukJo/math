# Shortening the clock shift with a smaller carry order

Use the setting of [FiniteClasses, Section 1](../rivers/FiniteClasses.md). Write $D=b-1$, $s=s_b$, $F(x)=x+s(x)$, $B=b^n$, $R=B/b$. For a fixed nonzero stable cycle take $a_0\le c\le C-2$ and $A=b+c$. In particular $0.8b\le A\le1.2b$ for sufficiently large $b$. At local clocks $0\le t<R$ use the signed rule
$$
 y'=\begin{cases}
      F(y)+A-s(t),&0\le y<B,\\
      y+Dn-1-s(-1-y)+A-s(t),&-B\le y<0 .
     \end{cases}                                                     \tag{1}
$$
The phase $y-t+A-1\bmod D$ runs on the prescribed cycle. The initial clock is zero. Stop at the first hit of $B$.

**Theorem.** There is an absolute constant $C_0$ such that with
$$
                  m=\lceil C_0 b/\log b\rceil,\qquad
                              \epsilon_b=b^{-m-4},                   \tag{2}
$$
every start $|y(0)|\le\epsilon_b B$ has the unique early record per tag of [SpeedBRecords](SpeedBRecords.md). This holds for all sufficiently large $b$ and then all sufficiently large $n$, with the usual rotation by the deadline $R$.

Thus the displaced interval $|z(0)+B|\le\epsilon_b B$ in FiniteClasses gives at most one subsequent image per incoming phase. Indeed the substitution there is $y=z+B$ up to the first hit. The negative of the base-$b$ logarithm of the allowed fraction has dropped from $O(b)$ to $O(b/\log b)$. The saving will be used in [LogarithmicCount](../rivers/LogarithmicCount.md).

## 1. The shifts

Choose $C_0$ sufficiently large that
$$
                   A+Dm-b\ge C_{256}\, b^2/\log b
$$
in [WeightedBoost, Section 8](WeightedBoost.md). The proof of [BoostedShift](BoostedShift.md) begins with $U_0=R/b^{m+3}$. We keep this value and use shifts of the form
$$
               U=kV,\qquad V=b^p,\qquad
                   1\le k\le k_*=\lfloor b/16\rfloor .
$$
Use $k=1,V=U_0$ initially. At a change the next shift $U'=k'V'$ is
$$
        (k',V')=
       \begin{cases}
         (\lfloor k/2\rfloor,V),& k\ge2,\\
         (k_*,V/b),& k=1 .
       \end{cases}
$$
For all large $b$ we have
$$
           U/32\le U'\le U/2,\qquad
                       (k+1)V/256\le U'.                            \tag{3}
$$
Reduce down to the first shift with $V$ equal to the least power of $b$ at least $C_1 n$, with $C_1$ chosen sufficiently large at fixed $b$. Thus the last shift is $O_b(n)$.

The times of change, one for each shift before the last, are
$$
                         I_j=b^m\sum_{i=0}^j V_i .
$$
They are increasing and at most $2b^m U_0=2R/b^3$. The spacing after the change at $I_j$ is $b^m V_{j+1}$ if there is a further change. This exceeds $U'+2$. Also at a change $I=I_j$ the order $\nu_b(I)$ is at least $p+m$, since $V_i$ for $i\le j$ are multiples of $V=V_j$. No exact order is required.

## 2. The line before a change

After obtaining a nonnegative position with
$$
                  y(t_0)\ge b(t_0-U)-2b,\qquad t_0\ge U ,
$$
we have until a hit
$$
                        y(t)\ge b(t-U)-C_2 n                         \tag{4}
$$
without a negative step. This is the shifted barrier of BoostedShift, Section 1. Indeed at shifted clock $t-U$ the coefficient is at least $A-s(U)=A-k\ge\lceil b/2\rceil+8$ by subadditivity. In the barrier proof of [SpeedB, Section 2](SpeedB.md), the lag is bounded by $8b$ outside a recovery and by $3Dn+6b$ within it. Hence $C_2$ may be chosen uniformly over these shifts at the given base.

To start (4) at $U_0$, an initial negative value is first translated by $U_0$, giving the ordinary rule at $A+D(n-\log_b U_0)-1$ up to a return. SpeedB gives a return by $U_0/b+1$. Fresh negative runs before $U_0$ have deficits at most $D\log_b U_0+O_b(1)$ on entry. They obey the reverse formula in BoostedShift, so the bound of [AnyStride](AnyStride.md) leaves deficit at most $D\log_b U_0+o_b(n)$ at $U_0$. At that clock or within two further steps the position is nonnegative by (1). This proves the initial assertion, with $|y(0)|\le U_0$ as required.

## 3. The change and the wait

At $I$ assume that the hit is still pending. Take
$$
                      Y=b(I-(k+1)V).
$$
By (4) the position is at least $Y$, using $bV\ge C_2 n$. In particular the extra distance of one more $bV$ in the target removes the need to restart at a second grid point. Write $l=\nu_b(I)-p\ge m$. For $0\le w<(k+1)bV$ and $0\le i<U'$,
$$
                s(Y+w)=s(I)+Dl-(k+1)+s(w),\qquad
                         s(I+i)=s(I)+s(i).
$$
Indeed $Y/(bV)=I/V-(k+1)$ has final digit $b-k-1$, permitting all the indicated additions. Hence the excess over $Y$ has coefficient $A+Dl-(k+1)$ on the local clock until reaching $bI$. By (3) and WeightedBoost with target $(k+1)bV$ it reaches $bI$ by $I+U'$ without a preceding negative excess. This includes an attainment already at $I$. All the levels used are below $B$ at these times. If the actual final target is hit, no further change is required.

At any fall below $bI$ before $I+U'$ the input is at most $O_b(n)$ above it, so the digits of the excess add to $s(I)$ without a carry. Increase $C_1$ if necessary. Write $p'=\log_b V'$, $r=bI-1-y$. A fresh deficit is at most $Dp'+O_b(1)$ by the bound on $s(i)$ before $U'$. While it continues, for $i=t-I$,
$$
 \begin{split}
        r'&=F(r)+1-A-D(\nu_b(I)+1)+s(i)\\
           &=F(r)+k'-A-D(\nu_b(I)+1-p')-s(U'-1-i) .                \tag{5}
 \end{split}
$$
Here $U'=k'b^{p'}$ has a single nonzero digit. The second coefficient is bounded above by a fixed constant at the given base, so AnyStride gives $r\le Dp'+o_b(p')$. The bound holds even if $\nu_b(I)$ is larger than $m+p$. It verifies the complementary digits in (5), since the order of the spatial pivot is $\nu_b(I)+1$. At clocks $I+U'$ and $I+U'+1$ use the first line of (5). While needed the decrease is at least $D(\nu_b(I)+1)-O_b(1+\log p')$ per step. Thus at $I+U'$ or within two steps the position is at least $bI$, as required for (4) with the new shift. Uniformity over all changes follows from $\min p'\to\infty$ at each fixed base.

## 4. End of the period

All changes finish before $R/2$. Thus $y(t)\ge bt-O_b(n)$ on the last half, until the hit, which is exactly the lower estimate used in FiniteClasses, Section 1. The upper allowance there is available since $b^{-m-4}<(\log b)^{-3}/b^3$ in SpeedBRecords. For clarity, the upper bound puts the first hit in the last of the $b$ clock intervals of length $R/b$ and bounds the excess over the matched position at the preceding cuts by $O_b(n)$. At the penultimate interior cut (4) gives recovery in bounded time. The last fixed shift in FiniteClasses then gives nonnegative excess at the final interior cut or by its second subsequent clock, of size $O_b(n)$. The ordinary comparison on the rest of the cell therefore has the unique positive-lead record for its tag. This proves the theorem. $\square$

The [integer checks](verify_weighted_boost.py) include the nonpower shifts, extra spatial interval, and costs before and after the new change.
