# Two possible ranges after the long decimal comparison

> **Historical note.** The two-range bound stands independently of $B(k)$. [DecimalThree](../../base10/notes/DecimalThree.md) avoids the split into two ranges.

The dichotomy is part of the route through [DecimalDescent](DecimalDescent.md). The later proof in [DecimalThree](../../base10/notes/DecimalThree.md) uses a different signed word and avoids this dichotomy.

This note concerns the next step after [the single-phase reduction](../../base10/notes/DecimalReduction.md). It proves a dichotomy that takes the place of a uniform small-entry estimate in one of the internal comparisons. Throughout $P=10^k$, $T=9P$, $k$ is sufficiently large, and a small quantity means a fixed polynomial in $k$.

## 1. The forward comparison

Suppose $0\le v_i<T$ follows
$$
 v_{i+1}=F(v_i)+1-s(i),\qquad v_i-i\equiv6(-1)^i\pmod9
 \tag{1}
$$
on any final interval of clocks ending at $i=T$. Its first input may be arbitrary if the run begins before $P$. Otherwise, assume it is at most $30k$.

**Two-range lemma.** The endpoint belongs to one of the ranges
$$
 0\le v_T\le P+\text{a small bound},\qquad
 8P-100(k+1)\le v_T<T . \tag{2}
$$
The upper range is forced if the interval includes $P+1$.

**Proof.** On $i=P+t$, $0\le t<8P$, the phase and update are exactly
$$
 x_t=v_{P+t},\qquad x_{t+1}=F(x_t)-s(t),\qquad
 x_t-t-1\equiv6(-1)^t .
$$
Suppose a checkpoint $x_t\ge t+1$ is present at some $t<P$ with $t\equiv1\pmod {10}$. This is automatic at $t=1$ if present, since $x_1\equiv5$. The [coefficient-zero proof](../../base10/notes/DecimalExit.md), with the [extended starting clocks](../../base10/notes/DecimalDiagonal.md), applies up to $E=9P$. It gives more than eventual exit. Until exit the lag of $x$ behind its clock is at most $100(k+1)$. Indeed the short returns cost at most 11 in lag. In each longer return of order $l\le k$, (7) there bounds the pre-boundary displacement by $80(l+1)$, and the post-boundary control adds at most 11 in clock time. Positive displacements during the short repairs are at most 5. At clock $8P$ no exit has yet occurred by hypothesis. The lag estimate gives the second range in (2).

Otherwise all present clocks $t\equiv1\bmod10$ up to $P-1$ have $x_t<t+1$. The run can only start after $P+1$. If it starts before $2P$, translate to $j=t+1$. The inequality $s(j)\le s(t)+1$ puts $x_t$ under the comparison of [the lag bound](../../base10/notes/DecimalLag.md) with phase 3. The same bound at depth $k$ allows a first entry of size $30k$ for large $k$. Indeed Section 3 of that proof needs the original entry ceiling only below $9M$ for $M=10^{k-2}$, and the translated comparison at depth $k-2$ has its ordinary crossing ceiling $9(k-2)$. We obtain $v_{2P-1}\le P/5$ and $v_{2P}\le P/5+9k+1$.

For $i=dP+t$, $2\le d\le8$, the excess $z=v-P$ while nonnegative obeys
$$
 z'=F(z)+2-d-s(t),\qquad z-t+1-d\equiv6(-1)^t .
$$
Every crossing injects at most $9k$. In the block $d=2$ the starting gap delays a crossing by at least $(4P/5-9k-1)/(9k+1)$ clocks. This also holds for a new start there by its initial ceiling. The late-entry estimate of [the forward bound](../../base10/notes/DecimalForward.md) applies, and subsequent blocks have negative coefficient. Taking the floor there to be the least power of ten above $30k$, increased to 1000 if necessary, bounds every excess by a polynomial in $k$. If the interval begins in any later block only the negative coefficient case is needed. This proves the first range. $\square$

## 2. Application inside the signed word

Take the signed rule
$$
 y'=\begin{cases}
 F(y)-s(t-1),&y\ge0,\\
 y+K-s(-1-y)-s(t-1+e),&y<0 ,
 \end{cases}\qquad
 (-1)^t(y-t+2)\equiv3\pmod9 ,
$$
where $(K,e)=(T-1,0)$ or $(T,1)$. The input at clock $t$ gives the next input at $t-1$. On the two successive intervals
$$
 t=19P-i,\qquad t=10P-i,\qquad 0\le i<T ,
$$
the digit identity $s(t-1)=9k+9-s(i)$ holds. For $0\le y<T$ the coordinate $v=T-1-y$ satisfies (1), since $s(T-1-v)=9k+8-s(v)$.

Suppose the signed run has already entered the usual lower half bound $y\ge-K/2$ and upper range $y\le T+9k+o(k)$ before these intervals, with the lower cost estimate also available one step earlier. These bounds hold for the runs from the large signed window. The initial reduction in [Note 03](../../power_family/papers/DigitalRiversOneAboveAPowerOfTwo.tex), Section 6, uses no phase, and the upper excess over $T$ obeys the reverse bound $R_9(9k+18)=9k+o(k)$ of [Note 02](../../all_bases/papers/BeyondTernaryRivers/BeyondTernaryRivers.tex). A negative input returns to $[0,T)$ in one step here. Since the local costs are at most $9k+18$, after the first step a negative state has $-1-y\le9k+17$. Thus a reset gives $v\le18k+O(\log k)\le30k$. A re-entry from $y\ge T$ gives $v\le 9k+9$.

At the end of either interval its last positive-branch cost was 1, so $y\ge-1$. Take the last uninterrupted run in the interior if present. Formula (2) and the two exterior possibilities therefore give
$$
 \boxed{\quad -1\le y\le P+100(k+1)
 \quad\text{or}\quad
 8P-\text{a small bound}\le y\le9P+9k+o(k).\quad} \tag{3}
$$
This is an unconditional exclusion of the middle part. It leaves two bands. Proving that they yield one common output requires further arguments.
