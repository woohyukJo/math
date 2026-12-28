# A quantitative delay bound at the first fast line

**Status.** Hand argument with a finite certificate for digit masses on the lower part of the base range. This supplies a fixed-base version of the late-entry estimate used in [FastPulse](../rivers/FastPulse.md). It is conditional on the distance between two coefficients on the orbit, and does not use asymptotic formulas for those coefficients.

Take $b\ge128$, $D=b-1$, $s=s_b$ and $F(x)=x+s(x)$. On one minimal rotation orbit of a nonzero stable cycle use the exact comparison
$$
           x(t+1)=F(x(t))+a-s(t),\qquad
             x(t)-t+a-1\equiv2^t p\pmod D .                         \tag{1}
$$
Nonnegative entries and arbitrary entry times are allowed. Stop at a negative output. Let $c$ be the exact finite-peak threshold of [ExactFloor](ExactFloor.md) and $g$ the first coefficient of the line of slope $b$ from [FastLines](FastLines.md). Assume
$$
                           g-c\le 17 b/25 .                         \tag{2}
$$
Put $S=b^n$ and $B=bS$.

## 1. Statement

At $a=g$ and all sufficiently large orders, a portion entering anywhere in $[S,bS]$ at height at most $3B/10$ satisfies
$$
                      \boxed{\quad\text{peak through }bS
                                          \le 3bB/10 .\quad}        \tag{3}
$$
Consequently (3) holds for every portion entering at $t_0\le bS$ with $t_0\ge K(1+x(t_0))$ for a sufficiently large fixed $K$. Indeed start with the power $T\le t_0<bT$, use (3) at $T$ and repeat with $bT$ until the deadline. Entry on the final clock needs no step.

From any entry of height at most $B/20$ at any clock through $dS$, $3\le d\le b$, a portion at $g$ present through $dS$ satisfies
$$
   \boxed{\quad x(dS)\le(2+3b/10)B\qquad\text{or}\qquad
                           x(dS)\ge dB-n^4 .\quad}                 \tag{4}
$$
Every successful launch from any height at clock zero has the high bound uniformly in its entry. Success means infinite nonnegative continuation at speed $b$. A miss on the stabilized list of [SupportedRecords](SupportedRecords.md) guarantees success at its parameter for every sufficiently large launch at clock zero or one.

For the application the strict inequality $2+3b/10<b/3$ already holds throughout the base range. The exact value $17/25$ in (2) also leaves room to use (4) before a physical hold, as in [BothSpeeds](../rivers/BothSpeeds.md).

## 2. Bounds from digit mass

Write $L_r=\sum_{i=0}^D r^i$ for $0<r<1$ and $V_r$ for the cumulative digit mass of [BernoulliLines](BernoulliLines.md). At every weight satisfying
$$
        g-c\le \frac{\log L_r}{-\log r}\le 0.95 b^2 ,                \tag{5}
$$
each record limit $f$ at coefficient $a$ has
$$
   V_r(f(t_2)/b)-V_r(f(t_1)/b)
           \le r^{g-a}\big(V_r(t_2)-V_r(t_1)\big) .                 \tag{6}
$$
For exponents at most zero use the lower bound $c$ for the line coefficients. At exponent one use $g$. At higher exponents use $b^v-vD$ from [SharpLines](SharpLines.md), noting $g\le\lceil b/2\rceil+8$ and $b^2-2D-g>0.95 b^2$.

We will use a one-cell cap for all $a\le g$ in a fixed finite range. Through time $S$ the peak is at most $B+O_b(n)$ from height at most $\theta B$, at any entry clock, for
$$
       \theta=1/20\quad(b\ge128),\qquad
       \theta=3/10\quad(b\ge640).
$$
Indeed take the upper endpoint of (5), so $\lambda=-\log r\le\log b/(0.95 b^2)$. Put $d_0=g-c+2$. There is no hit of $B$ through $d_0 S/b$ because
$$
 V_r(\theta)+V_r(d_0/b)\le
                 e^{\lambda b}(\theta+0.68+4/b)<1 .
$$
Here round the first digit up and use $L_r\ge b e^{-\lambda b}$. For $b\ge128$ one has $\lambda b<0.041$, and for $b\ge640$ it is below $0.011$. After a first hit remove $B$ in position and $d_0 S/b$ in time on the excess below $B$. The exact coefficient is at most $g+1-d_0=c-1$. Every crossing enters at $O_b(n)$, so ExactFloor proves the cap. The same argument works at matching pivots $jS,jB$ up to $bS,bB$, since a top carry on the next spatial pivot only reduces the last coefficient.

## 3. The late bound for $b\ge640$

Let $k=\lceil0.063b\rceil$. For each $a=g-k+i$, $0\le i<k$, we prove that from height at most $3B/10$ at **any** clock in $[0,bS]$ the peak through $bS$ is at most
$$
                              (0.174 b+2i)B .                       \tag{7}
$$
At $i=0$ take $r=\exp(-6.55/b)$. This satisfies (5), since
$$
 L_r\ge\frac{b(1-e^{-6.55})}{6.55}>97,\qquad
                    e^{6.55\cdot0.68}<90 ,
$$
and $\log L_r\le\log b$. Divide time by $bS$, position by $bB$. In (6) the starting mass is at most $1/L_r$. The mass of the limiting peak is therefore bounded above by
$$
            1/97+e^{-6.55\cdot0.063}
                <1-e^{-6.55(0.174-1/640)} .
$$
At any $0\le x\le1$ with $m=\lfloor bx\rfloor$ we have
$$
                     V_r(x)\ge(1-r^m)/(1-r^b)
                         \ge1-e^{-6.55(x-1/b)} .
$$
At $x=0.174$ and $b\ge640$ this still exceeds the preceding upper bound. Thus (7) starts with strict slack, using only the rounded bound.

For the induction use the cap of Section 2 through $S$. On $[S,2S]$ subtract $S,B$ on the last nonnegative excess above $B$. Any inherited or new entry has height $O_b(n)$. Since $a\le g-1$, (6) gives a uniform fractional gap below excess $B$ by the end of this cell, even for a path stopping inside it. This proves the required bound through $2S$.

On later crossings of $2B$ remove $2S$ and $2B$ until any proposed first hit of $bB$. The gap just proved makes the crossing delay from $2S$ at least a constant times $B/(n+1)$, and the entry height is $O_b(n)$. A later original entry also requires this delay. In the translated clock choose the power $T$ at or just below the entry time. Then $T\to\infty$, $T\le S$, and the starting height is at most $3bT/10$. Remove $T$ in time on $[T,bT)$ to obtain coefficient $a-1$ with the appropriate rotation. Apply (7) at $i-1$ and order $\log_b T$. The result fits the next allowance since
$$
                  0.174b+2(k-1)<0.30b .
$$
Repeat up to the original horizon, with a partial last cell if necessary. The excess is at most $(0.174 b+2i-2)B$, which also rules out the proposed hit of $bB$. This proves (7). On the interval of (3), removing $S$ in time alone gives $g-1$ and finishes the proof there.

## 4. The late bound for $128\le b<640$

Use (6) at $g$ with **two** weights, each with parameter between $\lfloor0.68b\rfloor$ and $0.95b^2$. In units of $bS$ for time and $bB$ for position we start with a constant extension of height at most $0.3/b$ up to $1/b$. Split $[1/b,1]$ into the $b-1$ first-digit intervals and split each of them at second digits $0,\lceil b/8\rceil,2\lceil b/8\rceil,\ldots,b$, stopping at $b$. Starting with the given upper height $y$, for every consecutive pair of mesh points $u,v$ replace it by an upper rounding of
$$
                \min_{r}\ V_r^{-1}(V_r(y)+V_r(v)-V_r(u)).
$$
The induction follows directly from (6) and monotonicity. The terminal result is strictly below $0.30$ at every tested base. Thus compactness yields (3) for all sufficiently large orders.

The [integer certificate](verify_fast_delay.py) rounds heights up to a multiple of $b^{-6}$ and masses to enclosing intervals of denominator $10^{27}$. For example the increment in a cell with first digit $j$ from second digit $l$ to $d$ is
$$
               \frac{r^j}{L_r}\big(V_r(d/b)-V_r(l/b)\big).
$$
For inversion choose the last digit whose **lower** prefix mass is at most the available upper mass, subtract that lower prefix, and divide by the lower digit weight, rounding up. At the last digit round any positive residual to a full mesh unit. This gives an upper bound at every stage. The weights are proposed numerically and verified by integer powers with directed rounding. The minimum certified slack in the final normalized height exceeds $0.0168$. No trajectories at high orders are enumerated.

## 5. Terminal alternative and success

Use the first cap at $B$ through $S$. At the second cell a hit of $2B$ by $2S$ or a miss there of deficit at most $n^5$ projects to a record at $S,B$. Its last nonnegative excess enters at $O_b(n)$ and both removed prefixes add on the inputs. By SupportedRecords this record continues to the later simple multiples, using the same signed transfer at each matched cut. The bounded miss or bounded hit pair at $dS$ gives the high alternative of (4).

With no such record, or with original entry after $2S$, all later crossings of $2B$ are delayed by $\gg_b n^4$ relative to $2S$, and the height above it at each crossing is $O_b(n)$. Remove the two prefixes through any proposed first attainment of $bB$. The delayed form of (3) gives the low alternative and excludes that attainment.

On a successful launch a gap exceeding $n^4$ at $dS$, $d<b$, forces a delay $\gg_b n^3$ in the next cell. [SupportedRecords, (6)](SupportedRecords.md) leaves a fixed fractional gap there. This repeats at every later cut, then at every higher order, contradicting speed $b$. For $d=b$ begin this argument at the next power. The conclusion is uniform in the starting height.

Finally a stabilized miss $[e]$ gives signed clock-one inputs $D(n+1)+g-2-F(e)$ filling the tail of the progression. Protect each through time $K_1 n$ by the complemented reverse bound of [AnyStride](AnyStride.md) on a power comparable to $K_1 n$, as in [FastRecords, Section 4](FastRecords.md). A later sign loss before the next record would give a fresh launch of height at most $D(n+1)+O_b(1)$ at clock at least $K_1 n$, ruled out by (3) for $K_1$ sufficiently large. Hence it is an ordinary successful input. This also proves success for all sufficiently large clock-zero starts on that parameter. $\square$
