# Enlarging the single-drift intervals by two repetitions

Keep the setting of [LinearRows](LinearRows.md), with prescribed nonzero label $\mathcal R$ and $U$ for the negative stable lift. Write $L=\log b$. Let $A$ be an integer such that $A,A-1,A-2$ all satisfy (3) of LinearRows and
$$
                          A\le 0.81 b .
$$
For instance $A=\lceil4b/5\rceil+2$ works in every sufficiently large base on every nonzero label. Use
$$
 \lambda=100\log L/L,\quad
 \theta=\max(0,U+A/b-1)+\lambda,\quad
 P=b^h,\quad H=Dh,\quad Q=P/b,\quad d=P-H-A.
$$

**Theorem.** For every sufficiently large $b$, for some $\epsilon_b>0$ and all sufficiently large $h$, take all starts $x\ge0$ of the label at drift $d$, with an assigned row $i$ satisfying
$$
              0\le i\le\epsilon_b P,\qquad
       -(1-\theta)P\le x-iP\le\epsilon_b P . \tag{1}
$$
Then for $N=3Q+3$ one has simultaneously
$$
         T_d^{\,N-i}(x)=T_d^{\,N-i'}(x')
         \quad\Longleftrightarrow\quad
                  2^{-i}(x+d)\equiv2^{-i'}(x'+d)\pmod m . \tag{2}
$$
The number of rows is a fixed positive fraction of $P$ at each base. Take $\epsilon_b<\theta/2$ so that the assignment is unambiguous.

In particular the width on the left is at least $0.18P$ for all sufficiently large bases. For $\ell=|\mathcal R|\ge b^{3/4}$ one may take $A=\lceil(1/2+3L^{-2})b\rceil$, by LinearRows, Section 1. Then $U=1/2+O(b^{-1/5})$, so the width on the left is
$$
                            (1-O(\log L/L))P .
$$
These are results for a single fixed drift in each test. There is no switch to a different map after leaving the first group of rows.

## 1. A first hit from a larger height

The signed equation at clock $t$ is (4) of LinearRows. A tentative output at least $P$ is a hit. Put $t=i-1$ and $y=iP-1-x$ for an input in (1) with $i\ge1$. At $i=0$ use the separate step of LinearRows. After at most $\alpha$ steps to stabilize the phase, with $2^\alpha$ the power of two in $D=b-1$, we have
$$
            -\epsilon_b P-O_b(h)\le y\le(1-\theta)P+O_b(h).
$$
The clock is at most $\epsilon_b P+O_b(1)$. There has been no hit if $h$ is large.

There is a hit by clock $Q$ with positive lead. The lower argument in LinearRows, Section 2, does not need a small upper bound for $y$ for this conclusion. For precision use its initial bound on the **negative** side by taking $\epsilon_b$ sufficiently small. Use the shifted speed-$b$ barrier and its successive shifts until the hit or clock $(b-2)Q/b$. If there has been no hit, repeat the argument of [FiniteClasses, Section 1](FiniteClasses.md) at this and the next interior cut. A new fall at the latter level, if it has already been attained, has deficit at most $D(h-2)+O_b(1)$ from the clock cost. During a continuing deficit before that clock the reverse formula and [AnyStride](../comparison/AnyStride.md) bound it by $D(h-2)+o_h(h)$. Here the level might have been attained more than one coarse cell earlier. The clock complement is still valid because $(b-1)Q/b$ is a single digit times a power and all the earlier nonnegative clocks are below it. The position complement uses only the last spatial cell, justified by the deficit bound. If the level has not been attained, use the bounded deficit from the shifted barrier as in FiniteClasses. Local recovery gives a nonnegative excess by the second local clock. The excess could now be large, but is below its target unless the hit has already occurred. The positive-lead argument of LinearRows, Section 1, applies to any such input by SpeedB. This proves the assertion.

On the other hand, the first hit is no earlier than
$$
                       (\theta-O(b^{-1/12})-o_h(1))Q . \tag{3}
$$
Indeed on the final nonnegative portion apply the prefix estimate of [SpeedBCeiling, Section 4](../comparison/SpeedBCeiling.md) in units $Q,P$. Start the running maximum at $1-\theta+o_h(1)$. Up to the first hit the normalized height is at most one plus a single-step error. The proof there applies unchanged: only a bound of two on the normalized height is used to put the reduced coefficients in $[-4b,4b]$. Fresh entries from the negative side are $O_b(h)$.

## 2. Two ordinary repetitions

Use the actual position $(t+1)P-1-y$. If an update gives $P+w$ at tentative clock $t+1$, keep the clock $t$ and reset the depth to $w$. The physical position is then $(t+1)P-1-w$. This step takes one ordinary iteration. For any other output advance the clock by one. The phase $y-t+A-1$ doubles at every ordinary step, including a reset. At clocks $t=jQ+i$, $0\le i<Q$, $j=0,1,2$, the local coefficient is $A-j$, since the time prefix $j$ adds to the digit sum. This holds also for the negative update using $s(t+1)$ at the last input of a cell.

After the first repetition the depth remains below $P/L^4$ through clock $Q$. To prove this use the last nonnegative portion up to any putative first attainment of that bound. Its entry is $O_b(h)$ by the first overshoot or a sign change. Its time is at least $(\theta-\lambda/8)Q$ by (3) for sufficiently large $b$ and then large $h$. On the signed negative side the deficit $r=-1-y$ satisfies on the current $Q$-cell, with local time $i$ and coefficient $a=A-j$,
$$
                       r'\le F(r)+1-D-a-s(Q-1-i).
$$
Thus fresh negative portions from $O_b(h)$ stay $O_b(h)$ through that cell by AnyStride. These estimates justify the sign formulas by first crossing.

Use the grid and the shorter-interval bound (4) of [SpeedEnvelope](../comparison/SpeedEnvelope.md), with position in units $P$ and time in units $Q$. Use the actual starting clock if inside a grid interval, so the removed clock prefix is never earlier than the grid's left endpoint. The first charged grid interval begins at least at $\theta-\lambda/4$. While the normalized running maximum is at most $L^{-4}$, the coefficient after the two prefix removals has parameter
$$
            \xi'\le U+A/b+L^{-4}-\theta+\lambda/4+O(L^{-60})
                     \le1-\lambda/2 .
$$
In this application the position prefix before the next pivot has weight at most $bL^{-4}+1$. A coefficient below $a_0$ has zero limiting growth, and otherwise (2) of SpeedEnvelope bounds the normalized growth rate by $2(L^{150}/b)^{\lambda/2}=o(L^{-4})$ since its $\omega\le1$. The total endpoint charges on the grid are $O(L^{60}/b)+o_h(1)$. A single final partial interval can be stopped at the first attainment. This proves the claimed upper bound, excluding any second repetition in this cell.

The second cell therefore begins with a depth at most $P/L^4$ and at least $-O_b(h)$. The preceding first-hit proof works starting here with coefficient $A-1$. The first negative allowance in LinearRows is a fixed fraction of $P$ and includes the indicated lower bound. The lower proof gives a repetition, and the upper proof with initial height $L^{-4}$ in normalized units puts it after $(1-2L^{-4})Q$ local clocks. On the remaining $Q/b$-intervals the coefficient on every nonnegative portion after the reset is at most
$$
                   A-1-b(1-2L^{-4})+O(1)<a_0 .
$$
Indeed $a_0/b\ge-1/6-o(1)$ by RaisedCoefficient and $A/b\le0.81$. The subcritical linear bound and induction over the finitely many remaining subintervals give $O_b(h)$ for each nonnegative depth. The negative bound is unchanged. Thus there has been exactly one repetition in each of the first two cells. At clock $2Q$ the depth is $O_b(h)$ in magnitude.

## 3. Common timing

In the third cell apply the canonical hit theorem of LinearRows, Section 2, at $A-2$. It gives an early pair $(\tau,w)$ depending only on the deadline tag. The physical position reached is
$$
                           (3Q-\tau)P-1-w .
$$
The number of steps from the start is $3Q+3-i-\tau$. Indeed the initial clock is $i-1$, the first two repetitions each use one extra step and the terminal pair is read at the tentative clock. The separate first step at $i=0$ gives the same formula.

The tag projected modulo $m$ is the negative of $2^{3Q+3-i}(x+d)$ by the phase identity in LinearRows. Thus equal corrected phases give the same pair. Continuing each for $\tau$ further steps under $T_d$ gives (2), whose necessity follows by doubling. $\square$

The [integer checks](verify_linear_rows.py) include the local equations, the phase update through a repetition and the timing for the third cell. The proof does not claim that all possible offsets of an older river lie in (1).
