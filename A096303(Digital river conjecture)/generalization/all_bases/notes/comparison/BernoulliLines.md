# Sharp bounds for record limits from the lines they admit

**Status.** Hand proof candidate at every fixed integer base $b\ge2$. This is a theorem about scaled comparisons. It does not impose a distribution on the starts of physical rivers.

Write $D=b-1$, $s=s_b$, $F(x)=x+s(x)$. With $a$ an integer use either
$$
       x(t+1)=F(x(t))+a-s(t)
       \qquad\text{or}\qquad
       x(t+1)\le F(x(t))+a-s(t) .                                   \tag{1}
$$
Keep the choice of rule fixed, with nonnegative integer clocks and states. One may impose any one of the phase conventions of [CriticalSpeed](CriticalSpeed.md) for unit stride. In particular we may restrict to a minimal rotation orbit of the stable lifts, requiring $x(t)-t+a-1\equiv 2^t p\bmod D$ with $p$ in that orbit. Throughout the proof we need only that the phase convention persists under the two prefix removals there. The unrestricted comparison is included.

Use **record limits** $f$ as in CriticalSpeed. Divide time and the running maximum of the state by $P=b^h$ and take a uniform limit on a fixed compact clock interval as $h\to\infty$. Entry and stopping times may vary, with constant extensions, and the first height is $O(P)$. These limits are continuous and nondecreasing by [LinearComparison](LinearComparison.md). In the exact case the states themselves have the same limits.

Let $\mathcal L$ be the set of integer pairs $(c,v)$ for which a record limit at coefficient $c$ is the line $b^v t$ on $[0,1]$, with the chosen rule and phases. Restriction and a fixed change of the scaling power show that it suffices to have the line from zero on any interval of positive length. These are scaled limits of finite trajectories. No one infinite trajectory is required.

## 1. Statement

For $\lambda>0$ put
$$
     r=e^{-\lambda},\qquad L=\sum_{i=0}^{D}r^i.
$$
Give each interval $[j b^{-n},(j+1)b^{-n}]$, $j\ge0$, mass
$$
                         L^{-n} r^{s(j)} .                          \tag{2}
$$
Here $n$ may be any integer. The subdivision rule gives a consistent locally finite measure $\mu$. There are no atoms since $L>1$. Equivalently on $[0,1]$ these are independent digits with probabilities $r^i/L$. Put $V(x)=\mu([0,x])$. Then $V$ is an increasing homeomorphism of $[0,\infty)$ onto itself, and
$$
              V(bx)=LV(x),\qquad
              V(j+y)-V(j)=r^{s(j)}V(y)\quad(0\le y\le1).
$$

**Theorem.** For any record limit $f$ at coefficient $a$, the function $V\circ f\circ V^{-1}$ is Lipschitz. Almost everywhere its derivative lies in the following set:
$$
             \boxed{\quad\{0\}\ \cup\
                \{e^{\lambda(a-c)}L^v:(c,v)\in\mathcal L\}.\quad}    \tag{3}
$$
Consequently for any $t_1<t_2$ in the domain,
$$
 \boxed{\quad
     V(f(t_2))-V(f(t_1))
     \le e^{\lambda a}\max_{(c,v)\in\mathcal L}
                     \big(L^v e^{-\lambda c}\big)
                    \big(V(t_2)-V(t_1)\big).
     \quad}                                                         \tag{4}
$$
The maximum is finite and is the best constant simultaneously over all $a$, all permitted records and all time intervals, after the factor $e^{\lambda a}$ is removed. A line realizes it. The upper and exact rules need not have the same set of lines.

The affine intervals in [CriticalSpeed, Section 3](CriticalSpeed.md) need only be dense in the regions of increase. Merely summing their increments would require a full-measure assertion, particularly delicate since (2) is singular for $\lambda>0$. We first prove absolute continuity **in the new coordinate**, then extract a line at a positive derivative. In particular (4) has no error term, no asymptotic lower bound on the base and no restriction on $\lambda>0$.

## 2. A uniform bound on the weighted ratios

Fix an aligned time interval $I=b^{-n}[i,i+1]$ in the domain, with integer $i\ge0$, and write
$$
                    y(t)=b^n f(b^{-n}(i+t)),\qquad 0\le t\le1 .
$$
Split $[y(0),y(1)]$ among unit cells $[j,j+1]$. In a cell of positive overlap let $J_j\subseteq[0,1]$ denote the overlap translated by $-j$, and put
$$
                         c_j=a+s(j)-s(i).
$$
The ratio of the output mass to the time mass, multiplied by $e^{-\lambda a}$, is
$$
                        \sum_j e^{-\lambda c_j}\mu(J_j).            \tag{5}
$$

Choose an integer $c_-$ so negative that no record limit from zero grows at a coefficient below $c_-$. Such an integer exists by CriticalSpeed, Section 1. Two restrictions hold.

1. On any interval of positive overlap,
$$
                  y(1)-j\le C_b(1+(c_j)_+).                        \tag{6}
$$
To see this use the original scaling power and $Q=P/b^n\to\infty$, first with $n,i,j$ fixed. On the time cell remove $iQ$ in time and $jQ$ in position. For a nonnegative excess over $jQ$ use subadditivity in the position, giving the unrestricted upper inequality at $c_j$. Its entry is at most $Q+o(Q)$ at the left edge, or at most this much at an original entry, since $y(0)<j+1$. A fresh crossing has excess $O(\log P)=o(Q)$ with the cell fixed. There are at most $Q$ steps. The estimate [LinearComparison, (2)](LinearComparison.md) on the portion producing the last record proves (6). A positive increase of the record in the cell is required here and follows from positive overlap.
2. Every terminating fraction $w\in[0,1)$ with $j+w$ **in the interior** of the output interval satisfies
$$
                       c_j+S(w)\ge c_- ,                           \tag{7}
$$
where $S$ is digit sum after clearing the denominator by a power of $b$. Indeed the last time of this level lies strictly inside the clock interval. Its digit sum is at least $s(i)$ in the original normalized coordinates. The level's digit sum is $s(j)+S(w)$. Apply the last passage theorem of CriticalSpeed, Section 2. Alternatively, cross the level in a finer time cell inside $I$ and use the same prefix calculation as in that proof.

By (6) the number of cells having $c_j=c$ is at most $C_b(1+c_+)+2$, since their different integers $j$ are all within this distance from $y(1)$. This bounds the sum of the terms with $c_j>K$ in (5) by a quantity tending uniformly to zero as $K\to\infty$.

For a cell with $c_j<c_-$ decompose $J_j$ up to endpoints into maximal aligned intervals of lengths $b^{-l}$, $l\ge0$. There are at most $2b$ per order, since the parent of a maximal proper interval must meet an endpoint of $J_j$. If such an interval has left endpoint $w$, then
$$
                      S(w)\ge c_--c_j-1 .
$$
Indeed $w+b^{-l-1}$ is strictly inside and has digit sum $S(w)+1$. In particular $Dl\ge c_--c_j-1$. Using (2),
$$
   e^{-\lambda c_j}\mu(J_j)
       \le 2b e^{-\lambda(c_--1)}
           \sum_{l\ge(c_--c_j-1)/D} L^{-l} .                       \tag{8}
$$
Together with (6) this makes the tail with $c_j<-K$ uniformly small as well, even for large $\lambda$.

Thus (5) is bounded by a constant depending only on the fixed data and $\lambda$. We have also proved **concentration on bounded coefficients**. For any $\eta>0$, if (5) is at least $\eta$, some cell with $|c_j|\le K_\eta$ contributes at least $\eta'>0$, with $\eta',K_\eta$ independent of the chosen interval and path.

Approximate an arbitrary clock interval from inside by aligned intervals of one fine mesh. Summing the bounds (5) and passing to the limit proves the asserted Lipschitz property.

## 3. Extracting a strictly increasing comparison

Write $g=V\circ f\circ V^{-1}$. Take any interior point of differentiability $z$ with derivative $\rho>0$. Use the aligned intervals $I_n=b^{-n}[i_n,i_n+1]$ containing $V^{-1}(z)$, breaking a tie either way. They eventually lie inside the clock domain. Set $y_n(t)=b^n f(b^{-n}(i_n+t))$. Differentiability at $z$ gives, uniformly on $0\le t\le1$,
$$
     \frac{V(y_n(t))-V(y_n(0))}{r^{s(i_n)}}
                         =\rho V(t)+o(1).                          \tag{9}
$$
Indeed the length of $V(I_n)$ is $L^{-n}r^{s(i_n)}$, and both endpoints used in the difference lie within this distance of $z$.

By Section 2 some spatial unit cell with index $j_n$ contributes a fixed positive amount to (9). On a subsequence
$$
                 c=a+s(j_n)-s(i_n)
$$
is a fixed integer. The two ends of the overlap in the weighted output of (9), measured from $y_n(0)$ in the units there, have subsequential limits separated by a positive distance. Choose a fixed closed time interval $K\subset(0,1)$ of positive length whose image under $\rho V$ lies strictly between these two limits, with room on both sides. On this interval, after another subsequence,
$$
       y_n(t)-j_n\longrightarrow Y(t)\in(0,1),\qquad
       V(Y(t))=d+\rho r^{s(i_n)-s(j_n)}V(t)
                    =d+\rho e^{\lambda(c-a)}V(t) .                 \tag{10}
$$
Here $d$ is a constant obtained by convergence at one endpoint. This follows from (9) and the translation rule for $V$ inside the cell. The convergence is uniform. By retaining margins we have the same statement on a slightly larger interval, with $Y$ strictly increasing.

We explain why $Y$ on $K$ is a portion of a record limit at the fixed coefficient $c$. For each $n$ select an original approximating path at power $P_n$ so large that $Q_n=P_n/b^n$ tends to infinity, the scaled record error times $b^n$ tends to zero and $(1+\log P_n)/Q_n\to0$. In particular $P_n$ need not increase at any prescribed rate. Remove $i_nQ_n,j_nQ_n$ from time and position. While the translated input lies in $[0,Q_n)$ both digit identities are exact, with the coefficient now $c$. The normalized phase is changed only by an allowed rotation, since $i_nQ_n\equiv s(i_n)$ and $j_nQ_n\equiv s(j_n)\bmod D$ and $Q_n$ is a sufficiently high power.

The true inputs are below the upper edge by the bound on the running maximum. They cannot fall below the lower edge on $K$ for infinitely many $n$. After such a fall the next fresh excess has entry $o(Q_n)$ by the chosen scales. To return to the old maximum it must rise by at least a fixed positive fraction of $Q_n$, since $Y$ is separated from zero. The linear bound at $c$ in (6) applied to this fresh portion requires a fixed positive fraction of $Q_n$ clocks. This would give an interval of constant record of length bounded below on the enlarged interval, contrary to strict increase in (10). An end or a missing start in $K$ is excluded in the same way by the constant extension. This reasoning also works after slightly enlarging $K$ within the margins.

Use those extra margins to start the translated path a little before $K$. Its own running maxima on $K$ converge to $Y$, since the record at the left endpoint of $K$ strictly exceeds the one at the earlier start in the limit. Compactness with constant extensions supplies a record limit on the full clock interval with this restriction. This argument allows arbitrary downward steps of the inequality in (1).

## 4. From an interval of increase to a line

By CriticalSpeed, Section 3, in any open subinterval of the interior of $K$ there is an open interval on which
$$
                  Y(u+t)=y+b^v t
$$
for an integer $v$, with $u,y$ terminating and the interval taken to the right of $u$. The proof there gives terminating origins from the last times of terminating levels. We can also choose a terminating interior clock on its affine interval because its intercept is terminating.

Subtract both prefixes on this line as in CriticalSpeed, Section 4. This gives
$$
                    (c',v)\in\mathcal L,\qquad c'=c+S(y)-S(u).
$$
For clarity, start on the line at a small positive distance from $u$ tending to zero slowly. On any fixed interior segment the original inputs cannot go below the spatial pivot by the same recovery-time argument as in Section 3. Thus the prefix removals are exact after shortening the right end within the aligned cells. The new entry clock and state, after removal and scaling, both tend to zero. A fixed change of scaling extends the limiting line through time one.

For small positive $t$ the measure identities give
$$
 \frac{V(y+b^v t)-V(y)}{V(u+t)-V(u)}
        = r^{S(y)-S(u)}L^v .
$$
Equation (10) gives the same ratio as $\rho e^{\lambda(c-a)}$. Therefore
$$
                   \rho=e^{\lambda(a-c')}L^v ,
$$
proving (3). In fact this proves the assertion at **every** interior point of differentiability with positive derivative.

The set of lines is nonempty by CriticalSpeed, Sections 1 and 4. Each pair satisfies $c'\ge c_-$ and $b^v\le C_b(1+(c')_+)$ by LinearComparison. The expression $L^v e^{-\lambda c'}$ therefore has only finitely many possible pairs above any fixed positive lower bound. Its maximum exists. A real Lipschitz function is the integral of its almost everywhere derivative up to an additive constant. Integrating (3) proves (4), and using $[0,1]$ on a maximizing line proves sharpness. $\square$

## 5. Computing with the bound

Write $c_v$ for the least coefficient of a line of slope $b^v$ if it exists. With the convention that absent terms are omitted, (4) for an entry $o(P)$ reaching $b^k P-o(P)$ by clock $b^jP$ implies
$$
                a\ \ge\ \min_v\big(c_v+(k-j-v)\log L/\lambda\big).
                                                                    \tag{11}
$$
The same conclusion holds when the attainment is earlier and only the running maximum is retained. Since $\log L/\lambda$ varies continuously from infinity to zero, this gives all the corresponding supporting lines of the lower convex envelope of the points $(v,c_v)$. In particular a corner at $v$ gives a speed bound over the whole path at $c_v$ even when $c_v$ is strictly above the first growing coefficient.

This is a way to use coarse lower bounds on the line coefficients in a sharp inequality for arbitrary portions. The statement alone supplies no estimates for the gaps $c_{v+1}-c_v$ and no finite entrance or phase alignment. The [checks](verify_bernoulli_lines.py) test the weights, the two removals and the change of coefficient in (10).
