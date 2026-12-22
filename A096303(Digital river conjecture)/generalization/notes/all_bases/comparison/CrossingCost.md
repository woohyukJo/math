# Computing critical speeds by a weighted crossing cost

Use the increasing comparison
$$
 x'\le F(x)+a-s(t),\qquad t=qi,\qquad F(x)=x+s_b(x),
$$
where $s=s_b$, $D=b-1$, and the phase restrictions are those of [CriticalSpeed](CriticalSpeed.md), Section 5. The exact rule is included. We measure speed using the clock $t$ rather than the number of updates.

**Theorem.** In the following cases the fastest speed at the first coefficient admitting a nonzero record limit from zero is exactly 1 for the exact comparison.

| Base | $q$ | Comparison phases | Critical coefficient |
|---:|---:|---|---:|
|6|1|$1,4$ modulo 5|1|
|7|1|$1,2$ modulo 3|1|
|10|1|$6$ modulo 9|0|
|10|1|$3$ modulo 9|1|
|10|2|$1,4,7$ modulo 9|2|
|10|2|$2,5,8$ modulo 9|3|

The threshold proofs and references are in [DepartureTimes](DepartureTimes.md), Section 4. Their exits reach $P=b^h$ by clock $P$ from a bounded start for every large $h$. This already gives a critical speed of at least 1. CriticalSpeed shows that the fastest speed must be a power of $b$, and that the whole line of that speed is attainable in a scaling limit. We need only rule out reaching $bP-o(P)$ by clock $P$ from $o(P)$.

The proof below uses a two-digit scalar calculation in each of the three bases. It does not enumerate any orbits of unbounded length. The conclusion concerns the maximum speed as defined in CriticalSpeed, without an assertion that every initial point attains it.

## 1. A cost for passing a level

Fix $0<r<1$ and put
$$
 L=1+r+\cdots+r^D,\quad w(t)=r^{s(t)},\quad
 G(j)=j+{\bf1}_{j\equiv1\bmod D}\quad(j\ge1).
$$
Here $G$ concerns jump lengths. Define
$$
 C(0)=0,\qquad
 C(y)=\min_{0\le x<y}\left(C(x)+r^{s(x)+1-G(y-x)}\right). \tag{1}
$$
This is nondecreasing: a term for $y+1$ with $x<y$ is at least its counterpart at $y$, and the term with $x=y$ is greater than $C(y)$. Also
$$
 0\le C(y+1)-C(y)\le r^{-1}w(y).
$$
For $q=1$ the full permitted increase $s(x)+a-s(t)$ is never $1\bmod D$ on any of the phases in the table. Indeed this would imply $x-t+a-1=0$ modulo the odd part of $D$. Thus an actual positive jump $j$ satisfies $G(j)\le s(x)+a-s(t)$, including for an upper comparison. Consequently
$$
 C(x')-C(x)\le r^{1-a}w(t).
$$
This also holds for nonpositive changes between nonnegative states by monotonicity. For $q=2$ we can use the unrestricted inequality with an extra factor $1/r$ since $G(j)\le j+1$.

Below clock $P$, the available weights sum to $L^h$ for $q=1$ and $L^h/(1+r)$ for the even decimal clock, by separating the last digit. The start at $o(P)$ has cost $o(L^h)$, and changing an endpoint by $o(P)$ changes the cost by $o(L^h)$. For both claims use the single-step bound on $C$ and the fact that any interval of length $m$ has weight $O(m^{\log_b L})$ by two aligned blocks.

For the ordinary clocks $a\le1$. For the even decimal clock we will take $r=7/8$, so $r^{-a}/(1+r)<1$ at $a\le3$. In all cases it will therefore suffice to prove
$$
 C(b^{h+1}-1)\ge (1+\epsilon)L^h \tag{2}
$$
for a positive fixed $\epsilon$.

## 2. A recursive inequality

Write $B_k=C(b^k-1)$ and define
$$
 H(t)=\min\left(r^{-G(t+1)},\ r^{-3}(r^{-t}-1)\right),\qquad
 E_k=\sup_{t\ge0}\big(C(t)-r^{Dk}H(t)\big).
$$
Then
$$
 B_{k+1}\ge L B_k-(L-1)E_k . \tag{3}
$$

To prove this fix $1\le j\le D$, $P=b^k$ and $N=jP$. For $0\le t<P$ we claim
$$
 C(N+t)\ge C(N-1)+r^j\big(C(t)-E_k\big). \tag{4}
$$
At $t=0$ this follows by monotonicity and $E_k\ge0$. Use induction in (1). An input at $N+u$ for $0\le u<t$ works by (4) at $u$, since $s(N+u)=j+s(u)$. For an input $N-d$ with $d\ge1$, its contribution minus $C(N-1)$ is at least $r^{j+Dk}H(t)$, as follows.

* For $d=1$ use $s(N-1)=j-1+Dk$.
* For $d\ge2$ we have $s(N-d)\le j-2+Dk$ by considering the preceding full blocks and the last block without its final point. The cost to get to $N-1$ from $N-d$ is an upper bound on $C(N-1)-C(N-d)$. Subtracting this from the cost to get to $N+t$ gives a lower bound of
  $$
  r^{s(N-d)+1}\left(r^{-G(d+t)}-r^{-G(d-1)}\right)
  \ge r^{j+Dk-3}(r^{-t}-1).
  $$
  Here $G(d+t)\ge d+t$ and $G(d-1)\le d$.

By the definition of $E_k$ this proves (4) also for an input from below $N$. Summing the inequalities at $t=P-1$ over $j=1,\ldots,D$ gives (3).

## 3. Two-digit arithmetic

For $k\ge2$ we have
$$
 E_k\le r^{1-D}+rk . \tag{5}
$$
Indeed the path of jumps of length $D$ costs $r^{1-D}$ for the first jump and at most $r$ for each subsequent jump, since a positive multiple of $D$ has digit sum at least $D$. Using monotonicity gives $C(t)\le r^{1-D}+rt/D$. For $t\ge Dk$, $H(t)\ge r^{-t}$ since $r^{2D}<1-r^3$ for the choices below. Writing $t=Dk+u$, $r^{-u}\ge1+u(1-r)\ge r u/D$, proving (5). Also, for $2\le k\le4$ the supremum need only use $0\le t<6D$: at $t=6D$ we have $r^{1-D}+6r-r^{-2D}<0$ in the bound for $C(t)-r^{Dk}H(t)$, and it remains negative thereafter by the same increment estimate.

Here are lower bounds rounded down for $B_2$, upper bounds rounded up for $E_2,E_3,E_4$, and the indices at which the latter maxima occur. In a tie only one index is given.

| $b$ | $r$ | $B_2$ lower | $E_2$ | $E_3$ | $E_4$ | Indices |
|---:|---:|---:|---:|---:|---:|---|
|6|$9/11$|6.106|1.83|2.78|3.54|11, 11, 17|
|7|$5/6$|6.699|2.04|2.97|3.73|9, 13, 20|
|10|$7/8$|8.515|2.34|3.23|4.11|13, 21, 30|

For reproducibility the minimizing jumps in (1) are given here. Each row lists $y-x$ in increasing order of the units digit of $y$. For equal minima choose the smallest jump, and put a zero at the origin. The only digit formula required is $s(bu+v)=u+v$ for two digits.

| Base | Leading digit | Minimizing jumps |
|---|---|---|
|6|0|0, 1, 2, 3, 4, 2|
|6|1|3, 4, 4, 5, 5, 7|
|6|2, 4|7, 3, 4, 5, 5, 7|
|6|3, 5|7, 3, 4, 4, 5, 7|
|7|0|0, 1, 2, 3, 4, 5, 3|
|7|1|3, 4, 5, 4, 5, 6, 2|
|7|2, 4, 6|8, 3, 4, 5, 6, 6, 8|
|7|3, 5|3, 4, 4, 4, 5, 6, 2|
|10|0|0, 1, 2, 3, 4, 5, 6, 7, 4, 4|
|10|1|5, 6, 6, 4, 5, 6, 7, 8, 9, 10|
|10|2, 4, 6, 8|11, 3, 4, 5, 6, 7, 8, 9, 9, 11|
|10|3, 5, 7, 9|3, 4, 5, 6, 5, 6, 7, 8, 9, 10|

One way to check a row is to start at the indicated jump $d$ for $y$, obtaining $U=C(y-d)+r^{s(y-d)+1-G(d)}$. For the other jumps $i=1,\ldots,y$ compare $C(y-i)+r^{s(y-i)+1-G(i)}$ with $U$. One may stop once $r^{2D+1-i}>U$, since $s(y-i)\le2D$. For example in base six, $C(1)=C(2)=r^{-1}$, $C(3)=r^{-2}$, $C(4)=r^{-3}$, $C(5)=r^{-2}+r^2$. Use the exact fractions in subsequent comparisons. For the three maxima subtract $r^{Dk}H(t)$ from these same two-digit values for $t<6D$.

Dividing (3) by $L^k$ and summing, for $h\ge4$ we obtain
$$
 \frac{B_{h+1}}{L^h}\ge
 \frac{B_2}{L}-(L-1)\sum_{k=2}^4\frac{E_k}{L^k}
 -L^{-4}\left(r^{1-D}+5r+\frac{r}{L-1}\right).
$$
The final term is the sum of the bounds from (5) for $k\ge5$. Substitution of the table gives a right side greater than $1.019,1.008,1.014$ respectively. This proves (2), and hence the theorem. $\square$

## 4. A consequence for exits

For a comparison in the table starting at clock zero with a fixed eligible input for the cited exit, the first attainment of $P$ has clock value $P+o(P)$ as $P=b^h\to\infty$. Indeed it occurs at or before clock $P$ by the exit estimate. If it occurred by $(1-\delta)P$ infinitely often for some fixed $\delta>0$, stop at the exit. A record limit at the critical coefficient would reach 1 by time $1-\delta$, contrary to the speed bound of 1. This conclusion is about the time of the first exit. It does not require uniqueness of the whole limiting path.

## 5. Excluding an early crossing in base six at coefficients 3 and 4

We need a different cut of the same cost sum. In base six, for **any nonzero phase**, $a\le4$ and initial value $o(P)$, a trajectory cannot reach $6P$ by the clock
$$
 (1/2+1/36)P
$$
for all sufficiently large $P=6^h$. An arbitrary starting clock up to that cut is allowed.

Indeed take $r=8/9$ in (1). The same two-digit check gives $B_2>5.881$, and $E_2<1.60$, $E_3<2.22$, $E_4<2.90$, with maxima at $8,16,22$. The six rows of minimizing jumps are
$$
 \begin{array}{c|rrrrrr}
 0&0&1&2&3&4&5\\
 1&6&7&8&4&5&7\\
 2,4&7&8&9&10&5&7\\
 3,5&7&8&9&10&5&8
 \end{array}
$$
For these three maxima check $0\le t<35$. For $t\ge35$ we have $H(t)\ge r^{-t}$, and the estimate $r^{-4}+rt/5-r^{5k-t}$ decreases for $k=2,3,4$, starting below zero for the first two and below 2 for the third. For the tail $k\ge5$, (5) still holds: $r^{25}<1-r^3$ and $r^{-u}\ge ru/5$ for $u\ge0$ because $e\log(9/8)>r/5$. Summation in (3) gives $B_{h+1}>0.89 L^h$. Thus the total clock weight needed to reach the target is at least $(0.89 r^3-o(1))L^h$.

The available mass through the indicated time is at most
$$
 \left(\frac{1+r+r^2}{L}+\frac{r^3}{L^2}\right)L^h+1 .
$$
The first three leading digits cover the first half. The next $P/36$ clocks have leading digits $30$ in base six. The displayed coefficient is less than $0.622$, whereas $0.89r^3>0.625$. This proves the additional exclusion. $\square$
