# A recursion after the release at clock $R$

Use the notation of [LagThreshold, Section 6](LagThreshold.md),
$$
 B=b^N,\qquad R=B/b,\qquad E=b^{N-m},\qquad Q=E/b,
                  \qquad D=b-1,\qquad s=s_b .
$$
Use a nonzero stable doubling cycle, a minimal rotation orbit $\mathcal P$ of size $u$, its first exact coefficient $c$, and $c+2\le C$. For the displaced inputs in the persistence range, the signed $c+2$ path $z$ satisfies
$$
                         |z(R+Q)|=O_b(N).                            \tag{1}
$$
The argument below needs only (1) and the prescribed phases. In particular no assumptions on the trajectory before this cut are needed. We first fix the sufficiently large base. All statements about typical orders have natural density one in $N$ at this base, simultaneously for every phase and every $m$ in any specified finite range.

At a fixed $R$ let $X(t)=z(R+t)$, $0\le t\le (b-1)R$. On this interval the signed coefficient is $c+1$, the signed order is $N+1$, and we write $p$ for the phase at $t=0$. For $j\ge1$ put $U_j=b^j$. Write $p_j=2^{U_j}p$ for the tag at relative clock $U_j$. These phases are in the same orbit at all the scales used below.

We obtain three facts.

* A high arrival at $B$ identifies a **first successful power** after the release. Its continuation only depends on that power and the phase. Each earlier failed test moves the clock up by one power.
* Once a power succeeds, the successive deficits decrease by a factor $b$ to leading order for any fixed number of steps, each on a shorter interval. This part holds for typical orders.
* For two adjacent possibilities for the first successful power, their ordinary continuations at the larger clock reduce to **one** signed $c+1$ transfer from the canonical larger deficit. This gives an explicit identification test over a union of scales.

## 1. The canonical states and the first success

For any large $j$ let $V=U_{j-1}$. At clock $U_j$ use the following state $C_j(q)$ of tag $q\in\mathcal P$. Take the exact ordinary comparison at $c$ through clock $(b-1)V$, with the continuing record of [FirstUnitCoefficient](FirstUnitCoefficient.md) for tag $q$ there. Retain its actual deadline position, including the steps after an early hit. Thus
$$
                     C_j(q)=U_j-V+O_b(j),\qquad
                     C_j(q)-U_j+c\equiv q\bmod D.                  \tag{2}
$$
The congruence follows since $V\equiv1\bmod D$. The continuing record exists at this cut by using a sufficiently large witness of the appropriate phase continued through successive $V$-cells. All the starting rotations are available by [RecordLaunches](RecordLaunches.md), and the first cut on any such successful path is continuing for sufficiently large $V$. The uniqueness for a fixed tag follows from the record and deterministic steps to the deadline.

Delaying the comparison by $V$ clocks gives an ordinary $c+1$ witness for the high miss
$$
                    \mathcal C_j(q)=[U_j-1-C_j(q)]                 \tag{3}
$$
at $U_j$. Indeed $s(V+i)=1+s(i)$ on the needed inputs, and the cell estimates at $c$ exclude any earlier hit of $U_j$. This witness starts at a clock allowed in the single-cell list with polynomial entry height. In particular $\mathcal C_j(q)\in\mathcal H_{1,j}$ in [LinearClasses](../rivers/LinearClasses.md).

Use $J=\lfloor b\omega/100\rfloor$ from that note. For (1), test the successive powers
$$
                         V=Q,bQ,\ldots,R .
$$
At a test let $d=b-1$ for $V<b^{N-1}$ and $d=b-2$ for $V=R$. In the first case the end time is $bV$, and in the second it is $(b-1)R$. If $X(V)\le JV/b$, the following are the only choices:
$$
 \begin{array}{ll}
 \text{small:}& X((d+1)V)\le (3+3\Delta)V+O_b(N),\\
 \text{continuing:}&X((d+1)V)=dV+O_b(N),
                  \quad\text{fixed by the deadline tag}.
 \end{array}                                                        \tag{4}
$$
Here $\Delta=C-a_0$. In the continuing case and $V=U_{j-1}<R$, the output is exactly $C_j(p_j)$.

To prove (4) remove $V$ from the clock. On the last nonnegative portion the coefficient becomes $c$ by exact addition of this prefix. Its entry height is at most $JV/b$ by the starting condition or an $O_b(N)$ crossing. Apply [LinearClasses, Section 1](../rivers/LinearClasses.md). The small bound is automatic on a negative endpoint. The negative part stays inside the chart. Complementing the clock below $dV$, its deficit has decreasing upper coefficient $d-c-D(N+1-\log_b V)$ since $s(dV-1)=d-1+D\log_b V$. Thus the fixed-base reverse bound of [AnyStride](AnyStride.md) applies from the incoming $O_b(N)$ deficit or any fresh one of that size. This proves the same bound on a negative endpoint. The positive-side cell estimates exclude leaving the upper chart.

Condition (1) supplies the first test. Since $\Delta=o(J)$, a small result before the last test qualifies for the next one. Stop at the first continuing result. If there is none we get $z(B)\le(3+3\Delta)R+O_b(N)<JR$. Therefore for every $z(B)\ge JR$ at least one test has succeeded. The same clock and tag on the first success imply the same remaining trajectory, including later signed transfers. In particular the classification accounts for all paths with $z(B)\ge JR$ even when their initial $m$ differ.

## 2. A decreasing sequence of lag scales

Take $V=U_{j-1}<R$ at the first success. Put $W_0=bV$, $V_0=V$, and define recursively
$$
                     W_{i+1}=W_i+V_i,\qquad V_{i+1}=V_i/b .
$$
For each fixed $d_*\ge1$, at typical orders we have for $0\le i\le d_*$
$$
              X(W_i)=W_i-bV_i+C_{j-i}(2^{W_i}p)
                       = W_i-V_i+O_b(N).                           \tag{5}
$$
The statement holds for all choices of $m$ in a fixed finite set and all first successes with $V<R$. It permits $d_*$ to depend on the fixed base. The clocks approach $bV+bV/(b-1)$ from below, and all the displayed clocks are below $(b-1)R$.

For the proof start with $i=0$, which is (4). At $W_i$ subtract $W_i$ from time and position. This pivot has order $\log_b V_i+1$, since $W_i/(bV_i)$ is a repunit. On the next $V_i$ clocks the translated rule until the target $V_i$ is the exact signed $c+1$ transfer of that order. The incoming height in this coordinate is $-V_i+O_b(N)$. The globally positive state stays in the chart by the next argument. The origin shift keeps the prescribed orbit, with phase $2^{W_i}p$.

Apply [TypicalLaunches, Section 4](TypicalLaunches.md) with its $B=V_i$, $R_0=V_i/b$. All such displacements are in its fixed positive allowance. The transfer first hits zero with the single speed-$b$ record at $b+c-1$, and after the ensuing change of clock its ordinary $c$ comparison succeeds for typical orders. The result at clock $V_i$ is precisely the canonical deadline value $C_{j-i-1}(2^{W_{i+1}}p)$ in these translated coordinates. That note also excludes any earlier attainment of the local target $V_i$. Adding back $W_i$ proves the next case of (5). Each required order differs from $N$ by a fixed integer at fixed $b,m,i$. Intersecting finitely many translates of the density-one set proves the simultaneous conclusion.

In particular a successful launch cannot be treated as keeping the same delay $V$ on these successive shorter intervals. Its delay at the last displayed clock is $b^{-d_*}V+O_b(N)$. This statement alone controls no larger interval beyond those clocks.

## 3. An exact comparison of adjacent launch choices

Use the regular signed $c+1$ transfer $G_j$ of [LargeDeficits](LargeDeficits.md), with the record (3). For a phase $p$ define $L_j(p)$ to be its **actual deadline position** from the following starting data. Use signed order $j$, coefficient $c+1$, initial clock zero and position
$$
                              C_j(p)-U_j.                            \tag{6}
$$
Run up to $U_j$. A first hit by that clock is recorded as usual. When needed, continue the ordinary rule for a bounded number of steps above $U_j$ to specify the actual deadline value. The initial phase is $p$, and the tag at $U_j$ is $p_j$.

For typical orders $j$ the calculation from (6) satisfies
$$
                  x(U_{j-1})= C_{j-1}(p_{j-1}).                     \tag{7}
$$
Indeed this is precisely TypicalLaunches, Section 4, with $B=U_{j-1}$. Thus on $[U_{j-1},U_j]$ this path is **identical** to the ordinary continuation from a first success at $U_{j-1}$. This includes the case $X$ in Section 1, whose signed order at zero in relative time was larger. In these coordinates the position is already at least $U_{j-1}/2$ at the left endpoint. It cannot drop by half of $U_{j-1}$ over this interval, by the decreasing-clock bound on the complement below $U_j$ in [AnyStride](AnyStride.md). If a hit of $U_j$ occurs, its lead and overshoot are bounded by [FirstUnitCoefficient, Section 1](FirstUnitCoefficient.md) on the nonnegative portion that started with polynomial height in the preceding cell. The subsequent bounded steps stay positive. All positions therefore use just the ordinary update. The signed order at zero no longer matters.

When all the cuts $U_{j-1},2U_{j-1},\ldots,bU_{j-1}$ of this path are high, (7) yields the exact record identity
$$
     G_j\big(\mathcal C_j(p)\big)
                    = G_{j-1}^{\,b-1}\big(\mathcal C_{j-1}(p_{j-1})\big).
                                                                         \tag{8}
$$
The right-hand side represents the first hit or the relative deficit, with the same target tag as on the left. The transition from cut one is allowed since (7) is itself a single-cell record and the signed formula is regular at every positive multiple $r U_{j-1}$ with $1\le r<b$. All remaining projections use the polynomial-height nonnegative portion from TypicalLaunches or a later crossing. If a subcut is low, (7) and the ordinary continuation still determine $L_j$, without the high-record formula (8).

Compare now two candidate first successes at $U_{j-1}$ and $U_j$ with the same phase $p$ at the origin of $X$. At clock $U_j$ their respective heights are $L_j(p)$ and $C_j(p_j)$. They have joined by that clock exactly when
$$
                           L_j(p)= C_j(p_j).                        \tag{9}
$$
Equivalently the transfer on the left of (8) has record $\mathcal C_j(p_j)$, whether or not the intermediate smaller cuts were high. A hit of $U_j$ with bounded lead cannot give the canonical miss position after its bounded remaining steps. In particular (9) tests one order and one canonical input per phase. It does not require separately following all the larger-order releases to this point.

## 4. A count over the first successful powers

Suppose $1\le m\le M$ with fixed $M\ge2$ at the given base. Adjacent successes in Section 3 concern the full tests $V<R$ of Section 1. Define
$$
        A_j=\#\{p\in\mathcal P:L_j(p)\ne C_j(2^{U_j}p)\}.
$$
Over all the starts under consideration, for typical $N$ the number of distinct outcomes at $B$ satisfying $z(B)\ge JR$ is bounded by
$$
                         2u+\sum_{j=N-M+1}^{N-1} A_j .              \tag{10}
$$
One term $u$ covers the success at the final shortened test. For each phase list all the possible full success clocks, among $U_{N-M},\ldots,U_{N-1}$, and continue each canonical state to $B$. Even a clock not realized by a first success may be included. The continuations stay in the chart by the ordinary upper cell estimates and the fixed-base bound on decreases, as in Section 3. A neighboring pair satisfying (9) has the same endpoint. Thus the number of distinct endpoints in this list is at most one plus the number of failed identifications. Summing over the phases proves (10).

There is a stronger count that discards low paths. Put $K=\lfloor J/20\rfloor$ and let $A'_j$ count the phases in $A_j$ for which the first $K$ cuts at mesh $U_{j-1}$ starting with (7) are high. Then (10) holds with $A'_j$ in place of $A_j$.

Indeed, count the full candidate clocks in **decreasing** order, retaining only distinct terminal positions above the stated lower threshold. At the step introducing the candidate at $U_{j-1}$, an equality (9) is already a duplicate. If there is a low index $a\le K$ after (7), write $V=U_{j-1}$ and remove position $(a-1)V$ and clock $aV$. The exact comparison on the last nonnegative portion has coefficient $c$, with initial height at most $JV/b$ and remaining horizon $(b-a)V$. By LinearClasses, Section 1, its continuing case gives exactly $C_j(p_j)$ after restoring the position prefix. To check the actual deadline value, the terminal position pivot $(b-1)V$ has order $j-1$, the last inputs in the translated comparison fit below $(b-a+1)V$, and the tag at the deadline is unchanged. Thus the bounded steps after a first hit of the translated pivot agree with those giving (2). The small case gives
$$
                   X(U_j)\le(a+2+3\Delta)V+O_b(N)<JV .
$$
Consequently (4) applies starting at $U_j$. A later continuation joins one of the already considered candidates, and otherwise the final arrival is below $JR$. This proves the stronger count.

There is a limitation even on this identification method. If (9) holds for **all** phases at a typical order $j$, the regular transfer sends $\mathcal C_j(q)$ to the next canonical state for every $q$. Thus at the next typical order $j+1$ with (7), the $b$ subcuts from that equation onward are all high. Each transition has the same signed formula as the regular one. In particular the final deficit is $U_{j-1}+O_b(j)$, whereas $\mathcal C_{j+1}$ has deficit $U_j+O_b(j)$. Hence $A'_{j+1}=u$. More generally,
$$
                        A'_{j+1}\ge u-(b-1)A_j                     \tag{11}
$$
at these orders. Indeed, among the $b-1$ regular transitions, the set of possible initial phases hitting a failed identification at a specified step has size $A_j$ because multiplication by $2^{U_j}$ permutes the orbit. Every phase avoiding all these sets gives the same discrepancy of scales at the end. This uses that the initial record is a miss and an actual transition giving a canonical miss has no earlier hit. The positive-side upper and reverse bounds in LinearClasses justify the successive matched cuts.

Thus the recursion isolates the effect of one extra transfer. It has not bounded the total number of surviving distinct endpoints by $o(Mu)$. Later reconnections, and the later use of low arrivals $z(B)<JR$, are separate issues. In particular this does not by itself remove the factor $b/\log b$ in [LogarithmicCount](../rivers/LogarithmicCount.md).

The [integer checks](verify_one_gap_recursion.py) test the changing carry orders, the delayed coefficients, the two ways of continuing a canonical state, and the adjacent-interface count. No sample is used to infer a density-one statement.
