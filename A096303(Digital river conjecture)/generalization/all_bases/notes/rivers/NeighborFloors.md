# Coefficients before and after a repeated clock

**Status.** A proof candidate with [integer tests](verify_neighbor_floors.py). It covers the last nonzero labels in bases 15 and 22, and the label with negative representative 3 in base 16. All arguments concern arbitrary starting heights and arbitrary fixed nonnegative integer drifts.

For $D=b-1=2^\alpha m$, with $m$ odd, put $T_e(n)=n+s_b(n)+e$. Two permitted starts are nonnegative integers $x,y$ with $x+e,y+e>0$.

**Theorem.** In bases 15 and 22 the trajectories meet at possibly different iteration counts if and only if $x+e$ and $y+e$ are on the same doubling cycle modulo $m$. In base 16 the same assertion holds on the label whose negative lift has least representative 3.

Necessity follows by reduction modulo $m$. For sufficiency we use [AlignedZero](../../../zero_cycle/notes/AlignedZero.md) on the zero label and [FiveSteps](FiveSteps.md) and [OrbitWindows](OrbitWindows.md) on the previously certified labels. These leave the three cases below within the stated scope.

## 1. The finite data

Use the negative stable lift and number its phases in doubling order starting at the least representative $d_0$. Let $\ell$ be its period, $G=\gcd(\ell,b^4)$, and index the groups by the phase index modulo $G$. Here $G$ is also the full part of $\ell$ supported on the prime divisors of $b$. Denote by $c_i,g_i$ the first coefficient without a linear bound on exact peaks and the first coefficient of the line of slope $b$ in group $i$. We supply floors $a_i\le c_i$, a common early coefficient $C$, and the following data.

| $b$ | $d_0$ | $\ell$ | $C$ | Floors in order | Groups certified at their floors | Lower bounds on $g_i$ |
|---:|---:|---:|---:|---|---|---|
| 15 | 6 | 3 | 1 | $1,1,0$ | all | $6,7,7$ |
| 16 | 3 | 4 | 1 | $1,0,0,1$ | all | 7 throughout |
| 22 | 5 | 6 | 2 | $1,1$ | 1 | 12 throughout |

The clock tests are those of [ShortCarry](ShortCarry.md) on each group, with $M=b^4$, $\Gamma=4D+\lfloor b/3\rfloor$, $E=b^2$, and $b$ recovery steps. Use the upper test at $a_i-1$, the early condition at $C$, and also the early condition at each listed smaller floor. All matched removals preserve the group as in OrbitWindows. The full-cycle recovery tests use the cutoff $Dk<b^4$ of ShortCarry, followed by the reverse potential of size $b^3$ and (8) of [BlockPotentials](../comparison/BlockPotentials.md) with $A=\min_i a_i$. This last choice gives the largest factor $r^A$ among the lower comparisons. In particular $c=\min_i c_i=\min_i a_i=C-1$ in each case. We do not need the exact value of $c_0$ at base 22.

The forward potential has size $b^4$. In base 15 use three separate tables, one for each initial phase $i$. Since $\ell\mid b$, at slot $u$ in a row of $b$ clocks the phase index must be $i+u\bmod\ell$. Thus it suffices to test precisely those edges in (2) of BlockPotentials, including at an entry partway through a row. The next slot has the required successor phase, and every new row starts at phase $i$. The comparison for large downward jumps retains (3) of that note in full. The proof of its potential inequality and speed bound is unchanged. The other two cases use all phases in the same table.

## 2. A bound over a short part of the clock

Let $P=b^h$ and $Q=P/b$. On each fixed group study nonnegative portions of
$$
        x(t+1)=x(t)+s_b(x(t))+a-s_b(t),\qquad
                 x(t)-t+a-1\equiv2^t p\pmod D .
$$
For a floor $a_0'$ and integers $p_*,u,v$ assume $c_i\ge a_0'$, $g_i\ge a_0'+p_*$ and $a\le a_0'+u$. We will exclude a hit of $P$ by clock $vQ+o(P)$ from any entry of size at most $Q+o(P)$. Each row below gives one such exclusion. The last column rounds the upper fraction of $P$ up in units of $10^{-6}$.

| Base | $p_*$ | $u$ | $v$ | Mesh order | Upper fraction in millionths |
|---:|---:|---:|---:|---:|---:|
| 15 | 6 | 1 | 3 | 3 | 382223 |
| 15 | 5 | 2 | 2 | 3 | 560001 |
| 15 | 6 | 2 | 3 | 3 | 600593 |
| 15 | 7 | 3 | 2 | 3 | 560001 |
| 16 | 7 | 3 | 3 | 4 | 593781 |
| 22 | 11 | 4 | 4 | 3 | 590910 |

Indeed for each $z\in\{.40,.75,.85,.97\}$ set $L_z=\sum_{j=0}^D z^j$ and let $V_z$ be the cumulative digit mass with weights $z^j/L_z$. The increment estimate of [BernoulliLines](../comparison/BernoulliLines.md) for a record limit $f$ gives
$$
 V_z(f(t_2))-V_z(f(t_1))
 \le z^{-u}\max(1,L_z z^{p_*})\big(V_z(t_2)-V_z(t_1)\big).
$$
Exponents at most zero use the floor. At exponent one use the indicated speed bound. At higher exponents use the lower coefficient $b^j/2$ of [FastLines](../comparison/FastLines.md) for $j\ge2$. The test $L_z z^{\lfloor b^2/2\rfloor-\lceil b/3\rceil-p_*}<1$ suffices at $j=2$ and all subsequent increments exceed this power of $z$ in the exponent.

Start at $1/b$ and divide $[0,v/b]$ into cells of length $b^{-k}$ at mesh order $k$. On each cell take the smallest of the four upper bounds obtained by adding the indicated increment allowance in mass coordinates and inverting. As in FiveSteps, Section 2, round the height up on the grid of mesh $b^{-8}$. The mass of the time cell is the product of its $k$ digit weights. The entire calculation uses integer units with the common depth-eight denominator for each weight. The strict gap below one gives the claimed exclusions by compactness, allowing the vanishing errors in both coordinates. A portion entering late is extended constantly to its left and a portion stopping at a hit is extended constantly to its right.

## 3. Application to the blocks

In base 16 apply the four-block proof of [WeightedBridge](WeightedBridge.md) with $\Delta=1$. The fifth row of Section 2 supplies its early exclusion (5), including at the common coefficient on smaller scales. In base 22 use [LaunchRectangles](LaunchRectangles.md) with $N=2$, $W=1$ and $\Delta=1$. Its exclusion (8) for $1\le j\le3$ follows from the last row. Both groups cannot be uncertified. In these applications the weight in the original criterion is used for the early exclusions and finite table. The strict speed gaps needed in the endpoint arguments hold directly from Section 1. For the fixed fast pivots use FiveSteps, Section 1, since even $c+D-1\ge b-2$.

In base 15 the common early table at $C$ follows from the first row with $a_0'=0$, using the projection of WeightedBridge, Section 2. All phases have the early exit at their exact threshold by Section 1. The endpoint alternative at these thresholds therefore holds by WeightedBridge, Section 3, since each $g_i>c_i$. Use its four-block proof with the same fast-pivot substitution. Only the exclusion of a second early repetition and the treatment of the right entrance in blocks 2 and 1 need to be changed.

In block $j\in\{2,1\}$ the coefficient is $C+j$. If a repetition occurs from group $i$, the normalized phase immediately after it lies in group $i+1$ with indices taken modulo three. Indeed the repetition doubles the phase without advancing the clock. A sign change without repetition preserves the normalized phase. Put
$$
                  q=C+j-c_{i+1}.
$$
From the right entrance of depth at most $Q+O_b(h)$ or following any earlier reset, no such repetition can occur by $qQ+h^3$. On the last nonnegative portion use the row of Section 2 with
$$
              p_*=(6,7,7)_i-c_i,\qquad
              u=C+2-c_i,\qquad v=C+2-c_{i+1}.
$$
These are exactly rows two through four, in order. The floor is $a_0'=c_i$. The argument allows the later entry of size $O_b(h)$ after a sign change. The held input and tentative output clocks differ by one, absorbed in the allowance.

For the last repetition later than this bound, remove $qQ$ in time on the subsequent nonnegative portions. Their coefficient is now $c_{i+1}$, and each entry from a reset or sign change is delayed by at least $h^3$ on the translated clock. The late bound of [ExactFloor](../comparison/ExactFloor.md) gives terminal depth $O_b(h)$, with the usual small arrival if the last input is negative. The left entrance in block 2 forces the first hold before $Q$, and in block 1 by $Q/b$, as in WeightedBridge. Any second hold falls under the exclusion and delayed bound just proved. Its delayed comparison and the two final entrances therefore apply verbatim. In all three cases the [unequal-time placement](PhaseBridge.md) merges the finite early table at every fixed drift. $\square$

## 4. Reproduction

Run `python -B verify_neighbor_floors.py` in this directory. The [clock program](orbit_words.c) uses role 3 for the recovery range ending at $b^4$. In the [potential program](../comparison/block_potentials.c) the direction codes 0 and 1 retain their original meanings and $2+i$ denotes a forward table starting at phase $i$ when $\ell\mid b$. Neither the phase separation nor the subdivision makes a statistical assumption about the physical starting values.
