# Exact inverse images around a carry

**Status.** Hand proof candidate with [integer certificates](verify_centered_cells.py). There are two steps. First we track all inputs that could violate a prescribed lower bound. The finite calculation retains gaps in that set. Second we give a terminal argument for alternating thresholds, which needs an exclusion only in the last block before the terminal table.

Put $D=b-1=2^\alpha m$ with $m$ odd. Let $s=s_b$ be the digit sum, $F(x)=x+s(x)$ and $T_e=F+e$ for a fixed integer $e\ge0$. We use nonnegative starting values with $x+e>0$.

**Theorem.** For each label in the following table, two starts meet, allowing different iteration counts, if and only if $x+e$ and $y+e$ belong to the same doubling cycle modulo $m$. The table uses the least representative $d_0$ of the **negative** stable lift of the label, and $d_{j+1}=2d_j\bmod D$ in doubling order.

| $b$ | $d_0$ | Thresholds in group order | Lower bound on speed-$b$ coefficients |
|---:|---:|---|---:|
| 12 | 1 | $1,2$ | 7 |
| 14 | 1 | $1,1,2,2$ | 8 |
| 16 | 1 | $1,0,1,0$ | 5 |
| 16 | 7 | $1,1,1,1$ | 6 |
| 18 | 1 | $2,2,1,2,2,2,1,2$ | 9 |
| 19 | 2 | $1$ | 9 |
| 49 | 16 | $-3$ | 10 |
| 52 | 17 | $-3,-4$ | 11 |
| 64 | 21 | $-5,-5$ | 15 |
| 78 | 7 | $-1,-1$ | 31 |
| 80 | 1 | $0$ | 31 |
| 90 | 5 | $-1$ | 36 |
| 94 | 11 | $-1,-1$ | 35 |
| 109 | 4 | $-2$ | 47 |

Necessity follows since the shifted residue doubles. For sufficiency write $\ell$ for the period of the lift, $Q=b^3$, $U=\lceil Q/2\rceil$ and $V=\lfloor Q/2\rfloor$. The groups are residue classes of indices modulo $G=\gcd(\ell,Q)$. For the listed cycles $G=\gcd(\ell,b^4)$, so $G$ already contains the full part of $\ell$ supported on primes dividing $b$. It is unchanged at every higher power. Write $c_i$ for the thresholds of [ExactFloor](../comparison/ExactFloor.md) and $g_i$ for the first speed-$b$ line coefficients on these groups. Write $c=\min c_i$, $C=\max c_i$, and use $g$ for the last column.

## 1. What to prove for a single group

Use nonnegative portions of the comparison
$$
 x(t+1)=F(x(t))+A-s(t),\qquad x(t)-t+A-1\equiv d_{p+t}\pmod D .       \tag{1}
$$
The early condition of [WeightedBridge](WeightedBridge.md) requires hits of the target $P=b^h$ by clock $P$ at all sufficiently large orders. From clocks zero or one the first negative output by a fixed clock $I-1$ is allowed instead. For starting clocks up to $I$ and all sufficiently large entries below the target one requires the hit without any preceding negative output.

For each proposed threshold $a_i$ in the table, the upper test of [OrbitWindows](OrbitWindows.md) at $a_i-1$ gives $c_i\ge a_i$. We check the early condition at $a_i$ and at the common maximum. Fixing a sufficiently large input on each progression gives $c_i\le a_i$. Some of the early conditions use the lower words of [ShortCarry](ShortCarry.md) with $\Gamma=4D+\lfloor b/3\rfloor$, $E=b^2$ and $b$ recovery steps. The rest use the criterion proved in Sections 2–5 below.

## 2. The finite inverse test

Choose integers $-U<h_p<V$ for the phases in the group. A cell about $Z=qQ>0$ runs from $Z-U$ to $Z+V$ in time. Denote by $p$ the phase index at the center, using a local index in this section. Set $i=t-Z$ and $y=x-Z$. The required entry and exit inequalities are
$$
          y(-U)\ge -U+h_p,\qquad y(V)\ge V+h_{p+Q}.                  \tag{2}
$$
The right endpoint of one cell is the left endpoint of the next. Only the group under consideration occurs since the centers have separation $Q$.

Let $k=\nu_b(Z)$, the number of trailing zeros in base $b$. For $-Q\le z<Q$ write
$$
 \sigma_k(z)=
 \begin{cases}
 s(z)&z\ge0,\\
 Dk-1-s(-1-z)&z<0 .
 \end{cases}
$$
In this spatial range the exact update is
$$
 y'=y+\sigma_k(y)+A-\sigma_k(i),\qquad
             y-i+A-1\equiv d_{p+i}\pmod D .                         \tag{3}
$$
This is addition above $Z$ and complementation just below it. For $k=3,\ldots,15$ work on the full cell. For $k\ge16$ use just the right half $0\le i\le V$ and form one test for all these orders. In that test use equality at $k=16$ on nonnegative $y$. On negative $y$ allow any output on the next progression greater than or equal to the output at $k=16$.

At $V$ take as unsafe all values on the progression strictly below the right side of (2). Work backwards one clock at a time. Include all values below $-Q$ as unsafe. In $[-Q,Q)$ include the preimage of the next unsafe set under (3), using existence of an allowed unsafe output in the test for $k\ge16$. Leave all values at least $Q$ outside the set. Excursions into this latter range are justified in Section 4. Denote the largest unsafe value at $i$ by $m_i$, temporarily suppressing the phase and order.

The following are the finite requirements.

* On every tested clock, including the endpoint, require
$$
                  m_i\le Q-17D,\qquad m_i-i\le Q-b-1.               \tag{4}
$$
* In each full cell require $m_{-U}<-U+h_p$. On the common right half require $m_j<0$ for $0\le j\le b$.
* For the terminal approach start with the greatest admissible $v= -1-y\le U-h_p-1$ at $i=-U$. Through clocks $u=U-1,U-2,\ldots,0$ use
$$
                              v'=F(v)-A-s(u).                       \tag{5}
$$
Require $0\le v<Q$ until a negative output at some $u>0$.

For the last test any smaller nonnegative initial deficit has the same residue. The update is nondecreasing on a progression of step $D$ within $[0,Q)$, since adding $D$ there produces at most two carries. Thus either the target was reached sooner, or this computation bounds the actual deficit until a hit. The identity (5) uses (3) at negative clock and negative position, where the two order terms cancel.

The [inverse test](centered_cells.c) stores intervals in the current progression. In the nonnegative half the varying term of (3) is $F(y)$. In the negative half it is $F(y+Q)-Q+(k-3)D-1$. Both are nondecreasing on their respective progressions. To invert $F(x)\le w$ start at the last compatible point at most $\min(w,Q-1)$ and step down by $D$ until the inequality holds or the progression is exhausted. Two such searches invert an interval. In the relaxed negative half only the largest unsafe output matters. The lower sentinel $-4Q$ covers all possible outputs below $-Q$ from a tested strip, since the order in a test is at most 16. Intervals are merged only if consecutive or overlapping in the progression.

To obtain the proposals $h_p$ one may start with all shifts $-3b^2$, make one backward pass at orders 3 and 4, and raise each incoming shift to at least $U+1$ plus the larger of the two resulting unsafe maxima. An all-zero proposal is also used. The tests above are repeated with the proposed shifts on both sides. This construction requires no assumption of convergence.

## 3. Recovery at orders at least 16

Suppose a fall below a multiple $W$ of exact order $r\ge16$ occurs on a clock $t<W$ with $W-t\le K+Q$, $K=Dr$. The first deficit at clock $t+1$ is assumed to satisfy
$$
        v=W-1-x(t+1)\le K-2-A-s(W-1-t).                             \tag{6}
$$
In the phase-sensitive version we also use the subtraction of twice the residue described below. We claim that $x(W+j)\ge W$ for some $0\le j\le b$, unless the overall target is reached earlier.

The identities within distance $b^r$ of $W$ give the same recovery rules as in ShortCarry. Below $W$ use (5) with $u=W-1-t$ before the clock reaches $W$. A fresh fall from above gives (6). After that clock a remaining deficit satisfies
$$
                   v'=F(v)+1-K-A+s(j),\qquad t=W+j .               \tag{7}
$$
These identities hold throughout the observation by first crossing. Indeed the first deficit is at most $K+b$, each subsequent absolute change at most $3K+2b$, and
$$
            K+b+1+(K+Q+b)(3K+2b)<b^r .
$$
At $r=16$ the left side is at most $100 b^4$ for $b\ge12$, and each increase of $r$ multiplies it by less than $b$. This also preserves positivity.

**Finite range.** For $K<b^4$ use the interval tests of ShortCarry with the enlarged horizon $K+Q$. On $r_-\le r\le r_+$ take $K_+=Dr_+$ in the horizon and in the injection (6), and $K_-=Dr_-$ in (7). First use the unrestricted prefix maximum. For a refined interval use every starting rotation of the entire cycle and the maximum on the progression. At a possible fall the excess $x(t)-W$ has least residue
$$
                 \rho=(d_{p+t}-u-A)\bmod D .
$$
Since $F(x(t)-W)\ge2\rho$, lower the right side of (6) by $2\rho$. Both endpoints of the order interval give the same residue formulas since $D$ divides every $K$. In particular the successive bounds on $v$ cover all later injections and preserve the residue
$v-u-A+1\equiv-d_{p+t}\pmod D$.
Extending the list by earlier clocks is harmless since every initial rotation is tested. The [clock program](orbit_words.c) bisects as needed and requires a negative deficit by the end of (7).

**Unbounded range.** For $K\ge b^4$ apply [BlockPotentials](../comparison/BlockPotentials.md), (5)–(6), in reverse at $-A$ to the last portion below $W$. Use its notation $r_0=(b-1)/b$, $S(n)=\sum_{j<n}r_0^{s(j)}$, $L=S(b)$, $\epsilon=1/((L-1)(L^2-1))$, with graph height $H_0$ and block size $b^p$. We obtain $v(W)<\beta bK$ by the following strict tests, using $A\ge c$.

For $b<22$ take $p=3$, $\beta=.975$, and choose $n\ge0$, $b^2\le j<b^3$ so that $jb^{n+2}\le K<(j+1)b^{n+2}$. Verify
$$
 (1-\epsilon)S(\lfloor\beta j\rfloor)>
 S(\lceil(j+2)/b\rceil)+r_0^c L^2 S(j+1+b)/H_0 .                  \tag{8}
$$
This is the reverse test in BlockPotentials with the new clock bound $K+Q\le(j+1+b)b^{n+2}$. The initial deficit is at most $K+b$. A terminal deficit of at least $\beta bK$ contains at least $\lfloor\beta j\rfloor b^n$ full blocks.

For $b\ge49$ take $p=2$, $\beta=.990$, and $jb^{n+3}\le K<(j+1)b^{n+3}$ with $b\le j<b^2$. Verify
$$
 (1-\epsilon)S(\lfloor\beta bj\rfloor)>
 S(j+2)+r_0^c L^2 S(j+2)/H_0 .                                    \tag{9}
$$
Indeed the initial upper block count is at most $(j+2)b^{n+1}$. All charged clocks are below $(j+2)b^{n+3}$. A deficit at least $\beta bK$ has at least $\lfloor\beta bj\rfloor b^{n+1}$ full blocks. Division by $H_0 L^{n+1}$ proves the assertion. This is exactly the test of OrbitWindows with allowance one.

In both ranges, for $v<\beta bK$, $0\le j<b$,
$$
            s(v)+1-A+s(j)\le D(3+\log_b K)+1+b/4<(1-\beta)K.
$$
Check the strict inequality at $K=b^4$ and use the decrease of the ratio. Thus $b$ steps suffice in (7).

## 4. Why the inverse tests suffice

Follow (1) until the first hit of $P=b^h$ with $h>16$. At each ordinary step within the tested strip a safe input gives a safe output by construction. In a full cell the left inequality in (2) gives a safe input. At every safe right endpoint we have the next left inequality.

**Large spatial inputs.** Suppose a safe input above the strip, $x\ge Z+Q$, would give an unsafe output. This includes the initial half-cell about $Z=0$. Let $r$ be the highest differing digit position of $x$ and the clock $t=Z+i$, and $W$ the next multiple of $b^r$ above $t$. We have $r\ge3$, $W\le x<P$, $\nu_b(W)=r$, and
$$
 x(t+1)=W+F(x-W)+1+A-Dr+s(W-1-t).                                 \tag{10}
$$
Indeed the two numbers lie in the same parent block of length $b^{r+1}$. On the lower side the clock prefix is one less than the prefix at $W$. On the upper side the digit at $r$ adds without carry.

Either $W=Z$ or $W\ge Z+Q$. In both cases $W+F(x-W)\ge Z+Q$. If $r<16$, (4) therefore forbids the proposed unsafe output. If $r\ge16$, then $W\ge Z+Q$, since negative clocks within a cell are tested only for orders below 16. The unsafe output is below $W$, and (4) gives
$$
 W+1+A-Dr\le x(t+1)\le t+1+Q-b-1 .
$$
Thus $W-t\le Dr+Q$. Formula (10) gives the required injection, including the residue correction. Section 3 now advances to $W+j$ for some $0\le j\le b$ with position at least $W$. This is safe by the right-half test at that new center. No passage across an intervening cell is required. The observations end before the target clock since $P-W\ge b^r$.

**Entering a high cell from the left.** If $k\ge16$, start at $Z-U$ with (2). Either $Z$ is reached already or (5) forces its attainment before the central clock. For $Z=P$ this proves the desired hit. Otherwise, if still at or above $Z$ at its clock, use the safe right half. If there is a fall below $Z$ before that clock, take the first such fall after the attainment. On its input $t$ use (10) with the highest differing digit of $x$ and $t$, giving $W\ge Z$ and $r\ge k$. The output is below $Z$, so $W-t\le Dr+U+b\le Dr+Q$. Section 3 applies again. This includes an input far above $Z$ whose high digits change at a later multiple.

Starting at clock zero or one, the test about zero admits every nonnegative entry. On this first half-cell (3) is used only on nonnegative inputs. A first negative output there is an allowed exception. Subsequently the full tests keep positions at least $Z-Q$ and all recovery observations are positive. The successive observations advance in time, and a recovery with $W<P$ cannot skip the final approach at $P-U$. For the large-start clause take $I=V+1$. From clocks through $V$, sufficiently large starts are above all unsafe values and have no initial negative output by the finite clock cost. At clock $V+1$ the center is $Q$ of order three and a sufficiently large start lies above its tested strip. This proves the early condition.

## 5. The usual physical passage

We have proved the comparison facts in Section 1. For the speed lower bounds use the forward graph of size $b^4$ below base 22 and the [ordered potential](../comparison/OrderedCharge.md) for the other rows. The bounds are uniform over the groups of each label.

Use the physical notation $P=b^h$, $Q_1=P/b$, $R_1=P/b^2$ and $H=Dh$. These depend on the height of the placement, whereas $Q=b^3$ in the finite tests is fixed. A hold means that the tentative depth reaches $P$ and the physical clock repeats. Each hold advances the group by one. A comparison between holds keeps its normalized phase.

Except for $(12,1)$ and $(16,1)$ use [WeightedBridge](WeightedBridge.md). At $(14,1),(16,7),(18,1)$ take the digit mesh of [NeighborFloors](NeighborFloors.md), Section 2, with $p_*=g-c$, $u=v=C-c+2$ and mesh orders $4,3,3$ respectively. The final upper fractions are less than $.674,.528,.612$ respectively. This supplies both its early exclusion and the finite hit table. The remaining uses of the speed gap hold directly. In the other rows use the single-weight inequality of WeightedBridge. For all the small bases the fast-pivot bound of [FiveSteps](FiveSteps.md), Section 1, applies at coefficients at least $b-2$ since $c\ge0$. For the large bases use $c+D\ge\lceil b/2\rceil+8$.

## 6. Alternating thresholds

For $(12,1)$ and $(16,1)$ the groups alternate between thresholds $c$ and $C=c+1$. Call them low and high. The following two exclusions suffice. From any nonnegative entry of height at most $Q_1+o(P)$ the comparison cannot reach $P$ under the indicated conditions.

| Coefficient at most | Deadline |
|---|---|
| $C$ | $3Q_1+o(P)$ |
| $C+1$ | $2Q_1+o(P)$ |

At base 12 apply the weight $z=7/9$ with $L_z z^6<1$ and $1-z+z^{-u}(1-z^v)<1-z^b$ for $(u,v)=(1,3),(2,2)$. At base 16 use the same two pairs in the mesh of NeighborFloors with $p_*=5$ and mesh order three. The resulting fractions are less than $.536$ and $.528$. The first exclusion gives the finite table of early first hits at $C$ by WeightedBridge, Section 2. Its projection works from polynomial entry height at any clock.

We use the placement of [PhaseBridge](PhaseBridge.md) and only the last three blocks $2,1,0$ with coefficients $C+2,C+1,C$ in chronological order. The entrance bounds, signed depth $w$ and reset rules are those of WeightedBridge, Section 5. We give the details because an entrance of width $Q_1$ in the terminal block will be used on one particular group.

### 6.1. A delayed launch and a final aligned cut

In a group of threshold $a$ suppose the physical coefficient on an uninterrupted part is $a+d$ with $d=1$ or 2. If this part is present from clock $dR_1$, allowing a hold there as the starting reset and no later hold, then
$$
          w(P)\ge P-O_b(1),\qquad
          w(P-Q_1)\ge P-Q_1-H-o(h).                                 \tag{11}
$$
Use the conclusion at $P$ only when the input at $P-1$ does not already give a small arrival. This is the integer-shift argument of [PhaseBridgeSeveral](PhaseBridgeSeveral.md), Section 3, with the one-step allowance of WeightedBridge, Section 4. Here is how to apply it at these fixed bases.

Start with a power $S=R_1$ and use the shifted clock $t=i-dS$. For a nonnegative input the new coefficient is
$$
           a+s(\lfloor t/S\rfloor)+d-s(\lfloor t/S\rfloor+d),
$$
which equals $a$ plus a nonnegative multiple of $D$. All shifts are multiples of $G$ and $S\equiv1\bmod D$, so the early test at $a$ uses the prescribed group. At aligned cuts of length $S$ use that test without boost, and the fast passage with boost. A negative excess at a cut of order $l$ within $5Dl/4$ recovers to a nonnegative input by clock one or a large input by clock two, as in WeightedBridge. A short sign loss is repaired by the large-start clause. At the initial cut the allowed negative physical depth has size at most $H+o(h)$. During a wait the reverse argument there gives a watched aligned level with deficit at most $Dl+o(l)$.

At physical times $I=b(R_1+R_1/b+\cdots+S)$ the shifted clock $I-dS$ has order $\nu_b(S)$, and the boost is $D$. Launch over the spatial pivot $I-dS$ with target $dS$. The two prefixes add until the hit, since the quotient digit of the pivot is $b-d$ and the elapsed time is below $S$. The fixed-base fast estimate gives a hit by $I+dS/b+1$ since $a+D\ge b-2$. Change to shift $dS/b$. A hit by $I+dS/b$ allows the usual wait at level $I$. In the extra-step case the new shifted clock is $I+1$ and the state is at least $I$, so start at local clock one. These changes fit before $P-Q_1$. Stop at a sufficiently large fixed power, chosen with $G$ dividing it. The possible last watched levels below either endpoint are within $d$ such cells and have fixed order. At $P-Q_1$ the level equal to the endpoint itself has allowance $H+o(h)$. This proves (11).

There is a useful additional conclusion in block zero. Suppose a first hold by $R_1$ puts the trajectory in the low group. After it, if a further hold occurs it is a hit from a polynomial entry on a nonnegative portion and therefore belongs to the finite table. Otherwise apply (11) with $a=c$, $d=1$ up to $T=P-Q_1$. Remove $T$ from **both** time and position at this cut. The coefficient is now $C$ with a deficit at most $H+o(h)$ at the cut. Below the pivot the signed digit is $D(h-1)-1-s(-1-y)$ for $y=w-T<0$. Thus either clock one is nonnegative or clock two is a large positive entry. A short loss from a nonnegative start yields another large entry by the fixed clock of the common test. The early condition at $C$ gives a hit of the remaining target $Q_1$ by clock $P$. This contradicts absence of that further hold. In particular there is no need to classify bounded offsets above the final physical cut.

### 6.2. Which group enters which range

In block two take the last hold, or the initial entrance if there is no hold. Write $a$ for the threshold of the group after this event and $q=C+2-a$. The group at entry to block one is the same since $G\mid P$. Exactly as in block three of WeightedBridge, a last reset by $qQ_1$ allows the individual early condition after subtracting $qQ_1$ in time. A later reset gives the endpoint alternative at $a$. Therefore the offset into block one is either at most $qQ_1+3H/2$, or in $[P-Q_1-O_b(h),P+H+o(h)]$. Here $q=2$ on a high entrance and $q=3$ on a low entrance.

On the right, the second exclusion above rules out any hold by $2Q_1+h^3$. It also rules out a second hold by this clock in block one from either side, by applying it after the earlier reset. A last hold after this clock gives a small or right arrival of width $O_b(h)$ by the delayed estimate at $c$ and the linear bound below the individual thresholds. On a right entrance without a hold use the common one-unit shift from $R_1$ at $C$ to give a bounded offset, as in WeightedBridge.

On the left the first hold occurs by input clock $qR_1$. Indeed the fast pivot $P-qQ_1$ has coefficient $C+1+b-q\ge b-2$. The possible initial deficit $1+3H/2$ is recovered within two clocks as usual. A second hold has already been dealt with. Suppose there is none.

* From a high entrance the hold by $2R_1$ puts the trajectory in the low group. The coefficient $C+1=c+2$ now allows (11) with $d=2$, giving a bounded offset or a small arrival.
* From a low entrance the hold by $3R_1<Q_1$ puts the trajectory in the high group. Remove $Q_1$ from the clock. The common early condition at $C$ and the wait on the successive aligned cells give an offset into block zero at most $Q_1+3H/2$.

Small arrivals and the usual right arrivals in block zero enter the finite table by [PhaseBridgeEntry](PhaseBridgeEntry.md), Section 4, with the common test. In the last case of the list the incoming group is high. The pivot $P-Q_1$ at coefficient $C+D$ gives a first hold by input clock $R_1$. It puts the trajectory in the low group, so Section 6.1 supplies the required table hit. The unequal-time placement joins the whole table. This concludes the proof. $\square$

## 7. Reproduction and scope

Run `python -B verify_centered_cells.py --jobs 12` in this directory. The optional `--base` selects one listed radix. The calculation checks 35 group floors, 24 lower words, 19 centered tests with 1,596 inverse computations, 15 recovery tests with horizon $K+Q$, and the shorter-window recovery tests. The largest inverse list has 686 intervals and the least terminal lead in Section 2 is 86. For the enlarged horizon the direction of rounding and the two endpoints of each order interval are part of the certificate.

The lists of [FiveSteps](FiveSteps.md), [OrbitWindows](OrbitWindows.md), [NeighborFloors](NeighborFloors.md) and this note cover 322 distinct nonzero labels out of 325 in bases 11 through 111. The three omitted pairs $(b,d_0)$ are $(47,2),(51,10),(108,1)$. The zero label is covered by [AlignedZero](../../../zero_cycle/notes/AlignedZero.md). Together with [ThroughTen](../../lean/Classification/ThroughTen.lean) these results give the full criterion in every integer base from 2 through 46.
