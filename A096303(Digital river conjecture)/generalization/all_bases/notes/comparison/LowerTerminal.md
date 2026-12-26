# Lowering the terminal coefficient when counting classes

Fix a sufficiently large base, $D=b-1$, $s=s_b$, $P=b^h$, $Q=P/b$, $H=Dh$ and the stable negative lift of a nonzero doubling label. Use $C,a_0,\Delta$ of [RaisedCoefficient](../rivers/RaisedCoefficient.md). On each minimal rotation orbit $\mathcal P_r$ let $c_r$ be the first exact unit speed of [FirstUnitCoefficient](FirstUnitCoefficient.md). Call this orbit active if its record list there contains an early hit. Other tags on it may have misses.

**Theorem.** On an active orbit, at each coefficient
$$
                                c_r+2\le a\le C
$$
the signed exact comparison from the small entries of Section 2 has one stabilized terminal record per tag, either an early hit or a bounded miss. Both the ordinary signed rule and the physical rule give the same table.

If every orbit is active, the counting test of [RadixCount](../rivers/RadixCount.md) can use the terminal coefficient
$$
                        A=\min(C,\,2+\max_r c_r) \tag{1}
$$
in place of $C$. Its last four blocks and the earlier blocks of [RecordRuns](../rivers/RecordRuns.md) have the entrance and counting properties in Section 4 below. The early-point merger in [PhaseBridge](../rivers/PhaseBridge.md) is not claimed for the possible misses.

## 1. Reaching a bounded distance from a simple level

Write
$$
 \sigma_h(x)=
 \begin{cases}
  s(x),&0\le x<P,\\
  H-1-s(-1-x),&-P\le x<0.
 \end{cases}
$$
Consider
$$
 x'=x+\sigma_h(x)+a-s(i)+D p_i,\qquad
              x-i+a-1\equiv2^i p\pmod D ,
           \quad p\in\mathcal P_r,\quad p_i\ge0. \tag{2}
$$
From any starting clock zero, one or two with $-2H\le x<P$, on reaching $E=dQ$, $1\le d\le b$, stop at the first hit. Otherwise the endpoint at time $E$ satisfies
$$
                                x(E)\ge E-O_b(1). \tag{3}
$$
The statement applies to a path continued until the prescribed stop.

To see this let $j=a-c_r-2\ge0$ and use $z=x+j$. While $-P\le x,z<P$ one has $\sigma_h(x)=s(P+x)-1$ and the same formula at $z$. Thus
$$
                    \sigma_h(x)+j-\sigma_h(z)\in D\mathbb Z_{\ge0}
$$
by subadditivity. The new rule is (2) at $c_r+2$ with a larger allowed boost and the same phase. From a signed start at clock one or two the initial recovery argument of [TwoUnitTransfer, Section 2](TwoUnitTransfer.md) is unchanged: in its first $500b$ clocks the arrival time differs by at most two and the initial negative run costs at most a fixed number of steps for a deficit at most $2H$. The comparison with its short witness begins no earlier than $500b$. Thus the same proof gives attainment of $E-O_b(1)$ by time $E$, using the stronger attainment in Section 4 of that note. A crossing of $P$ by $z$ already suffices. For the lower chart, until a hit a negative deficit of $x$ has upper rule
$$
                  r'\le F(r)+1-a-s(P-1-i),\qquad r=-1-x .
$$
Fresh entries are $O_b(h)$ and [AnyStride](AnyStride.md) bounds every negative run inside the chart.

If $x$ does not reach $E$, after this near attainment the deficit $r=E-1-x$ has upper rule $r'\le F(r)-a-s(E-1-i)$ by the two complements. The clock identity is valid throughout $0\le i<E$, since $E=dQ$. The position complement uses the last $Q$ places in value, justified by the fixed-floor reverse bound of AnyStride. This gives (3). After an actual hit, any fall back below the level before the deadline has initial deficit at most $H+O_b(1)$, hence peak at most $H+o_h(h)$ by the same argument.

## 2. A common table for ordinary and physical steps

In (2) take entry times $0,1,2$ and $-2H\le x\le h^{12}$. Use no boost on nonnegative inputs. On negative ones allow either zero or $D p_i=1+s(i)-s(i+1)$, including a choice that depends on the path. Record a first hit of $P$ by its clock as $(\tau,w)$ or a miss as $[e]$, $e=P-1-x(P)$. Their tags are $2^Pp$, determined by the data as in [StableRecords](StableRecords.md).

By Section 1 the misses are bounded, and every hit has bounded positive lead and bounded overshoot by FirstUnitCoefficient, Section 1, on the last nonnegative portion. Its entry is polynomial since every new crossing has height $O_b(h)$. Apply the upper cell estimates of that note at $jQ$, $j=b-2,b-1$. The excess at the deadline is at most $O_b(h)$ and a hit could not have occurred before the preceding cell. If there has been no hit of the level, its deficit is bounded by (3). Otherwise a fall below it has deficit at most $D(h-1)+O_b(1)$ initially and at most $D(h-1)+o_h(h)$ thereafter, by complementing on the last cell. Hence
$$
          -2D(h-1)\le x(jQ)-jQ\le(h-1)^{12} . \tag{4}
$$
The same bounds hold on every path in the table.

For the next cell remove the equal prefixes at $jQ$. The signed local rule has order $h-1$, and is **exact without boosts** even when its position is negative, since the true position stays positive. Indeed a local negative deficit from (4) or a fresh crossing stays $O_b(h)$ by the reversed rule of Section 1 in that cell. A local hit of $Q$ stops this comparison. The time shift preserves the orbit for large $h$. Thus the first hit or miss at the following cut has a record in the smaller table. In particular final records project and the finite lists stabilize. Their predecessors at $(b-1)Q$ also project from the preceding cut.

For each sufficiently large $n=h-1$, from the predecessor record the actual translation through the last cell is the deterministic rule
$$
                       z'=z+\sigma_n(z)+a-\sigma_n(t).
$$
For an early predecessor its boundedly many steps before the local clock zero use the same formula: the first hit is at bounded distance in time by its projection and the true position stays within the two cells through clock zero. The transfer from the finite stabilized list to itself is surjective, hence a permutation. The two collisions of [RecurringPassages, Section 3](../rivers/RecurringPassages.md) apply directly to this formula, ruling out two records with the same tag. Every tag occurs by taking a bounded representative at clock zero. This proves the table assertion. In particular the optional negative updates do not produce different records.

## 3. Delayed clocks

For a reference $A<C$ as in (1), every orbit permits (3) at $A$. We give details of the only adjustment to the delay argument of [PhaseBridgeDelay](../rivers/PhaseBridgeDelay.md). Use coefficient $A+1$, physical clock $i$, current shift $U$ a power of $b$, and $t=i-U$. As there, the aligned positive intervals of length $U$ have coefficient $A+D p$, $p=\nu_b(\lfloor t/U\rfloor+1)$. At a positive aligned origin $B$ in shifted time, a deficit at most $5D\nu_b(B)/4$ gives recovery by clock one or two by (8) of that note. From the origin zero use the physical negative rule for the first two inputs. The same recovery holds from an initial deficit $H+o_h(h)$.

After recovery the comparison for the excess over $B$ is a signed lower comparison of order $n=\log_b U$ until it reaches $U$. For a negative excess the actual order $\nu_b(B)\ge n$ gives only an additional nonnegative multiple of $D$ in (2). For $B=0$ use the physical order $h$ and its nonnegative boost. These statements use the actual clock prefix on the current interval, and the negative formula at a positive pivot uses the globally positive branch. The phase remains in the relevant orbit.

When $p=0$ apply (3) at local target $U$, including starts at clock one or two. A missed target gives a bounded deficit at its clock, so it too permits the next launch for every sufficiently large $U$. For $p>0$ the original speed-$b$ argument still gives the actual hit by local clock $U/b$, since $|1-A|\le b/5$ eventually and the residue is stable and nonzero. A hit before the level's clock uses the unchanged waiting proof of PhaseBridgeDelay, Section 3. All the shift changes in its Section 4 use $p=1$, so the required gain there is an actual hit. A missed target on an unboosted interval does not bypass an aligned clock, since that interval has length exactly the mesh.

Thus the delayed bounds at $P$ and $P-Q$ used in RaisedCoefficient, Section 3, hold with $A$ in place of $C$. At $P-Q$ a higher watched level equal to $P-Q$ may leave the $H+o_h(h)$ deficit, as in [PhaseBridgeSeveral, Section 3](../rivers/PhaseBridgeSeveral.md). The final small-arrival alternative is also unchanged. The input cutoffs and choice of the last fixed mesh may depend on the base.

## 4. Consequences for the block count

If $A=C$, the original arguments apply. Otherwise use blocks of width $P^2$ with coefficients $A+j$, $j=0,1,\ldots$, in decreasing order. Use $\Delta=C-a_0$ for the common upper margin throughout. In the end ranges of RecordRuns use the left allowance $M=b+A+2-\lceil b/2\rceil-8$ and the same right allowance. The required upper exclusions from $A+j$ follow directly from the ordered upper bounds there: all coefficients are within the indicated range above $a_0$, or below that threshold after prefix removal. The fast lower bounds at the left end still use a coefficient at least $\lceil b/2\rceil+8$ or $A+D+1$ as required.

In blocks $j\ge3$, a path with no repetition or just one by $jQ$ has the prescribed left arrival by (3) after removing $jQ$ in time, including retention after a hit. A later repetition at or after $(\Delta+j+1)Q$ leaves only small depths by the subcritical bound. A second repetition is late by the same upper exclusion as before. Thus the entrance propagation down to block two holds. From there Section 3 gives the entrance of block zero with offset at most $2H$ or in $[P-O_b(h),P+H+o_h(h)]$. In the first case the usual initial repetition occurs by input two by [PhaseBridgeEntry, Section 4](../rivers/PhaseBridgeEntry.md). In the second case use the given signed state. All these paths now use the table of Section 2. A miss at $P$ has first physical offset $e$ from its record $[e]$, since $x(P)$ is within bounded distance of $P$ and a negative final input cannot produce such an output. A hit determines the first physical offset as before. There are at most $\ell$ possible offsets on a label of length $\ell$.

If the path instead stays outside the end ranges, its one repetition in block $j\ge3$ has input index
$$
                (j+v_r-k_r)Q<i<(j+v_r)Q,\qquad
                v_r=A-c_r,\quad k_r=\min(2,v_r), \tag{5}
$$
where $r$ is the orbit after the repetition. Indeed the upper index uses FirstUnitCoefficient at $c_r$ and the lower uses TwoUnitTransfer when $v_r>2$, exactly as in [LogStarBound](../rivers/LogStarBound.md). For $A<C$ all the orbits were assumed active. The successive orbit indices still advance by one, and a reset and terminal data at $c_r+k_r$ give the same intermediate-position counts.

Finally in the later placement of RadixCount use $A_q=A-q+D-1$ and $0.78b\le A_q\le0.80b$. The angular test there still holds since $A\le C$ and $A\ge a_0$. In its Section 4 force a repetition at the next length by using spatial pivot $(q+1+C-A)Q$ instead of $(q+1)Q$. This still fits below $(q/b+\omega/3)P-2b-1$ since $C-A\le\Delta=o(b\omega)$. The excess coefficient is precisely $C$. All later blocks are subcritical exactly as there. These are the claimed counting properties. $\square$

## 5. A one-sided bound between neighboring orbits

Index the minimal orbits cyclically so that doubling takes $\mathcal P_{r-1}$ onto $\mathcal P_r$. If $\mathcal P_r$ is active then
$$
                               c_{r-1}\le c_r+3 . \tag{6}
$$
In particular, when all are active, the sum of absolute successive changes of the first coefficients is at most $6g$ on a cycle of $g$ orbits.

There is nothing to prove if $c_r+3>C$. Otherwise take a normalized phase $p$ on the preceding orbit. At the finite mesh of TwoUnitTransfer apply [FiniteMesh, Section 3](FiniteMesh.md) to $2p$. Delay the short witness by **one clock** with positions unchanged. This is an upper comparison at $c_r+1$, because $s(i+1)\le s(i)+1$, and its normalized phase is $p$. It reaches the same target by its deadline since the original record has positive lead. The entry clock may now equal $VS/b$ in the notation there, which is included in the recovery estimate of TwoUnitTransfer.

The proof of that transfer uses only an upper witness, with exact agreement of the phase and the stated initial bound. The coefficient in its reverse estimate can be taken to be $c_r+1$ since this is still in the prescribed range on the full cycle. Hence at $c_r+3$ on the preceding orbit the signed comparison reaches $P-O_b(1)$ by clock $P$. Use the unboosted signed rule from a bounded nonnegative input at clock zero. If $c_{r-1}>c_r+3$, the small bound in FirstUnitCoefficient, (6), applies to the last nonnegative portion attaining this level, whose entry is $O_b(h)$. Its peak through $P$ would be at most $(2+3\Delta)P/b+O_b(h)$, a contradiction. This proves (6). The total variation bound follows by equating the total rises and falls.

The [integer checks](verify_lower_terminal.py) test the signed change of coefficient, projection and physical clock shifts. The activation assumption is only needed to use the lower reference simultaneously, not to prove the single-orbit table.
