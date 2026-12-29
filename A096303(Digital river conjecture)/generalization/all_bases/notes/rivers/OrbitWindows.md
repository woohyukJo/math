# Using a certified rotation in each window

**Status.** A hand proof candidate with exact finite tests. The tests use the same methods for every record in [the parameter file](orbit_windows.txt). This note explains why certificates for just some of the rotation orbits can suffice even when the first growth coefficients within a single doubling cycle differ.

Let $b\ge22$, $D=b-1=2^\alpha m$ with $m$ odd. Use $T_e(x)=x+s_b(x)+e$ on nonnegative integers with $x+e>0$, for any fixed integer $e\ge0$. On a nonzero label take the negative stable lift of the cycle of $x+e\bmod m$. Write $d_0$ for its least positive representative modulo $D$, $d_i$ for the representatives in doubling order, and $\ell$ for their period.

**Theorem.** On each cycle in [the list](orbit_windows.txt), two permitted starts meet if and only if their shifted residues are in the same doubling cycle modulo $m$. The iteration counts may differ. Together with [FiveSteps](FiveSteps.md) this proves the criterion on 381 of the 400 nonzero labels in bases 11 through 127.

Necessity is reduction modulo $m$. The proof of sufficiency below uses [LaunchRectangles](LaunchRectangles.md) and the following refinement of the finite tests of [ShortCarry](ShortCarry.md).

## 1. The criterion

Set $M=b^4$, $B=b^5$, $G_0=\gcd(\ell,M)$. Call a group of phases with the same index modulo $G_0$ a group in the following test. These are precisely the orbits of the shift by $M$. At high orders the rotation orbits used in LaunchRectangles are indexed by residues modulo the full part $G$ of $\ell$ supported on the primes of $b$. Since $G_0\mid G$, each group is a union of such orbits, and consecutive rotation indices give consecutive group indices.

Let $c_i$ be the first coefficient without a linear peak bound on rotation orbit $i$, and $g_i$ its first coefficient of speed $b$. Require the following certificates.

* An integer $C\le\lceil b/3\rceil$ satisfies the common early exit of [WeightedBridge](WeightedBridge.md). An integer $g$ satisfies $g_i\ge g\ge C+3$ on every orbit.
* For each group $j$, a floor $a_j\le C$ certifies $c_i\ge a_j$ throughout the group. Mark the group as certified if either $a_j=C$ or the early exit at $a_j$ is also supplied throughout the group.
* Every cyclic string of $N$ consecutive groups contains a certified group.

Write $d=\min_j a_j$ and $u=\min a_j$ over certified groups. For each integer $c\in[d,u]$ put $U=C-c+N+1$. Require
$$
 \begin{gathered}
       U+3\le b,\quad c+D-1\ge\lceil b/2\rceil+8,\\
       0<z<1,\quad L_z=\sum_{i=0}^D z^i,\qquad
       L_z z^{g-c}\le1,\qquad z^{-U}+z^b<1+z                         \tag{1}
 \end{gathered}
$$
for some $z$ which can depend on $c$. This last check avoids having to know the actual minimum threshold.

**Proof.** Every early exit at a group floor gives $c_i\le a_j$ by fixing a sufficiently large starting value on each progression and taking unbounded powers. Thus the threshold on a certified group equals its floor, and the true minimum lies in the tested interval. Apply LaunchRectangles with that minimum, $W=1$, and the indicated $N$. The required speed inequality holds since the exponent with the true minimum of $g_i$ is at least the one in (1).

A marked phase in the sense of LaunchRectangles must be on an orbit with $c_i<C$ and arbitrarily large unsuccessful ordinary launches at $c_i$. This is impossible on a certified group. Indeed the early condition at its threshold gives hits at every sufficiently high power from every sufficiently large clock-zero start. By Section 2 of LaunchRectangles the resulting unit line has strict support. Equivalently one can use Section 3 of WeightedBridge. The records of [SupportedRecords](../comparison/SupportedRecords.md) show that each such launch continues with speed one, since one may take the power sufficiently high even for the fixed large starting value. Therefore a failure of meeting would require $N$ consecutive groups all outside the certified set. This contradicts the third condition. $\square$

## 2. Testing the group floors and exits

Use the words of ShortCarry with coefficient $A$ and the following changes. For the upper word take $A=a_j$ and test its coefficient $A-1$. For the early exit use $A=C$ and also $A=a_j$ where that extra test is requested. All word starts in group $j$ are tested. The resulting test concerns trajectories with normalized phase in group $j$.

Removing a clock prefix at a multiple of $M$ preserves the group of the normalized phase, as does removing a larger power. The spatial pivot contributes one digit to the coefficient exactly when it subtracts a power from the position. Hence it too preserves that phase. The bounded-peak proof of ShortCarry applies to a single group. The upper and lower comparisons use $-b/4\le A\le\lceil b/3\rceil$. In the upper comparison with $a=A-1>0$ require $8+a\le D$ so that the argument at $V=8D+a$ still applies. The ceiling $V<b^2$ and all the size inequalities in the pivot induction hold in this range, using $b\ge22$. In particular the final descent still loses at least one per step since $a\le D-3$.

For the lower word let $h,e_0,j_0$ be the three integers encoded by the chosen word parameter, and use
$$
 \Gamma=hD+\lfloor b/3\rfloor,\quad E=e_0 b^2,\quad R=j_0 b,\qquad
          4\le h\le16,\quad 1\le e_0\le3,\quad 1\le j_0\le5 .
$$
Impose $y_i\le0$ through local clock $R$ in (2) of ShortCarry. The other bounds are unchanged with these values of $\Gamma,E$. The last comparison starts at $M-1-Y_p$ as before. The word construction closes around the group because each reference word advances its initial phase by $M$.

In the high carry argument of ShortCarry, loss at order $k$ still requires $Z-t\le K+E$ for $K=Dk$. Moreover the distance lost is at least $D$ by congruence. Since
$$
                 Z+1+A-K\le x(t+1)\le Z-\Gamma-D,
$$
we need only $k\ge h+2$. Here $1+A+\lfloor b/3\rfloor>0$. Recover to at least $Z$ at some clock from $Z$ to $Z+R$. The position estimate during this interval holds since
$$
             K+b+1+(K+3b^2+5b)(3K+2b)<b^k
$$
for $b\ge22$, $k\ge6$. Check first at six by bounding the left side by $100b^3$, and then use its quadratic growth. This also leaves the final word of each larger target free of interruptions.

For $K<b^3$, apply the decreasing-clock interval test of ShortCarry, Section 3, with $E$ in the initial clock bound and $R$ steps for the recovery. The single-order tests retain every rotation of the entire cycle, since the clock at which a loss occurs can be arbitrary. The same holds for the reverse graph at larger $K$.

### Keeping the exact images of early entries

The following alternative test gives the same floor $A=a_j$. It resolves a difficulty caused by a carry at a multiple of $b^3$. The operation $F^+$ allows a path to switch to a smaller height on the same progression before every update. A switch just before a large carry can increase the next height even when no trajectory can use that smaller input.

Put $a=A-1$ and require $-b/4\le a\le1$. Run the original upper test one coefficient lower, at $a-1$. Since $a-1\le0$, this proves the word bound with restart height $6D$ and initial ceiling $7D$ at every coefficient at most $a-1$, by [ShortCarry, Section 1](ShortCarry.md). At $a$ use the following test separately for every starting phase of this group. All sets at clock $t$ lie in the progression
$
                  x-t+a-1\equiv d_{p+t}\pmod D .
$

* Start with all nonnegative admissible inputs at most $7D$. At every later clock before $T=15b^2$ include all nonnegative admissible new inputs at most $6D$. Apply the exact update to every member, discard negative outputs and remove duplicates.
* From clock $T$ on, use a single bound for the new inputs and their descendants. Initialize it to the greatest admissible input at most $6D$ at that clock. Before each later step raise it to at least the greatest admissible input at most $6D$. Update this bound by $F^+(x)+a-s_b(t)$.
* Continue to advance the earlier set exactly. Outputs at or below the updated bound may now be erased from the set. Require all nonnegative outputs and the bound to remain below $M$ and all final heights at clock $M$ to be at most $6D$.

At each step the union of the stored set and the nonnegative progression below or at the bound contains every reachable state. This follows by induction since $F^+$ is nondecreasing along that progression and its output has the required residue. When the bound becomes negative this part of the union is empty. No path erased by the second comparison can escape it. The time $T$ is just a choice that keeps the initial sets short.

For every power in the pivot proof of ShortCarry the removed clock length is a multiple of $M$, so the normalized phase stays in the same group. At the initial pivot $b^6$ a crossing from below supplies excess at most $6D+a-1\le6D$. The time prefix is nonzero and pays for the spatial digit. At effective coefficient $a$ the actual motion now uses the exact test, and at every smaller coefficient the preceding upper test applies. Both tests restore at most $7D$ at a word boundary. This bounds the excess strictly below $b^6$. The higher pivot induction in ShortCarry uses only this bound, the ceiling $a\le1$ and the same exact prefix removals. Hence the linear peak bound holds at $a$, proving $c_i\ge A$. In particular there is no translation of an exact trajectory into an inequality trajectory at the coefficient where the new test is needed.

The early set has at most eight new members per clock, so $8T$ storage slots suffice. In [the C test](orbit_words.c) the function `early_images` performs these updates, and `peak_floor` returns 2 if this alternative was used. The parameters need no additional fields.

### A return over one more digit

One can let the exact trajectories in the preceding test run longer. Use $a=A-1\le1$ again, set $H=7D$, $V=8D$, and test the upper word at $a-1$ for $M$ clocks with these two ceilings. It must return to at most $H$. This gives the upper word bound through $a-1$ with return to $V$ also at all smaller coefficients. Indeed at a decrease $\eta<D$ translate the height down by $\eta$ as in ShortCarry. At a decrease of at least $D$, use $F(x)\le V+D$ on $[0,V]$. To see this, in the last row the digit sum is at most $D$, and on earlier rows the maximum of $F$ is at most $7b-1+D+6$.

Now use $a$ on a word of length $B=bM$. In the first $M$ clocks repeat the exact early image test with $H,V$ in place of $6D,7D$. Allow exact images below $2M$, while the common bound for later entries must stay below $M$ and return to at most $H$ at clock $M$. Continue each remaining exact state above $H$ at that clock by
$
                x(t+1)=F(x(t))+a-s_b(t),\qquad M\le t<B .
$
Require it to reach at most $H$ by $B$ without reaching $2B$. A nonnegative state returning to $[0,H]$ anywhere after the first $M$ clocks is covered for the rest of the word. In fact on each later word of length $M$ the coefficient after removing the clock prefix is at most $a-1$. The same argument covers every fresh entry at a later clock. These tests are performed for the entire group, so removals by multiples of $M$ are permitted. They prove a peak below $2B$ and return to $V$ on the long word at all coefficients through $a$.

Here are the sizes for the changed pivot induction. For an entry bound $X\le b^7/4$ use $Y=b^7$. There is no crossing in the first $B$ clocks since $X+BH<Y$. Every later crossing supplies excess at most $H$. The clock prefix pays for the spatial unit, so the long word comparison prevents excess $Y$ and the peak is below $2Y$.

For $X>b^7/4$ put $v=\max(18,1+\lceil\log_b(2X)\rceil)$, $Y=b^v$, $X'=vD+1<X$. Take $m=7$ if $X'\le b^7/4$, otherwise use the formula for $v$ at $X'$. With $j=2m+1$ we have
$
                       X+(b^j+1)X'<Y,\qquad 2b^m<Y .
$
For $m=7$ use $j=15$ and $v\ge18$. In the other case $v>50$ and $b^j\le\max(b^{37},4b^5(X')^2)$. The first inequality follows at 50 using $X\le Y/2$ and the ratio decreases thereafter for the remaining summand. As before, bound the excess over $Y$ on successive blocks of $b^j$ clocks by induction at $X'$. In the last $2b^m$ inputs the clock cost is at least $(m+1)D-1$ and the excess digit sum at most $mD+1$. This restores the incoming ceiling $X'$ for the next block. Hence the peak is bounded linearly and $c_i\ge A$.

The verifier uses this extension whenever an upper group fails the shorter tests. Role 5 of the C program takes one phase index at a time. The driver requires **every** phase in the group to pass the extension. In the continuation the implementation divides clocks into rows of $b^2$ and positions into strips of $b^3$. The largest strip index is below $2b^2$, and the position before the continuation is below $2b^4<10^9$. Thus the continuation also needs no array of size $b^5$.

### One lower word for an interval of coefficients

A single signed word at the floor can also prove the common early exit. This removes all duplicated lower words from the list. We give the argument because the ordinary update is not monotone in the starting height.

Suppose the lower test uses $A$, let $0\le\delta=C-A<D$, and consider an actual trajectory $x$ at $A+\eta$ for any $0\le\eta\le\delta$ on this group. Put $y=x+\eta$. Its progression is precisely the one at $A$, and
$
 y'=F(y)+A-s_b(t)+D r_t,\qquad
             D r_t=s_b(x)+\eta-s_b(x+\eta)\ge0 .                  \tag{3}
$
The last expression is divisible by $D$ and nonnegative by subadditivity. We compare $y$ to the signed lower word at $A$ up to the beginning of the last $M$ steps for the target $T=b^n$. Stop first if $x$ hits $T$.

Within a strip the extra term in (3) can only help. At a loss across a higher carry $Z<T$ the same injection and recovery estimates apply to $y$. In defect coordinates every added multiple of $D$ is subtracted and the phase is unchanged, so each tested upper bound still applies. To justify the chart despite the added terms, after the first loss the actual position $x$ is within $K+2b$ of $Z$ since $y-x=\eta<b$. While within the chart the actual step has magnitude at most $3K+2b$ by the common prefix or complement formula at $A+\eta$. Thus the size estimate in Section 2, with $K+2b+1$ in place of $K+b+1$, still proves validity by first crossing. Every such interruption ends before the final $M$ clocks.

There is one more possibility since $y$ can already have reached $T$. On any such input with $x<T$, we have $x\ge T-\eta$ and $s_b(x)\ge Dn-\eta+1$. Hence $y'\ge T+A+1$, enough to retain the comparison up to $T-M$. To see that the required positivity holds after a fixed initial interval, use $2B+1$ in place of $B+1$ in Section 4 of ShortCarry. After $2B$ the translated lower bound outside interruptions exceeds $\eta$, and the chart estimate protects the actual position within an interruption. The large-start clause follows by taking the starting height above the required finite bounds.

For the last $M$ steps write $v=T-1-y$, so the actual deficit is $v+\eta$. Its initial upper bound in the translated coordinate is $M-1-Y_p$. At decreasing clock $u=T-1-t$, while the actual target is missed,
$
 v'=F(v+\eta)-A-2\eta-s_b(u).
$
If $v\ge0$, then $F(v+\eta)\le F(v)+2\eta$. If $v<0$ then $0\le v+\eta<\eta<b$, so $F(v+\eta)-2\eta=2v<0$. Thus up to and including the first negative output of the terminal upper test at $A$ the translated deficit is bounded by that test. This uses its progression maximum at each nonnegative bound, including when $v$ itself is negative.

Let the first negative test output be $-1-w$ with $\tau$ clocks remaining. If $w\ge\delta$ all the required targets have already been attained. Otherwise require just
$
                   \tau\ge1,\qquad
               2(\delta-1-w)-A-\delta-s_b(\tau-1)<0 .             \tag{4}
$
Indeed an actual deficit still present is between zero and $\eta-1-w<b$. On this interval $F$ doubles its input. The next deficit is at most the expression in (4) with $\eta$ in place of $\delta$, which increases with $\eta$. One step suffices. This proves the early condition simultaneously on the whole integer interval $[A,C]$.

## 3. A shorter reverse graph

Use [BlockPotentials](../comparison/BlockPotentials.md) with block size $b^p$, $p=2$ or 3, in the reverse direction at coefficient $-A$. Denote the table height there by $V$ to distinguish it from the early coefficient $C$. Write $r=(b-1)/b$, $S(n)=\sum_{i<n}r^{s_b(i)}$, $L=S(b)$ and $\epsilon=1/((L-1)(L^2-1))$. Set $\beta=.975$ for $b<32$ and $.990$ otherwise. On $b\le t<b^2$ check the following inequality at each integer $t$:
$$
 \begin{split}
 (1-\epsilon)S(\lfloor\beta b^{3-p}t\rfloor)
  &> S(\lceil (t+2)b^{2-p}\rceil)
                   +\frac{r^A L^2}V S(t+1+e_0).                     \tag{2}
 \end{split}
$$
Indeed for $K\ge b^3$ choose $n\ge0$ with $tb^{n+2}\le K<(t+1)b^{n+2}$. An initial deficit at most $K+b$ has the upper block count in (6) of BlockPotentials at most $b^n\lceil(t+2)b^{2-p}\rceil$. All charged clocks are below $K+E\le(t+1+e_0)b^{n+2}$. A deficit at least $\beta bK$ would include at least $b^n\lfloor\beta b^{3-p}t\rfloor$ full blocks. After division by $VL^n$, (2) contradicts (5)–(6) there.

Through the first $b$ recovery steps the digit costs in (5) of ShortCarry satisfy
$$
                    D(3+\log_b K)+1+b/4 < (1-\beta)K.
$$
At $K=b^3$ this follows from $6D+1+b/4$ and the two lower base cutoffs, and the ratio decreases thereafter. Thus $b$ steps suffice in the large case. Together with Section 2 this proves the early conditions using the final reverse comparison of ShortCarry. The proof works at all orders above the same fixed initial range as in that note.

## 4. Reading the certificates

[The file](orbit_windows.txt) gives seven integer fields $b,d_0,C,g,p_0,m,p$ followed by one entry per group, in index order starting at zero. The group of $d_0$ has index zero.

* For $p_0>0$, use the [ordered potential](../comparison/OrderedCharge.md) at $p_0$ with height allowance $m$ for the speed lower bound $g$. For $p_0=0$ use the forward graph of BlockPotentials with block size $b^m$. The reverse graph always uses size $b^p$.
* A bare word code gives the floor and test coefficient $C$. With a separate floor $a<C$, an entry such as `-2,421` runs code 421 at that floor and shares it through $C$ by (3)–(4). An entry such as `-2,C421` has the same floor but tests the lower word only at $C$. Code $100h+10e_0+j_0$ specifies the integers in Section 2.
* Group counts, eligible strings and the weights in (1) are recomputed. For example the longest possible string outside the certified groups plus one is sufficient for $N$. Bisection finds the largest multiple of $10^{-4}$ below 1 with $L_z z^{g-c}\le1$. Both inequalities in (1) are checked by integer powers.

[The word implementation](orbit_words.c) divides a clock interval into pieces of length $b^2$. During a piece the high clock digits are fixed. In a spatial strip of width $Q=b^3$ it stores the high index $q$ and the remainder $v$ separately. For nonnegative heights the digit term is $s_b(q)+s_b(v)$. In the signed comparison the high term for negative $q$ is $s_b(b^2+q)-b$. The last compatible point before a strip and the first one after it implement the two envelopes as in ShortCarry, Section 5. The bound for clipping is rounded down to the current progression using the incoming height itself. For (3) there, complement position and clock at $B-1$ to obtain the increasing lower rule at $A$ on the last $M$ clocks. The maximum over smaller deficits becomes the minimum over larger positions up to $B-1$. Crossing $B$ is success in this form.

The range test uses the maximum of $F$ over all smaller nonnegative inputs. Within a strip of length $Q$ use a prefix maximum array. On preceding strips the last point has the greatest $F$ in its strip by digit complementation. The immediately preceding strip suffices since the high part is below $Q$ and any change of its digit sum is less than $Q$. Heights and large clocks use signed 64-bit arithmetic, and quotient indices are below $b^3$. Array indices and local remainders fit signed 32-bit integers. The interval tests check the digit decomposition bounds directly. The prefix calculation in (2) uses common denominator $b^{3D}$ since all the arguments there are less than $b^3$.

## 5. Coverage

There are 356 distinct labels and 1,186 groups in the file. The counts for $N=1,\ldots,8$ are $258,52,20,16,5,1,3,1$, respectively. The speed estimates use 336 ordered potentials and 20 forward block potentials. The latter and 356 reverse block potentials give 376 graph tables. The check includes 1,186 group floors, 1,186 lower certificates and 526 distinct short-order recovery tests. Exactly 282 of the lower words also certify a larger coefficient, removing 282 additional word evaluations. For 24 floors the proof uses exact early images on the shorter word. Four more groups, with 121 phases, use the extra digit of Section 2. The least ratio of the left side of (2) minus its first term on the right to the remaining term exceeds $1.006$.

The two lists here and in FiveSteps are disjoint. Count the stable cycles by following doubling from each unmarked positive multiple of $2^\alpha$ below $D$. The counts for the union are as follows.

| Bases | Nonzero cycles | Covered | Remaining in this calculation |
|---|---:|---:|---:|
| 11–31 | 38 | 29 | 9 |
| 32–47 | 46 | 46 | 0 |
| 48–63 | 44 | 42 | 2 |
| 64–79 | 65 | 63 | 2 |
| 80–95 | 75 | 72 | 3 |
| 96–111 | 57 | 56 | 1 |
| 112–127 | 75 | 73 | 2 |
| **Total** | **400** | **381** | **19** |

With the [zero cycle](../../../zero_cycle/notes/AlignedZero.md) this gives the criterion without a label restriction in bases
$$
\begin{gathered}
 11,13,17,20,21,\quad23\text{–}48,\quad50,51,\quad53\text{–}63,\quad65\text{–}77,\\
 79,\quad81\text{–}89,\quad91\text{–}93,\quad95\text{–}108,\quad110\text{–}114,\quad116\text{–}126.
\end{gathered}
$$

Run [the verifier](verify_orbit_windows.py) with Python 3.10 or later and a C11 compiler. The full calculation in this note uses the following command.

```text
python -B verify_orbit_windows.py --words --jobs 12
```

The default omits the clock words and shorter-carry tests. The lower and upper radix options select any desired subinterval of the file. Use the separate checker in FiveSteps for the earlier 25 labels.
