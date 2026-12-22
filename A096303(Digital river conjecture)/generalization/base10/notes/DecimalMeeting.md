# The three decimal digital rivers

Let $s=s_{10}$ be decimal digit sum and $T_e(x)=x+s(x)+e$, where $e$ is any fixed nonnegative integer. Use starts $x\ge0$, $x+e>0$. We say that two starts meet if some iterates agree, with independent iteration counts.

**Theorem.** The meeting classes are exactly the three sets distinguished by
$$
 \gcd(x+e,9)\in\{1,3,9\}.
$$
Thus $R_{10}(e)=3$. For the ordinary decimal river, a positive integer $x$ meets $\gcd(x,9)$.

The argument uses finite comparisons with integer and rational checks. The [Lean proof](LeanDecimalComplete.md) covers all three cycles and includes an alternative direct ending for the [unit cycle](LeanDecimalUnits.md). The purpose of the numerical work is to establish uniform inequalities and local passage data used at arbitrarily high powers.

## 1. The unit cycle

We have $T_e(x)+e\equiv2(x+e)\bmod9$. The three possible gcd values therefore cannot mix. The [zero-label theorem](../../zero_cycle/notes/AlignedZero.md) treats gcd 9. [DecimalThree](DecimalThree.md) treats gcd 3. We prove sufficiency on the remaining cycle, that of the six units modulo 9.

The terminal choice in [DecimalTerminal](DecimalTerminal.md) gives three nested scales. Two changes of digit sum align the six remaining times with the six powers of 2 modulo 9. After a final carry, [PowerDrift](../../all_bases/notes/rivers/PowerDrift.md) then merges the resulting positions at equal times. The [first passage theorem](DecimalPassage.md) supplies the six requisite inputs. We show that every earlier unit orbit on arbitrarily large initial ranges reaches such an input. This route uses the ordinary comparison throughout, independently of the three-pair reduction.

## 2. Blocks and clock conventions

Use $h$ and $M$ of DecimalTerminal with its least choice of $N$ of the prescribed sum. Set
$$
 H=9h,\quad P=10^h,\quad B=P^2,\quad Q=P/10,\quad R=P/100,\quad L=P/1000 .
$$
The four consecutive prefixes $M-3,M-2,M-1,M$ at width $B$ have respective local drifts $P-H-c$ for $c=5,4,3,2$. Indeed $M$ has final digit 9 and $s(M)+e=P-H-2$. Use all unit starts below $(M-4)B$. The digit length up to that cutoff is $O(P)$ by the choice of $M$. Thus each orbit first crosses the cutoff with overshoot less than $B$. The preceding block with prefix $M-4$ has drift $P-H-6$, so the overshoot into block 5 is at most $P+H$ by the bound $2H$ on suffix sums.

By [DecimalGate](DecimalGate.md) it suffices to reach block 3 at offsets in
$$
 [0,Q+9H]\quad\text{or}\quad[P-o(P),P+H+o(H)] . \tag{1}
$$
All the error estimates below are uniform over the indicated starts.

In block $c$ let $Z$ be local position and put $Z=(i+1)P-1-w$, initially at $i=0$. Write $F(x)=x+s(x)$. One actual update has tentative comparison output
$$
 W=\begin{cases}
 F(w)+c-s(i),& w\ge0,\\
 w+H+c-s(-1-w)-s(i+1),&w<0 .
 \end{cases} \tag{2}
$$
At $W\ge P$ keep $i$ and replace $w$ by $W-P$. This is a repetition at input index $i$. Otherwise set $w=W$ and advance $i$ by one. The residue $w-i+c-1$ is the negative of the shifted physical residue and stays a unit. Every reset is nonnegative of size at most $H+c$. On uninterrupted portions the comparison residue doubles, and translation to a local coefficient keeps unit membership.

While $w<0$, $y=-1-w$ obeys $y'=F(y)-c-s(P-2-i)$ up to the input at $P-2$. Thus by [AnyStride](../../all_bases/notes/comparison/AnyStride.md) the negative magnitudes are at most $H+o(H)$ from the entry bound $H+O(1)$ or an initial allowance $H+o(H)$. This validates $w>-P$ at every input. An arrival at the next boundary at $i=P-1$ with $w<0$ has small offset $-1-w$. Otherwise at clock $P$ its offset is $P-1-w_P$, with a possible negative $w_P$ bounded in magnitude by $H+O(1)$ from the preceding nonnegative input. Stop at a prior small arrival whenever appropriate.

The following three observations are useful.

* A repetition at $i\ge(c-2)Q+\delta P$ for fixed $\delta>0$ leaves polynomial nonnegative heights through the end of the block. On the rest of the length-$Q$ interval beginning at $(c-2)Q$ the local coefficient is 2 with entries delayed by at least $\delta P$. Subsequent ones have coefficient at most 1. Apply [UnitForward](UnitForward.md) successively. There is no further repetition and the arrival is small or in the second interval of (1).
* If a level $J$ equal to $Q+R$, $7Q$ or $9Q$ is attained, the state stays at least $J-H-o(H)$ until a repetition or the end. Each fall gives a deficit $z=J-1-w$ at most $H+O(1)$. For $z<R$ the continuing rule is $F(z)-s(J-1)-c+s(i)$. Complementing $i$ below $P$ gives fixed reverse coefficient $H-s(J-1)-c$. The reverse estimate gives the bound, verifying $z<R$ by first crossing.
* In block 5 at clock $3Q$ the local coefficient is 2, and in block 4 at clock $Q$ it is 3. Provided there is no repetition thereafter, the state reaches $7Q$ or $9Q$, respectively, by the end. A nonnegative input is a checkpoint for [UnitExit](UnitExit.md) or Section 1 of DecimalGate on the new clock. A negative input gives a nonnegative state on local clock 1 or a negative input of size $o(H)$, hence a large positive one at 2. At coefficient 2 a zero input on clock 1 is excluded by the unit condition. Thus the same exit estimates apply. The leading clock digits add without carry up to the last input.

## 3. A split at the first tenth

In block 5 consider the first arrival at clock $Q$. We prove
$$
 w_Q\ge Q+R-H-o(H)\qquad\text{or}\qquad
 w_Q\le Q+6L+o(P). \tag{3}
$$
Keep only the suffix from the last reset in $[4R,Q)$ if present. If $Q+R$ is attained on this suffix the first alternative follows by retention. Otherwise consider $i=4R+jR+u$, $j=0,\ldots,5$, $0\le u<R$. On a nonnegative excess $x=w-(Q+jL)$ the exact equation is
$$
 x'=F(x)+2-s(u).
$$
Indeed $s(i)=4+j+s(u)$, while $s(w)=1+j+s(x)$ for $0\le x<(10-j)L$. Entries from below are $O(H)$ and an original reset cannot reach the pivot. A checkpoint $x\ge u$ through clock $L$ forces the target $(10-j)L$ by that target clock, contrary to the exclusion of $Q+R$. In particular the excess cannot be nonnegative at a present clock zero. On the first $L$ clocks every present input therefore satisfies $x\le u-2$ by the unit condition.

We give the small detail needed to allow the larger entry bound here. In the last $D=L/10$ clocks before $L$, subtract $9D$ in both coordinates. The translated excess begins absent by strict lag. Old fresh entries are below that pivot, and crossings from below inject at most $9\log_{10}D$ by $F(9D-1)$ and the prefix cost 9. The strict-lag estimate of UnitForward gives $x_L\le9D+D/4$ whenever present. This also covers a new portion beginning in the last $D$ clocks.

On $L\le u<2L$ a nonnegative excess above $L$ now has coefficient 2 with entries delayed by at least $D/O(h)$ since the gains are $O(h)$. Each new entry into $x$ itself is below the pivot by at least the same initial gap. UnitForward gives a polynomial peak above $L$, using subadditivity on the position when needed. Subsequent length-$L$ intervals have coefficient at most 1 on this excess. Hence $w$ at the end of each interval where the suffix is present is at most $Q+(j+1)L+o(P)$. This proves (3).

## 4. Passing the two remaining blocks

At $i=Q+t$ in block 5, while $w\ge Q$ below $P$, put $x=w-Q$. The rule on $x$ is (1) of [DecimalEarly](DecimalEarly.md) with coefficient **five**. The clock and position each lose a digit of weight one. A repetition occurs when this excess reaches $9Q$.

In the smaller case of (3), [DecimalSpeed](DecimalSpeed.md) excludes a repetition through input index $3Q+\delta P$, where we may take $\delta=10^{-7}$. Each entry from below $Q$ gives excess $O(H)$ and is covered by the same bound. An input below $Q$ cannot directly repeat. In the larger case of (3), the early passage theorem of DecimalEarly forces a repetition by index $3Q-1$. Indeed the comparison would reach even $P$ by local clock $2Q$ and stays nonnegative before the hit. The reset is small and all new entries above $Q$ are covered by the preceding delay estimate on the same clock. Thus again there is no repetition in $[3Q,3Q+\delta P]$.

A later repetition gives the late-reset conclusion. If there is none, the observation at $3Q$ gives $7Q$ by the end and retention applies. Thus arrivals in block 4 have offsets in
$$
 [0,3Q+H+o(H)]\quad\text{or}\quad[P-o(P),P+H+o(H)] .
$$

In the first interval $w_0\ge7Q-1-H-o(H)>6Q$. On the excess over $6Q$ the coefficient is 10 up to the target $P$, so Section 2 of DecimalGate gives the remaining $4Q$ by clock $4Q/10<Q$. From the reset [DecimalWindow](DecimalWindow.md) rules out another repetition through input index $2Q+\delta P$, since the coefficient is 4 on the original clock, with nonnegative entries of size $O(H)$. For the second interval the initial nonnegative height, if present, is $o(P)$, so the same exclusion holds directly. A later repetition gives the late-reset conclusion. Otherwise the observation at $Q$ forces $9Q$ by the end. Retention and the arrival convention prove (1).

Thus every unit start below the cutoff reaches the common point of DecimalTerminal. The cutoffs tend to infinity, so any two fixed unit starts meet. Together with the other labels and the modular obstruction this proves the theorem. $\square$

## 5. Finite checks and dependencies

The unit proof uses the following six scripts in this directory with standard Python. Their rational comparisons use exact arithmetic.

| Script | Scope |
|---|---|
| [verify_decimal_terminal.py](verify_decimal_terminal.py) | The six first-passage signatures on the last word and both changes of digit sum |
| [verify_decimal_passage.py](verify_decimal_passage.py) | The cell inequality at width 64 per bin and the final 99 possible deficits |
| [verify_decimal_gate.py](verify_decimal_gate.py) | The speed-ten starts and delayed coefficient-three starting cases |
| [verify_decimal_window.py](verify_decimal_window.py) | The shorter grid proof at coefficients 3 and 4 |
| [verify_decimal_early.py](verify_decimal_early.py) | The speed-ten comparison at coefficient 6 and the coefficient-five induction |
| [verify_decimal_speed.py](verify_decimal_speed.py) | The cell inequality at width 20 per bin and the two longer grids |

The signed induction for residues 3 and 6 has its own prerequisites in DecimalThree. The checks here supply just the finite ingredients identified in the cited unit proofs.
