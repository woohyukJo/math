# Generating the small-base comparison data

**Status.** Hand proof candidate with finite integer and rational checks. The [driver](verify_generated_cycles.py) takes a range of radices. It generates the cycles, the phase groups, the coefficients and every comparison in this note. The earlier lists of parameters play no part in the calculation.

**Claim.** For every nonzero stable doubling cycle in bases $11$ through $127$ the hypotheses of [EntranceChain, Section 4](EntranceChain.md) hold. Consequently every pair of starts on that label meets at every fixed nonnegative integer drift.

There are two main savings. First, one interior cell can serve at every intermediate digit of an entire signed word. Second, when the comparison at a coefficient one below the common exit is inconclusive, a loss on a single phase can certify the first unit line of an entire group. The two arguments concern different sides of the comparison.

## 1. Data and notation

Fix $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$ and $F(x)=x+s(x)$. Use the representatives $d_p$ on the **negative** stable lift in doubling order, starting at the least positive representative. Write $\ell$ for the period and $G$ for its largest divisor supported on the primes of $b$. The calculation checks $G=\gcd(\ell,b^4)$. A group is an index class modulo $G$. On it we use
$$
       x(t+1)=F(x(t))+a-s(t),\qquad x(t)-t+a-1\equiv d_{p+t}\pmod D .
                                                                    \tag{1}
$$
Here $p$ is the normalized phase index, even for a later entry. The exact rule stops at a negative output.

As in [ShortCarry](ShortCarry.md) put $L=b^2$, $Q=b^3$, $M=b^4$, $B=b^5$. Denote the exact peak and speed-$b$ thresholds on group $i$ by $c_i,g_i$. We need a common early coefficient $C$, floors $f_i\le c_i$ and lower bounds for $g_i$. Early passage on a group means the two clauses of [WeightedBridge, Section 1](WeightedBridge.md), restricted to this group. At $f_i$ it forces $c_i=f_i$, since a fixed sufficiently large admissible input must reach arbitrarily high powers. Such a group can be marked with right width one.

## 2. A word of length $b^4$ from cells of length $b^3$

For an integer $-b/4\le a\le2$ and integers $4\le h\le16$, $1\le e_0\le3$, $1\le j_0\le2$, set
$$
      \Gamma=hD+\lfloor b/3\rfloor,\qquad E=e_0L,\qquad R=j_0b .
$$
Require $\Gamma+E<Q$ and $R<Q$. At $b<22$ use $a\ge-1$, $h=4$, $e_0=j_0=1$. The signed lower comparison on the $M$-word uses
$$
   G_4(y)=y+s(y\bmod M)+\lfloor y/M\rfloor,\qquad
   G_4^-(y)=\min_{\substack{y\le z<M\\ z\equiv y\bmod D}}G_4(z).
$$
At each input clock $t$ clip down to the largest value on the current progression at most
$$
        \min(M-\Gamma,t+E),\qquad
        \text{with the additional ceiling zero for }t\le R .
$$
Require clipped inputs strictly above $-B$. The update is $G_4^-(y)+a-s(t)$. A lower value on the next progression may always be used.

Fix a group $i$ and let $g=\gcd(\ell,Q)$. Choose $Y_p$ for $p\equiv i\bmod G$ and $Z_p$ for $p\equiv i\bmod g$, with
$$
  M-B<Y_p\le-\Gamma,\qquad -Q\le Z_p\le E,\qquad
  Y_p+a-1\equiv Z_p+a-1\equiv d_p\pmod D                            \tag{2}
$$
where each congruence is imposed on the domain of its variable. Use the following cells. Their indicated phases are the phases at the **starting clocks**.

| Clock interval | Phase restriction | Initial height | Required final lower bound |
|---|---|---:|---:|
| $[0,Q]$ | $p\equiv i\bmod G$ | $Y_p$ | $Q+Z_{p+Q}$ |
| $[Q,2Q]$ | $p\equiv i\bmod g$ | $Q+Z_p$ | $2Q+Z_{p+Q}$ |
| $[M-Q,M]$ | $p+Q\equiv i\bmod G$ | $M-Q+Z_p$ | $M+Y_{p+Q}$ |

In the middle row require all clipped inputs to be nonnegative. This permits the following translation.

**Cell lemma.** The three tests imply the lower word of [OrbitWindows, Section 2](OrbitWindows.md) with the parameters above.

Take an interior cell starting at $kQ$ for $1\le k\le b-2$, and write $u=(k-1)Q$. Translate the second row by $u$ in both clock and position. There is no carry in the high clock digit, so $s(t+u)=s(t)+k-1$ on its inputs. For any clipped height $y$ there, the candidates for $G_4^-(y+u)$ are translates of a subset of the candidates for $G_4^-(y)$. In fact subtracting $u$ gives nonnegative positions $z\ge y$ with $z+u<M$ and $s(z+u)=s(z)+k-1$. Hence
$$
             G_4^-(y+u)\ \ge\ G_4^-(y)+u+k-1 .
$$
The time cost cancels the last term. The translated input fits the ceiling since $t+u+E\le M-Q-1+E<M-\Gamma$ for these cells. The phase condition is unchanged. This proves every interior update, starting from $kQ+Z_p$. The first and last rows now concatenate with these translates by decreasing to the prescribed endpoint values. At the end the phase has advanced by $M$, still in the same group. This proves the lemma. $\square$

The [cell calculation](three_cells.h) starts the arrays at the greatest admissible heights below their respective ceilings and decreases entries whenever a displayed inequality fails. Only a complete sweep with no changes certifies (2) and the three rows. The order of the search and its iteration limit are immaterial to validity.

## 3. Recovery and the last cell

Here are the remaining hypotheses for the signed word to give early passage. We use the recovery proof of [ShortCarry, Sections 2–4](ShortCarry.md) with the interval bounds and coefficient translation of [OrbitWindows, Sections 2–3](OrbitWindows.md).

At coefficient $a+\eta$ with $0\le\eta<D$, compare $y=x+\eta$ to the signed word at $a$. The residue agrees and the update gains the additional term $s(x)+\eta-s(x+\eta)\ge0$, a multiple of $D$. If a larger carry causes loss of the lower bound at a multiple $W$ of exact order $k$, set $K=Dk$. At the first loss the translated output is at least $W+1+a-K$ and at most $W-\Gamma-D$ by congruence. Thus $k\ge h+2$. The clock is within $K+E$ of $W$. The reverse test must restore $y\ge W$ at some clock between $W$ and $W+R$. At that clock the zero ceiling at the beginning of the word allows the comparison to resume.

For completeness, the tested recovery range is as follows.

* Below $K=b^3$ use the interval test of OrbitWindows with the specified $E,R$ and all rotations at a singleton. For $b<22$ continue this test to $K<b^4$. The signed charts are valid by $K+2b+1+(K+E+R)(3K+2b)<b^k$ for $k\ge h+2$. This holds at six with $E\le3b^2,R\le2b$ for $b\ge11$, and the left side then grows at most quadratically.
* For larger $K$ use the reverse graph of [BlockPotentials](../comparison/BlockPotentials.md). Below base 22 use its (8) as in ShortCarry. Otherwise use the shorter test of OrbitWindows, Section 3, with allowance $e_0$. The block exponent used is three below 44 and two thereafter. Each test is a strict inequality involving $((b-1)/b)^a$ on the right. The least admissible coefficient in the search range is therefore sufficient for all larger choices. Every chosen coefficient must satisfy this bound.

A crossing with $y\ge T$ but $x<T$, for target $T=b^n$, maintains the lower bound as well. Indeed $x\ge T-\eta$ implies $s(x)\ge Dn-\eta+1$, hence $y'\ge T+a+1$ for inputs before the deadline. The argument of OrbitWindows permits the first negative output from starts at clocks zero and one through a fixed initial interval. From sufficiently large starts at any of the finitely many initial clocks the comparison stays positive. Every interruption below $T$ ends before $T-M$.

It remains to force the actual hit. At $T-Q$ the attached lower height is at least $T-Q+Z_p$, where $p+Q\equiv i\bmod G$ since $G\mid T$. In the terminal check start instead at $B-Q+Z_p$ at clock $B-Q$, and run the lower progression envelope up to the target $B$ without clipping. Require inputs at least $D$ until a hit. In the deficit coordinate $v$ this is exactly the upper comparison
$$
        v'=F^+(v)-a-s(u),\qquad u=Q-1,\ldots,0 ,
$$
where $F^+$ is the progression maximum. This follows by complementing the five digits of both inputs, and the same rule applies at any larger target. The true deficit is $v+\eta$ in translated coordinates. Up to the actual hit,
$$
                 v'=F(v+\eta)-a-2\eta-s(u).
$$
For $v\ge0$ subadditivity bounds $F(v+\eta)-2\eta$ by $F(v)$. For $v<0$ the expression equals $2v<0$. Thus the computed upper bound persists up to its first negative output.

Suppose this output is $-1-w$ with $\tau$ clocks still available. All lifts $\eta\le w$ have already succeeded. If $\tau\ge1$ one further input suffices whenever
$$
              2(\eta-1-w)-a-\eta-s(\tau-1)<0 ,
$$
since a remaining nonnegative actual deficit is below $b$. This is the sharpened terminal test of OrbitWindows with only $Q$ final inputs. Take the minimum allowable lift over all terminal phases, capped at $D-1$. We have now proved early passage on the group at every integer coefficient from $a$ through the certified lift.

The three rows and the terminal test require
$$
            \ell/\gcd(\ell,Q)+3\ell/G
$$
cells of length $Q$ for a successful group. This count accounts for the possibility that the interior phases occupy a larger class than the boundary phases.

## 4. Obtaining and marking the floors

The [upper test](group_floors.c) uses the skip rule in [SuffixEntrance, Section 3](SuffixEntrance.md) with the ceilings of ShortCarry, Section 1. At test coefficient $a'$ use
$$
 H=6D+\max(0,a'),\qquad
 V=H+D\quad(a'\le0),\qquad V=H+2D\quad(a'=1).
$$
The short reference has coefficient at most $a'-1$, so it is nonpositive. For a decrease less than $V-H$ use the translation of ShortCarry. For a decrease of at least $V-H$ the ceiling $V$ is invariant, using $F(x)\le V+D$ on $[0,V]$ if $a'\le0$, and $s(x)\le D+8\le2D-1$ if $a'=1$. This proves the short-cell return even on a skipped interval. The four-digit upper test has peak below $b^5-D$ including all skips. The induction of ShortCarry therefore proves $c_i\ge a'+1$ on that group.

For each group we try the floor at the signed passage coefficient, then one lower if necessary. Without a signed passage we start with the proposed floor two. A proof at the final floor is mandatory. The following rules produce the input to the entrance theorem.

1. Where the signed passage covers the floor, use it to mark the group with width one.
2. In the absence of such a mark, if a common exit at $C$ is available with all floors $C-1$, the test of [SinglePhaseLoss](SinglePhaseLoss.md) can mark a group at $C$ with width three. Every use checks both the initial order and the potential inequality of that note. The unbounded order argument there only requires a loss at one initial phase.
3. Below 22 and on cycles still without any mark, take $C$ equal to the largest proved floor. At each floor and at $C$ supply any missing exit by the [centered inverse test](CenteredCells.md), Sections 2–5. The group period $\gcd(\ell,Q)=G$ is checked here. The [inverse calculation](centered_cells.c) keeps the gaps in the unsafe input sets. Its recovery through orders with $K<b^4$ uses the enlarged horizon $K+Q$ and orders starting at 16. For $K\ge b^4$ use (8) or (9) of CenteredCells. Thus all groups in this step are marked with width one.

In the other cases the common coefficient is the largest signed passage coefficient, and the calculation requires that every signed interval contain it. Unmarked groups need only their floors, the common exit and a right width of one. A spare unit on a group is used only with verified early passage at $C-1$.

## 5. From the comparison data to the claim

The lower bounds on $g_i$ come from the [ordered potential](../comparison/OrderedCharge.md) and the forward graph in BlockPotentials. For graph height $V_*$, block exponent $k$, $r=(b-1)/b$, $L_r=1+\cdots+r^{b-1}$ and the loss $\epsilon$ of that proof, use an integer bound $\gamma$ only when
$$
                  (1-\epsilon)V_* r^{\gamma-1}>L_r^{k-1}.
$$
Up to base 22 take exponent four and, if $\ell\mid b$, restrict to the correct phase at slot zero as in [NeighborFloors](NeighborFloors.md). Above 22 try the ordered estimate first, supplementing it with exponent three when needed. Each use of a width three also checks the common weight inequalities in SinglePhaseLoss, Section 4.

Finally apply [EntranceChain, Sections 4 and 6](EntranceChain.md). The checker determines the number of blocks by the cyclic order of the marks, then verifies the two time exclusions on every group, retaining the order of the groups immediately before and after a hold. This proves the claim. $\square$

## 6. Reproduction and scope

Run this command from the present directory with assertions enabled, Python 3.10 or later, and a C11 compiler.

```text
python -B verify_generated_cycles.py --jobs 12
```

The [driver](verify_generated_cycles.py) enumerates cycles modulo the odd part of $D$ and independently enumerates their lifts on the multiples of $2^\alpha$. It calls [orbit_words.c](orbit_words.c) in generation mode for [the three-cell search](three_cells.h). Its bisection on the first cell merely proposes a starting coefficient. The same applies to the order in which delays and ceilings are tried. Every accepted bound uses a complete check of the final inequalities. A failed search supplies no lower or upper bound.

There are 400 nonzero cycles containing 5,186 residues, in 1,278 groups. The signed search certifies 1,277 groups. The final sweeps use 20,836 cells, with 55,812 cells including the search. The upper comparisons certify all 1,278 floors. The single-phase argument gives 29 marks, including one using the additional shifts of SinglePhaseLoss. There are 20 centered tests and 16 corresponding recovery tests. For 393 cycles the scalar weight inequality suffices throughout. Five require a mesh of order three and two a mesh of order four.

Global heights and clocks in the signed word are held in signed 64-bit integers. Inside a cell the position is split at multiples of $Q$. The high part is in $[-b^2,b^2)$ and the low part in $[0,Q)$ at each lookup. The progression extrema are computed as in ShortCarry, Section 5. The finite recovery and graph calculations retain the size checks of their respective proofs.
