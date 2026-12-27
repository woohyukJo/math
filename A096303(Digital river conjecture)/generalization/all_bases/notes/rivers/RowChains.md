# Consecutive returns to the same table

Fix a sufficiently large base $b$, $D=b-1=2^\alpha m$, and a nonzero doubling cycle $\chi_{i+1}=2\chi_i$ modulo $m$ of length $\ell$. All indices lie in $G=\mathbb Z/\ell\mathbb Z$ unless a lift to the integers is specified. A step at drift $d$ advances the index of the phase $x+d$ by one. A meeting permits unequal step counts.

Use the coefficients $a_0,C,\Delta=C-a_0$, the entrance widths $M,J=J_b$ of [RecordRuns](RecordRuns.md) and $P=b^p$, $Q=P/b$, $H=Dp$. Write $s=s_b$ and $F(x)=x+s(x)$. In a block of width $P^2$ the coefficient $B$ means local drift $P-H-B$. Set
$$
             N=\lfloor b^{1-0.008(\log\log b/\log b)^{1/3}}\rfloor,
          \qquad T=2N .
$$
By [DenseTables](DenseTables.md), [RaisedCoefficient](RaisedCoefficient.md) and the explicit $J$ of [PhaseBridgeSubdivisions](PhaseBridgeSubdivisions.md), $\Delta+T+10<J$ at large $b$. In particular $T+\Delta=o(b)$.

We first construct a chain of $N+1$ table origins in one experiment. On a set of exponents of positive lower density **all transitions exist**, with no hypothesis on the lower coefficients. We then give an exact formula for the transitions under two additional hypotheses.

## 1. Origins and actual maps

Use ordinary iteration at the single drift
$$
              d=P-H-C-T,\qquad 0\le x<W=b^2P^2 .
$$
In the successive groups of $b$ blocks with prefixes $bj+r$, $0\le r<b$, $0\le j\le N$, put $t=T-j$. The coefficient is $C+t-r$. The block with $r=t$ has coefficient $C$. The next occurrence of $C$ is $D$ blocks farther on. Put
$$
                Z_t=(bj+t-1)P^2+\lceil P/5\rceil P .
$$
This is the late origin of [TableRows, Section 1](TableRows.md). Indeed $t-1<b-1$ and the drift required there is exactly $d$. The row condition holds at all these origins. Use $M=2$ for the drift parameter of [SharedColors](SharedColors.md), independently of the entrance width denoted by $M$ here.

Index each origin's representatives by their **exit** phase from its $C$ block. This only rotates the indices by $2P+1-\lceil P/5\rceil$. They reach all members of the same terminal table $E_C$, one per exit index. Each first offset is $H+O_b(\log p)$. For $N<t\le T$ follow each such offset through the following $D$ blocks ending at the next $C$. These blocks have coefficients
$$
     C-1,\ldots,C-(D-t),\quad C+t-1,C+t-2,\ldots,C .                 \tag{1}
$$
Call the outgoing phase index $F_{p,t}(i)$ when the next $C$ table is reached. These are maps between copies of the **same indexed table**. They specify actual identifications of representatives at the respective origins, since the terminal visit in a given block at a given table index is unique.

At every good exponent of DenseTables all the maps are defined. At the rise in (1) there are at least $N$ blocks above $C$. Every entrance to the $C+N$ block has stable phase after the long preceding path and offset in $[0,P+H+2b]$ by the maximal step in the preceding block. Thus the goodness assertion with terminal index zero applies, regardless of the preceding descent. No independent random choice of a good exponent for each row is needed.

In particular, for the one tile of SharedColors there is an unbounded set of exponents at which all maps exist and colorings $\gamma_t$ of the table indices satisfy
$$
              \gamma_t(i)=\gamma_{t-1}(F_{p,t}(i))
                       \qquad(N<t\le T) .                           \tag{2}
$$
Every translate of the tile has all colors at every origin. This follows by intersecting the positive lower density of goodness with the sequence assertion of SharedColors. In particular each color occurs $\ell/r^\dagger$ times at each origin. The same experiment includes all shorter consecutive strings.

## 2. Counting at the rise

For $2\le j\le T$ use the two entrance ranges at $C+j$ of RecordRuns:
$$
 \begin{array}{ll}
   L:&0\le x\le M Q+3H/2,\\
   R:&P-JQ\le x\le P+H+o(p).
 \end{array}                                                       \tag{3}
$$
We permit an $O_b(p^{12})$ enlargement on the left of $R$ as in that note. At block 1 use instead $x\le Q+3H/2$ or $x\ge P-O_b(p)$, and at block 0 use $x\le 2H$ or $x\ge P-O_b(p)$, always with the same lower bound zero and upper bound $P+H+o(p)$. Define $\epsilon(x)=0$ in the left range and $1$ in the right. Use the local ranges at the indicated block. The corrected index at a boundary is the actual phase index minus $\epsilon(x)$.

**Counting lemma.** Enter a consecutive list $C+j,C+j-1,\ldots,C$, $2\le j\le T$, with stable phase and either allowed entrance. The path visits the $C$ table. From actual index $i$ at entry its final exit index is
$$
                         i-\epsilon(x)+(j+1)(P+1).                 \tag{4}
$$

**Proof.** The entrance estimates are [RecordRuns, Section 2](RecordRuns.md) through block 3 and RaisedCoefficient, Section 3, from block 2. We detail the additional time count. In each block write position $(k+1)P-1-y$ at clock $k$, starting at $k=0$. An update producing tentative depth at least $P$ holds the clock and subtracts $P$ from that depth. A left entrance in blocks $j\ge2$ gives an initial hold before $Q$ by the pivot $P-MQ$ of [PhaseBridgeBlocks, Section 3](PhaseBridgeBlocks.md). In block 1 the corresponding bound is by $Q/b$. A right entrance excludes an initial hold. Indeed the small-depth exclusion through $(\Delta+j+1)Q$ for $j\ge3$, or $(\Delta+4)Q$ in blocks 1 and 2, applies to the initial positive part and to any fresh entry. These same exclusions apply after the first early hold on the left. Thus the number of early holds is $1-\epsilon(x)$.

In a block above $C$ there can be only one further hold, a late one. After it the positive depth is $O_b(p)$, with negative magnitude at most $H+o(p)$, by the subcritical estimate on the remaining $Q$ cells. If this late hold occurs, the first crossing is at clock $P-1$ with a left entrance into the next block or at clock $P$ with a right entrance. In the former case the depth is negative and in the latter case the depth is polynomial. Without a late hold the next entrance is on the left at clock $P$. Indeed if the clock reaches $P$ the lower bounds of RecordRuns and RaisedCoefficient give just these left ranges. A crossing at $P-1$ without a late hold is impossible: the signed clock can be continued tentatively one step and a negative depth there would give only $O_b(p)$ at $P$, contradicting the same lower bounds. Equivalently the retention and waiting estimates there keep the final input positive.

For incoming and outgoing offsets $x,x'$ the number of steps is therefore
$$
                        P+1-\epsilon(x)+\epsilon(x').
$$
In block 0 the left entrance gives one reset at clock zero, one or two, while the right already has polynomial depth. The common positive-lead hit takes $\tau$ further steps to cross from the listed point, with final offset $H+O_b(\log p)$ as in [NextTables](NextTables.md). Thus the last count has $\epsilon(x')=0$. Summing proves (4). $\square$

This count applies to the permitted entrance at the rise itself without an assumption of good exponents.

## 3. Two hypotheses for an explicit formula

Write $\ell=gu$ with $g$ the largest divisor supported on primes dividing $b$. On the negative stable lift let $c_i$ be the first exact unit coefficient for the minimal rotation orbit of $-\chi_i$, and put
$$
                    v_i=C-c_i,\qquad 0\le v_i\le\Delta.
$$
The index here is periodic modulo $g$, since the minimal orbits are obtained by iterating $2^{b^p}$ for large $p$. Denote by $a_{*,i}$ and $V_i$ the first coefficient admitting macroscopic growth of the **exact** comparison on this orbit and its fastest limiting speed there. Thus $a_{*,i}\le c_i$, and when strict, $V_i$ is $1/b$ or at most $1/b^2$, by [CriticalLaunches](../comparison/CriticalLaunches.md).

Assume the following conditions only at the stages where they are used.

1. At $B=c_i+1<C$ the prescribed incoming offsets from fixed hits or fixed misses of the preceding block give a fixed table of hits or bounded misses on a density-one set of exponents, with $P+1$ steps and the predicted tags. This is the conclusion for finite menus in [TrackedLaunches](../comparison/TrackedLaunches.md). The signed table of [FiniteUnitBracket](../comparison/FiniteUnitBracket.md) also suffices when $d_i<c_i$.
2. At the first failed unit step specified below, its coefficient $B$ satisfies $B\le a_{*,i}$ on the tested orbit. A sufficient condition is $a_{*,i}\ge c_i-1$ on every orbit.

Neither condition is assumed in Sections 1–2. In condition 1 we can use finite menus starting from $E_C$ and proceeding one step at a time. For $B\ge c_i+2$ use FiniteUnitBracket, and at $B=c_i$ use [NextTables, Section 3](NextTables.md). These conclusions hold simultaneously for the finite menus at fixed base.

Define a lift on the integers by
$$
 \begin{split}
        h_i&=\min\{h\ge0:v_{i+h+1}\le h\},\qquad r=i+h_i+1,\\
        e_i&=\mathbf1_{\{C-h_i-1=a_{*,r},\ V_r=1/b\}},\\
        f(i)&=i+h_i+e_i .
 \end{split}                                                       \tag{5}
$$
Here $r$ is the index used in condition 2. The lifted function is nondecreasing and $f(i+g)=f(i)+g$. Indeed $r$ is the first $k>i$ with $k-v_k\ge i+1$, so is nondecreasing. If $r$ stays unchanged on increasing $i$ by one, $h_i$ decreases by one. A positive correction $e_i$ can be lost on this step only if the next coefficient would be above $a_{*,r}$, which condition 2 excludes.

**Theorem.** Under the two conditions, for a density-one set of large $p$ all transitions are given by
$$
                       \boxed{F_{p,t}(i)=f(i)+DP+t\bmod\ell.}        \tag{6}
$$
In particular the maps in (6) must admit (2) simultaneously for **each** eventual residue of $P\bmod\ell$, with the very same tile $T^\dagger$ of SharedColors. The colorings can differ between residues. Indeed each residue in this eventual cycle has positive density and (6) gives total transitions without requiring the goodness condition of Section 1. This makes (2) a finite restriction on (5).

## 4. One comparison across all remaining low blocks

From exit index $i$ after $C$, success in each ordinary block sends its phase forward by $P+1$. At descending step $h+1$ the orbit of the predicted tag therefore has index $i+h+1\bmod g$, since $g\mid P$. Thus the first $h_i$ steps succeed, and the next coefficient $B=C-h_i-1$ is below $c_r$. All preceding offsets are given by fixed hit formulas or fixed misses. Write
$$
                             q=D-t-h_i .
$$
There are $q$ blocks before the rise, counting this first failed unit step. Here $1\le q<b$ since $t+\Delta=o(b)$.

Place local position zero at the beginning of these $q$ blocks. Take one step from the given offset $x$ to clock zero in position $(k+1)P-1-y(k)$, with
$$
                         y(0)=H+B-1-F(x).
$$
Thereafter **keep the same clock** up to $qP$, stopping at the physical cut. Before any hold, on nonnegative depths the exact update is
$$
                          y(k+1)=F(y(k))+B-s(k).                     \tag{7}
$$
On negative depths the update is $y(k)+H+B-s(k+1)-s(-1-y(k))$. Indeed the original block prefix plus $0,\ldots,q-1$ incurs no carry, so the digits of the entire clock can be used. The negative formula is needed only for $k+1<qP$. The normalized phase of (7) belongs throughout to the orbit with index $r$, since the first step advances the physical index by one and $g\mid P$. All negative magnitudes are at most $H+o(p)$. To see this split at multiples of $P$. For $k=jP+l$, $0\le l<P-1$, the negative magnitude $z=-1-y$ has update $F(z)+j-B-s(P-2-l)$, so use the decreasing-clock estimate of [AnyStride](../comparison/AnyStride.md). The step at $l=P-1$ adds only $O_b(\log p)$ or decreases the magnitude, and fresh negative entries are at most $H+O_b(1)$. There are boundedly many pieces. Thus all fresh positive entries have size $O_b(p)$.

If $B<a_{*,r}$, all nonnegative portions have peak $o(P)$ by the definition of macroscopic growth with arbitrary entry clocks. No hold occurs. Either the final clock is $qP-1$ with an offset $O_b(p)$ on the left, or it is $qP$ with offset $P+o(P)$ in the right range of (3). The latter upper endpoint follows also from the last jump bound. The respective step counts are $qP$ and $qP+1$, including the first step. After row correction both give an advance by $qP$.

Suppose $B=a_{*,r}<c_r$. For a density-one set of $p$ the prescribed entrance gives a successful ordinary comparison at speed $V_r$. Indeed the proof of NextTables, Section 3, uses the ordinary density-one assertion at clock zero for a preceding miss, and at clock one after a preceding hit and its first negative step. Use CriticalLaunches at those clocks, with its change of variable from [TypicalLaunches](../comparison/TypicalLaunches.md). This is a finite union of exceptional sets. We claim uniformly on these successful inputs that
$$
                  y(qP)=qV_rP+o(P),\qquad
                  \max_{k\le qP}y(k)\le qV_rP+o(P).                 \tag{8}
$$
The upper bound is the limiting speed bound at the exact threshold, since every starting height is $O_b(p)$. For the lower bound put $L=V_rP$. A gap of at least $(p+1)^4$ below $bL$ at $bP$ is impossible on a successful path by [ExactAttainment, (5)](../comparison/ExactAttainment.md) and iteration. This use is uniform in the initial state. A gap of fixed positive fraction of $P$ below $qL$ at $qP$ would leave peak at most $qL+o(P)$ in the rest of $[qP,bP]$: above $qL$ the excess after subtracting $qP$ in time and $qL$ in space has coefficient $B$ until it reaches $L$. Every crossing into that chart has height $O_b(p)$ and is delayed by a positive fraction of $P$ by [LinearComparison](../comparison/LinearComparison.md). The late bound of ExactAttainment then excludes any macroscopic excess. This contradicts the bound at $bP$ and proves (8).

Since $q<b$ and $V_r\le1/b$, there is no hold. At the final input the depth is positive by (8) and the one-step bound. The crossing takes $qP+1$ steps. If $V_r=1/b$, the offset is
$$
                         (t+h_i+1)Q+o(P),
$$
in the left range. If $V_r\le1/b^2$ the offset is at least $P-Q-o(P)$, in the right range. Thus the corrected advance in all cases is $qP+e_i$.

There are $t$ blocks from the rise through $C$. Applying (4) to the corrected index, the total advance from exit $i$ is
$$
               h_i(P+1)+qP+e_i+t(P+1)=DP+h_i+e_i+t.
$$
This proves (6). $\square$

The [integer checks](verify_row_chains.py) compare the single long clock with direct iteration across block boundaries and test the step counts and lifted maps. The unconditional transitions in Section 1 are defined by the actual river. Identifying them by (5)–(6) needs the two specified conditions.
