# Fast cells give many choices of a common height

**Status.** Hand proof candidate for each integer $b\ge11$. This supplies the height selection in [VariableHeights](VariableHeights.md) without applying the entrance argument at a smaller scale. It uses the fast-cell estimates of [BandRows](BandRows.md) or [ShortBand](../comparison/ShortBand.md), and the finite digit construction of [FiniteBridge](FiniteBridge.md).

Write $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$, $T_e(x)=x+s(x)+e$. A label is a cycle of doubling modulo $m$. If $m=1$ all the assertions restricted to nonzero labels are empty.

## 1. A family of early positions

Fix a nonnegative drift $e$, an integer $C$, $0<\lambda<\mu$ and $0<\delta<1/2$. For all sufficiently large integers $h$ there are an integer $n$ and an interval $I_h$ of consecutive integer heights $r$ such that
$$
 \begin{gathered}
      h^{1-\delta}\le S=b^n\le h^{1-\delta/2},\qquad
      \lambda b^h<Dr<\mu b^h\quad(r\in I_h),\\
                 |I_h|\asymp_b S^2 .
 \end{gathered}                                                       \tag{1}
$$
For at least a fixed positive fraction of these heights the following holds. Put $P=b^r$. At one multiple $Y$ of $P^2$ the effective drift on $[Y-P^2,Y)$ is $P-Dr-C$. Consider the entire set of integer pairs
$$
             1\le\tau\le c_b S/n,\qquad 0\le w\le c_b S ,           \tag{2}
$$
where $c_b>0$ depends only on $b$. The points $Y-\tau P-1-w$ for each **nonzero** label of $1-C-\tau-w\bmod m$ have a common continuation under $T_e$. The same $Y$ works for all these labels, with a separate common value for each label.

The meeting counts are $O_b(S)$, and their pairwise differences are bounded by a constant depending only on $b$. In particular the leads and overshoots in (2) may both grow. There are $\gg_b S$ disjoint strings of $\gg_b S$ consecutive usable heights in $I_h$. A fixed finite list is eventually included, and $|I_h|/h\longrightarrow\infty$.

## 2. Joining the entries of a fast cell

Use an integer $A$ supplied by ShortBand, with the choice of FastBand there when $b\ge128$. Take $Q=S/b$. On an interval of length $SQ$ at local drift
$$
                           d_{\rm cell}=S-Dn-A
$$
there is an $\epsilon_b>0$ with the following property. From any integer point
$$
         iS+x,\qquad 1\le i\le\epsilon_b S,\qquad
               0\le x\le\epsilon_b S                                \tag{3}
$$
of a nonzero label, a path reaches
$$
                (Q-u)S-1-v,\qquad 1\le u\le U_b,\quad 0\le v\le V_b
                                                                    \tag{4}
$$
after $Q+1-i-u$ steps, staying in the interval. The bounds $U_b,V_b$ are fixed at the given base. We may decrease $\epsilon_b$ throughout.

We use the positive-lead part of the proof of [BandRows, Sections 2 and 4](BandRows.md) for $b\ge128$ and [ShortBand, Section 5](../comparison/ShortBand.md) for $11\le b\le127$. In local depth coordinates start at clock $i-1$ and depth $-1-x$. The first hold has tentative hitting clock $Q-u$, so the hit point and its step count are exactly (4) and the count just given. The constants can absorb the bounded number of steps needed to stabilize the phase. Before the last input the physical positions are below $SQ$ since the negative depth has magnitude below $S$, and the hitting input is at clock at most $Q-2$. This use of the local proof allows different phases at the same label.

Place a full square ending at $X$ with coefficient $A+D$ at any fixed external drift $d$. On the **last** subinterval of length $SQ$ the effective drift in local coordinates is exactly $d_{\rm cell}$. Indeed
$$
                 S^2-SQ=(b-1)SQ
$$
contributes the extra digit $D$. The hit in (4) now has position $X-uS-1-v$. These are precisely early positions for the square, with coefficient $A+D$.

Apply FiniteBridge to all the bounded pairs in (4) of nonzero labels. To use several labels at once take one target residue per cycle and choose the correction $k$ to that target on each cycle. In its formulas take $K=2+\max\ell$ over these cycles. Tied minima in its decreasing construction have identical residues, hence identical corrections. At row $J$ the offsets agree modulo $D$ within each label. Apply the one-carry operations to unequal pairs in the same label until each label is constant. This takes at most as many operations as there are entries. Other labels keep all equalities already obtained. They cannot join each other since doubling modulo $m$ preserves the label. All prefix choices of that proof are unchanged.

Consequently on these placements, from $Z+iS+x$ for $Z=X-SQ$ and (3), the common point for its label is reached in
$$
                         Q+1-i-u+N+k                               \tag{5}
$$
steps. Here $N$ is fixed by the finite inner list alone. All the meeting positions are below $X+S$ by Section 5 of FiniteBridge. This argument needs no estimate at the unit-speed coefficient of the outer problem.

## 3. Choosing the two prefixes independently

Choose $d>e$ with $d\equiv2-C\bmod D$. It will be the local drift just after the outer cut. Fix a terminating base-$b$ number $\xi=j/b^a$ strictly between $\lambda$ and $\mu$. Use Section 5 of FiniteBridge at external drift $d$ with auxiliary drift $d_0>d$ satisfying $d_0\equiv2-A\bmod D$ and $d_0-d>s(j)$. First select its inner exponent $n$ using
$$
                   Dn=U_1 b^\Lambda-E_0 .                           \tag{6}
$$
Here $\Lambda,E_0$ are fixed, and $U_1$ needs only a nonzero units digit and a prescribed digit sum. We can make that prescribed sum as large as needed before fixing $\Lambda,E_0$.

To verify (1) for every large $h$, let $L=\log_b h$, $\xi_1=1-3\delta/4$. Choose a fixed integer $a_1\ge2$ such that $b^{-a_1}<\delta/16$. Set
$$
          t=\lfloor\log_b(DL)\rfloor-\Lambda-a_1,\qquad
          U_1=\lfloor \xi_1 DL/b^{\Lambda+t}\rfloor b^t+u_1 .
$$
The leading factor has at most $a_1+1$ digits. Prescribe the sum of $U_1$ larger than $(a_1+1)D+1$ and fill the remaining sum in the lowest positions, including a units digit one. This uses bounded $u_1$ and $t$ tends to infinity. The rounding error in $U_1 b^\Lambda$ is at most $DL b^{-a_1}+O(1)$. Integrality in (6) follows from the prescribed sum. Thus $(1-\delta)L\le n\le(1-\delta/2)L$ for all large $h$.

The other prefix sets
$$
          X=U_2 b^\theta S^2,\qquad
                  D\theta=S-Dn-(A+D)+1-d_0 .
$$
Since $\theta+2n=o(h)$, start $U_2$ with $j b^{h-a-\theta-2n}$ and fill the remaining digit sum $d_0-d-s(j)$ at fixed low places with a nonzero units digit. This gives $X=\xi b^h+o(b^h)$. Thus the location in (1) and the scale $S$ can be arranged simultaneously.

## 4. Passing from the outer square to the fast cell

Choose $0<\beta<\min(\epsilon_b/10,1/(20b))$ fixed at this base. Take $I_h$ to be the integers satisfying
$$
                  Z+2\beta S^2\le Dr<Z+3\beta S^2                  \tag{7}
$$
and retain those with
$$
                 Dr=Z+iS+x,\qquad 3\beta S\le x\le4\beta S .
$$
These conditions give (1). There are $\beta S+O(1)$ full rows in (7), and $\beta S/D+O(1)$ consecutive retained integers in each full row. In particular the retained fraction tends to $\beta$.

For any such $r$, put $P=b^r$ and choose
$$
                 Y=V b^\omega P^2,\qquad
      D\omega=P-Dr-C+1-d,\qquad s(V)=d-e,\quad b\nmid V .
$$
The exponent is an integer and positive for large $h$. The preceding square has the stated drift, while the drift on offsets beyond $Y$ is $d$ through width $b^\omega P^2$. This width contains all positions used below.

Take $c_b=\beta/(16(D+1))$ in (2). Starting at $Y-\tau P-1-w$, the first step has position $Y-(\tau-1)P+z$ with
$$
              z=Dr-1-C-F(w)-s(\tau).
$$
As the row index $l$ decreases from $\tau-1$ to 1, the successive offsets obey
$$
                      z\gets F(z)-C-s(l-1).
$$
These are the two complements in the last square, valid while $0\le z<P$. The initial error from $Dr$ is at most $1+|C|+2w+\tau$. Within $[Z,X)$ we have
$$
                    s(z)+d=S-Dn-A+s(z-Z).
$$
Thus the error in one further increment relative to $S$ is at most $(2D+1)n$ for large $h$, using $s(z-Z)\le D(2n-1)$ and $s(l-1)\le Dn$. The sum of all errors, including the initial one, is at most
$$
                  (2D+4)c_b S+1+|C|<\beta S .
$$
This estimate validates the range by induction. Even after $\tau-1$ increments the row number is below $4\beta S+1<Q$, and the low offset stays between $2\beta S$ and $5\beta S$.

After exactly $\tau$ steps the path is therefore at
$$
           Y+Z+(i+\tau-1)S+x',\qquad
                            2\beta S\le x'\le5\beta S .
$$
Its row and offset satisfy (3). In the new local coordinates $Y+e\equiv d$ and $Z+d\equiv d_{\rm cell}\pmod D$, so the label is unchanged. In particular the row at the fast cell uses the translated residue, including its prefix. Apply (5). The total count is
$$
                  \tau+Q+1-(i+\tau-1)-u+N+k
                         = Q+2-i+N+k-u .                            \tag{8}
$$
The outer lead has cancelled. The two terms $k,u$ range over fixed finite sets. Also $X+S=O_b(r)$, so the inner computation stays in the part with drift $d$. This proves all assertions. $\square$

**Scope.** The row windows do not assert that every earlier river visits one of them. In the entrance argument the point of (7) is to vary a single height over a set of positive relative size, long enough to avoid all exceptional launches for the two paths simultaneously.


### Formal scope

[The joint bridge](../../lean/Classification/General/JointBridge.lean) treats all cycles at once. At row $J$ it pairs each entry with its own least nonnegative residue modulo $D$. Thus the reference values agree within a label. The two independent prefix choices are proved with [integer powers](../../lean/Classification/General/PrefixWindow.lean). For any integers $0<l<r\le q$ and $b^t\le h<b^{t+1}$, [the rectangle theorem](../../lean/Classification/General/JointRectangle.lean) selects $lt<qn<rt$ and places $X$ just above $j b^{h-a}$ with error less than $b^{h-a-L}$ for any fixed $L$.

[The inner translation](../../lean/Classification/General/FastCell.lean) proves (5) from the local exit (4). [The outer transfer](../../lean/Classification/General/OuterTransfer.lean) and [the two placements together](../../lean/Classification/General/FastPlacement.lean) give (8). The theorem `FastPlacement.pair_timed` includes the correction terms and the actual endpoint. Its hypothesis `FastExit` still requires a proof of the local dynamical estimate for the chosen coefficient.

The [height construction](../../lean/Classification/General/FastHeights.lean) now supplies a whole family under exactly that local exit condition for a fixed ratio $1/K$, with $K\ge6b$. Here is the counting version. Put $B=\lfloor S/K\rfloor$ and $R=\lfloor B/D\rfloor$. Use the entire interval $Z+2BS\le Dr< Z+3BS$. For each $2B\le i<3B$ take the $R$ consecutive heights starting at $\lceil(Z+iS+3B)/D\rceil$. These $BR$ heights are distinct and the whole interval contains at most $4KBR$ integers, by [the row count](../../lean/Classification/General/HeightRows.lean). The common window of outer leads and overshoots is arbitrary and fixed before the height is chosen. The explicit sum of errors in `OuterBudget` also applies to individual growing leads and overshoots.

**Reproduction.** The [coordinate examples](verify_last_reset.py) test the two digit complements, the prefix of the last subinterval, the residue and the cancellation in (8). They do not determine the width $\epsilon_b$. For the fast input use [the arithmetic of FastBand](../comparison/verify_fast_band.py) from base 128 and [the small-base certificate](../comparison/verify_short_band.py) below it.
