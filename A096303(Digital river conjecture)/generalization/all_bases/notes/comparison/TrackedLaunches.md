# From a single tracked comparison to typical one-unit launches

Let $b$ be sufficiently large and keep the one-unit coefficient $a=c+1\le C$, the minimal orbit $\mathcal P$ and the notation of [AlignedRecords](AlignedRecords.md). Write $D=b-1$, $F(x)=x+s_b(x)$. Suppose **one** ordinary nonnegative path at $a$ from a fixed clock satisfies
$$
                 x(t)=t+O_b(L(t)b^{\gamma\sqrt{\log_b L(t)}}),
   \qquad L(t)=\log(3+t),\qquad 0\le\gamma<\sqrt{2/D}.               \tag{1}
$$
This includes any path with logarithmic error times a fixed power of the iterated logarithm, using a positive $\gamma$ if needed.

**Theorem.** At every fixed clock and normalized phase on this orbit, outside a negligible set of inputs as defined in [LocalLaunches](LocalLaunches.md), the ordinary path is nonnegative forever and eventually has the fixed table of AlignedRecords. It has the same error bound (1). At a missed tag every sufficiently large ordinary input at clocks zero and one in the appropriate progression has this property.

In particular consider the local physical block of coefficient $a$, width $P^2$ and drift $P-Dh-a$ with $P=b^h$. Use the input offset from a given bounded miss or fixed early formula in [NextTables, Section 3](../rivers/NextTables.md), with predicted comparison tag in $\mathcal P$. For a density-one set of $h$ the block gives a listed hit or bounded miss and uses $P+1$ physical steps. This works simultaneously for any fixed finite menu of the indicated inputs.

## 1. The first ordinary part cannot fall below the pivot

The error in (1) is $o(L(t)^2/\log L(t))$. Let $\mathcal E$ be the stabilized table of AlignedRecords. At signed order $j$ the transfer from any record to the next has error from the local line at most
$$
                          C_b j b^{\gamma\sqrt{\log_b j}}
$$
by its realization on the given path. This holds simultaneously over the table. At clock $i=1$ or $2$ suppose the local position in that transfer is $z_i=Dj+O_b(\log j)$. We claim it is an ordinary successful input, in the sense of the theorem.

Take $\gamma<\gamma_1<\gamma_2<\sqrt{2/D}$ and
$$
                  T=\left\lceil j b^{\gamma_1\sqrt{\log_b j}}\right\rceil .
$$
Choose the least power $W$ of $b$ above $4T$. On the portion in $[0,W)$ the complementary variable $W-1-z$ has decreasing clock $W-1-t$ and coefficient $-a$. The reverse bound [AnyStride, (2)](AnyStride.md) with exponent $\gamma_2$ permits an increase from the initial floor of at most
$$
                  O_b(W b^{-\gamma_2\sqrt{\log_b W}})=o_b(j).
$$
The same bound from this floor controls any new deficit after a return from above $W$, since the entry then is $O_b(\log W)$ by the clock cost. Thus no negative output occurs before $T$, by first crossing. From $T$ onward the realized error bound itself makes all positions positive until the next record. The updates from $i$ therefore use the ordinary rule at $a$. The listed hit or missed position at clock length $b^j$ permits indefinite ordinary continuation by AlignedRecords, Section 3. This proves the claim.

## 2. Varying the order

For a bounded miss $[e]$ the signed transfer gives at clock one
$$
                             z_1=Dj+a-2-F(e).
$$
These successful inputs exhaust the tail of the specified progression as $j$ varies. Clock zero follows by applying one ordinary step. For an early pair $(\tau,w)$ put $X=Dj$ and use
$$
 \begin{gathered}
   V_0=X-2-a-F(w)-s_b(\tau-1),\\
   V\gets F(V)-a-s_b(i)\qquad (i=\tau-2,\ldots,0),\qquad
      V_\tau=F(V),\\
   R=V_\tau-X+1-a,\qquad z_2=X+a-3-F(R)\quad(R\ge0).
 \end{gathered}
$$
The variable $V$ begins at $V_0$. These are the signed identities of [RecordLaunches, Section 3](RecordLaunches.md). The sign condition holds except on a negligible set of $X$. The value $z_2=X+O_b(\log X)$ is successful by Section 1. Use the image-gap assertion of LocalLaunches, Section 1, and equal-time agreement of nearby inputs in [LocalDigits](../rivers/LocalDigits.md). Exactly as in Section 4 of LocalLaunches this gives negligible failures at clock two, then at every fixed clock by preimages and one-step images. The phase and clock conclusions apply with the same error type since agreeing after finitely many steps preserves (1).

For the physical application the first ordinary step leaves depth $Dj+a-1-F(x)$ at clock zero with $j=h$. After a fixed incoming miss this is $Dj$ plus a constant. After a preceding early formula the depth is negative for typical $j$ and the next physical input is $Dj+a-2-F(R')$ for the sum $R'=F(x)-Dj-a$ of [NextTables, (5)](../rivers/NextTables.md). Thus the ordinary input has one of the two forms in LocalLaunches, (2). The preimage property there makes it successful for typical $j$ on the required phase progression.

Here success must give the listed record **at this very power**, since the initial input varies with $j$. The following strengthening justifies the application. For the explicitly successful inputs $z_i=Dj'+O_b(\log j')$ of Section 1, every power of order at least $j'/2$ already gives a listed record for large $j'$. For orders at least $j'$ use continuation. For $j'/2\le k<j'$ use the internal cut at local time $b^k$. The global clock is $v b^{j'}+b^k$ for $1\le v\le|\mathcal P|$ and has order $k$, so (2) of AlignedRecords applies with $\theta=1/3$. By Section 1 this entire local continuation from clock $i$ is ordinary.

These explicit inputs $z_i$ therefore work at all orders above $z_i/(3D)$ eventually. A fixed finite update or a bounded-gap replacement with agreement after a fixed number of steps preserves the statement with any fixed slight increase of the factor $1/3$. Indeed the new input differs by $O_b(1+\log z_i)$ for the fixed operation, and no relevant power can be reached during that finite prefix. When using nearby-start agreement one fixes the gap and clock bounds for any prescribed exceptional proportion first, as in LocalLaunches, then lets the proportion decrease to zero. There are only finitely many changes for any fixed clock. Thus outside a negligible set of inputs $z$ at that clock all orders above $z/(2D)$ suffice. In particular $z=Dj+O_b(\log j)$ qualifies at order $j$. The physical step count is then the one of NextTables. $\square$

## 3. The two separated first coefficients

On a label with all minimal rotation orbits active, suppose their first coefficients take exactly the two values $c_-$ and $c_-+2$. If (1) holds at $c_-+1$ on **any one** minimum orbit, then the constrained rank $r_*$ of [TileRanks](../rivers/TileRanks.md) is a proper divisor of the label period. No boundedness or smoothness condition on the period is used.

Indeed if $r_*=\ell$, the regular heights of [DenseTables](../rivers/DenseTables.md) have positive lower density. At $c_-+2$ the full list supplies early hits on the finite menus, outside a density-zero exception, by [MovingDeficits, Section 3](../rivers/MovingDeficits.md). The predicted phases at $c_-+1$ then run through the whole label. The result above gives an ordinary small output on the indicated minimum orbit, of size at most $Dh+O_b(\log h)$. By [PhaseRouteGap, Sections 1–2](../rivers/PhaseRouteGap.md) all outputs at this block would have to be ordinary and small. On a maximum orbit the coefficient is below its first unit coefficient, precluding this. Divisibility now follows from TileRanks. For prime period this proves one class at every drift under the stated hypotheses.

The existence premise in (1) is essential to this argument. Its failure means in particular that no bounded-error witness exists at the indicated one-unit coefficient. The [checks](verify_aligned_records.py) include both launch formulas and the translated aligned cut.
