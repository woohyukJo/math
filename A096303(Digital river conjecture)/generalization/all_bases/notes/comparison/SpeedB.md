# A crossing at speed $b$ from a small coefficient margin

Let $b\ge3$, $D=b-1$, $s=s_b$ and $F(x)=x+s(x)$. Take integer $\delta$, put $c=b-\delta$, and use the lower rule on unit clocks
$$
 x_{i+1}\ge F(x_i)+c-s(i). \tag{1}
$$
Start at $i=0,1$ or $2$ with any nonnegative height, or at any fixed later clock with $x_i\ge bi$. Fix $1\le q\le D$ and stop when a state first reaches or exceeds $S=q b^h$. All assertions are for sufficiently large $h$.

**Theorem.**

1. For $c\ge\lceil b/2\rceil+8$, every path reaches $S$ by clock $S/b+1$ without a previous negative value.
2. Suppose $b$ is sufficiently large and $-b/3\le\delta\le b/5+C_0$ for a fixed constant $C_0$. Assume
$$
 x_i-i+c-1\equiv d_i\pmod D,\qquad
 1\le d_i<D,\qquad d_{i+1}\equiv2d_i\pmod D . \tag{2}
$$
Then the deadline improves to **$S/b$**. This includes arbitrary nonnegative multiples of $D$ added to the exact update, on every nonzero stable cycle.

In particular, at $c=A+D$ the second part applies for the coefficients $A$ in [PhaseBridgeEntry, Section 3](../rivers/PhaseBridgeEntry.md), since $\delta=1-A$. The two conclusions use different arguments. A fixed lower barrier at the line of slope $b$ leaves a possible bounded error at the last clock. The doubling condition removes it.

[A uniform variant](../rivers/FourRowBarrier.md) proves part 1 for every $b\ge11$ and $h\ge6$, allowing the smaller of this margin and $b-2$. The proof of part 2 here also uses the stronger information in Section 2 about the terminal stretch.

## 1. A bound for an excursion below a high carry

First we sharpen the small-floor step in the proof of [ExplicitCeilings, Section 1](../rivers/ExplicitCeilings.md). At coefficient $-A_*$ with
$$
 A_*=\lceil D/2\rceil+3
$$
the upper comparison from floor $H$ on either consecutive clock has peak at most $3bH$. Indeed use the extremal values $M_j$ of [SparseBoundary](../rivers/SparseBoundary.md) as in [ShortMargins, Section 1](ShortMargins.md). For $j_0=\lceil D/2\rceil$ the corresponding exponents satisfy $n_{j_0}\ge1$ and increase strictly thereafter. Thus $M_{j_0+1}\ge b^2$, $n_{j_0+2}\ge b+1\ge4$ and $n_{j_0+3}\ge b^4/D\ge27$. For every $H\le b^{27}$ the invariant ceiling of [RowSpeed, Section 1](RowSpeed.md) is at most $(b+1)H$ and uses coefficient cost at most $A_*$ (use $H$ itself at $H=1$). For larger floors the induction in ExplicitCeilings is unchanged: removing a nonzero clock prefix pays for the extra unit of the spatial pivot, and at the last suffix clocks an additional cost of at least one suffices.

For $k\ge8$ set $K=Dk$. From a floor $K$ on a decreasing consecutive clock, the upper comparison of coefficient $-D-c$ has peak at most $3K$, assuming $c\ge\lceil b/2\rceil+8$. We allow restarts up to the floor.

To see this let $l=\lceil\log_b K\rceil$. Round $K$ up to the next multiple of $b^{l-1}$, allowing equality, if the multiplier is at most $\lceil b/2\rceil$. Otherwise use $Y=b^l$. In either case the resulting pivot $Y$ satisfies
$$
 K\le Y\le2K,\qquad s(Y)\le\lceil b/2\rceil.
$$
An excess over $Y$ enters at most at $Dl$. By digit subadditivity it has coefficient at most $-D-8$. If $l\le6$ the floor $6D$ for the excess is invariant since $s(v)\le D+6$ for $v\le6D$ by splitting off the units digit. For $l\ge7$ the preceding bound at $-A_*$ applies since $D+8\ge A_*$. It gives peak at most $3bDl<K$, since $3bDl<b^{l-1}$ for $b\ge3$, $l\ge7$. Adding back the pivot proves the claim.

## 2. A barrier and the time needed for recovery

Let $\rho=\max(0,\delta+8)$, so $0\le\rho\le b/2$. Use the inequality
$$
                         x_i\ge bi-8b+\rho . \tag{3}
$$
All the stated starts satisfy it. For $i\le8$ the first few updates cannot give a negative output since $c>8$. Whenever $x_i<bi$ and (3) holds, write $x_i=b(i-d)+z$ with $1\le d\le8$ and $0\le z<b$. Then
$$
 x_{i+1}-b(i+1)\ge-bd+2z-\delta-s(d)
$$
by $s(i)\le s(i-d)+s(d)$. For $d=8$ we have $z\ge\rho$ and the right side is at least $-8b+\rho$. For $d\le7$ the same conclusion follows from $b\ge\delta+7+\rho$. Thus only a step from **above or on** the line can break (3).

Suppose $x_i\ge bi$. If the digits above the units digit agree, then $s(x_i)\ge s(i)$, which suffices for (3) at the next step. Otherwise let $k\ge1$ be the highest differing place, counting from zero, and let $B$ be the next multiple of $b^k$ after $bi$. Put
$$
 C=B/b,\quad i=C-u,\quad x_i=B+z,\quad K=Dk .
$$
Here $u\ge1$, $z\ge0$, $\nu_b(B)=k$, $s(x_i)=s(B)+s(z)$ and $s(i)=s(B)-1+D(k-1)-s(u-1)$. Consequently
$$
 x_{i+1}-b(i+1)\ge bu+F(z)+1-D(k-1)-\delta+s(u-1),
$$
which implies (3) for $k\le7$.

For $k\ge8$ consider a loss of (3). It gives $x_{i+1}<B$, with deficit $r=B-1-x_{i+1}$ satisfying
$$
 0\le r\le K-D-c-2-F(z)-s(u-1)<K .
$$
While below $B$ before clock $C$, at a new input $C-u$ use
$$
 r'\le F(r)-D-c-s(u-1).
$$
This follows by complementing below $B$ and uses only $r<b^k$. Section 1 keeps $r\le3K<b^k-1$, proving positivity and validating the digit identity by first crossing. An earlier return to or above $B$ already restores (3).

If still below at clock $C+j$, $0\le j\le5$, the consecutive steps while below obey
$$
 r'\le F(r)-K+1-c+s(j) .
$$
For $k\ge8$ we have $3Dk<b^{\lfloor k/2\rfloor}$, by checking $k=8,9$ at $b=3$ and increasing $b$ or adding two to $k$. Thus $s(r)\le K/2$ for $0\le r\le3K$. Hence each step reduces the deficit by more than $K/2$ until a return at or before $C+6$. Such a return restores (3), even if the state still trails $bi$.

These verifications apply afresh at each restored input. Every $B$ watched before the first hit is below $S$ and $S-B\ge b^k$. In particular each high-carry interval has ended by $S/b-b^7+6$. If the target has not been reached by $L=S/b$, then (3) holds at $L$, so $x_L=S-1-r$ with $0\le r<8b$. Since $s(S-1-r)=q-1+Dh-s(r)$ and $s(L)=q$, the next gain is at least $Dh-s(r)+c-1$ and exceeds $8b$ for large $h$. This proves part 1.

## 3. Removing the last bounded deficit

Assume (2) and the hypotheses of part 2. They imply the preceding coefficient bound for large $b$. Write
$$
 L=S/b,\qquad R=2\lceil\log_2 b\rceil+2,\qquad M=14R .
$$
Take $b$ large enough that $M+8<b$ and $M<b^7-6$. Suppose there has been no hit through clock $L$. By Section 2, (3) holds throughout $L-M\le i\le L$. Write
$$
 x_i=bi+\delta+d_i+D n_i,\qquad
 k_i=\left\lfloor\frac{\delta+d_i-n_i}{b}\right\rfloor .
$$
These $n_i$ are integers by (2), and $n_i\ge-12$ by (3). For $L-M\le i<L$ we have
$$
 \left\lfloor x_i/b\right\rfloor=i+n_i+k_i,\qquad
 L-b\le i+n_i+k_i<L.
$$
Indeed $x_i<S$ and $x_i\ge bi-8b$. Both the quotient and $i$ lie in the same block of $b$ integers. Their digit sums differ by exactly $n_i+k_i$. The units digit of $x_i$ is $\delta+d_i-n_i-bk_i$, so
$$
 s(x_i)-s(i)=\delta+d_i-D k_i .
$$
Substitution into (1) gives the integer bound
$$
 n_{i+1}\ \ge\ n_i+\lfloor 2d_i/D\rfloor-k_i . \tag{4}
$$

Since $n_i\ge-12$, we have $k_i\le1$, and $k_i=1$ requires $d_i\ge b-\delta-12>D/2$. The count in (4) never decreases. Whenever
$$
                         D/2\le d_i<3D/4,
$$
it increases by at least one, because $\delta+3D/4+12<b$ eventually.

Every $R$ consecutive inputs include such a phase. In fact $d_i/D$ shifts its binary expansion to the left under doubling. Its distance to either endpoint is at least $1/D$ at all times. A run of equal binary digits cannot exceed $\lceil\log_2 b\rceil$ places, since that would place one of these fractions closer to an endpoint. A word with no adjacent digits $10$ consists of zeros followed by ones, so within $R$ inputs there is a binary prefix $10$ as required.

There are fourteen disjoint intervals of $R$ inputs. Thus $n_L\ge2$ and $x_L=S+\delta+d_L+D n_L>S$, a contradiction. This proves part 2. $\square$

## 4. A uniform exponent in the class bound

Apply [EarlyFilter](../rivers/EarlyFilter.md) at $a=\lceil b/2\rceil+8$. At every bounded clock a starting height at least $h^2$ is above the line for large $h$, so part 1 supplies the required checkpoint property. By Section 1 the upper threshold is at least $1-A_*$. Since $\lceil b/2\rceil+\lceil(b-1)/2\rceil=b$, this gives the unconditional bound
$$
 R_b(e;X)\ll_b H_X^{b+9}(1+\log H_X)^{p_b}
 \quad(b\ge3)
$$
for some fixed $p_b$, with $H_X=1+\log(2+e+\log_b^* X)$. For sufficiently large bases use also the smaller exponent $2b\eta_b$ from EarlyFilter.

The [small calculations](verify_speed_b.py) check the barrier, the quotient identity and the growth of the count with the minimal allowed increases. The unbounded part uses the recovery estimate in Section 2.
