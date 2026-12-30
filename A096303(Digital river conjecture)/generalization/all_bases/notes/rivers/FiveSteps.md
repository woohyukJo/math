# Five units between the two speed thresholds

**Status.** Hand proof candidate with finite integer and rational certificates. This note proves the generalized digital river criterion on 25 of the 38 nonzero labels from base 11 through base 31, including all labels at eleven of these bases. It uses the [same-coefficient comparison](ShortCarry.md), [block potentials](../comparison/BlockPotentials.md) in both directions, and a version of the [four-block argument](WeightedBridge.md) in which a speed gap of five suffices. The result has not been formalized in Lean.

Write $D=b-1=2^\alpha m$ with $m$ odd and put $T_e(x)=x+s_b(x)+e$ for any fixed integer $e\ge0$. Let $x,y$ be nonnegative integers with $x+e,y+e>0$.

**Theorem.** In each of the bases
$$
                  11,\ 13,\ 17,\ 20,\ 21,\ 23,\ 24,\ 25,\ 26,\ 27,\ 29,\ 31
$$
one has
$$
 \boxed{\qquad \exists i,j\ge0:\ T_e^i(x)=T_e^j(y)
       \quad\Longleftrightarrow\quad
        \exists k\ge0:\ x+e\equiv2^k(y+e)\pmod m .\qquad}
$$
Base 17 has no nonzero label. At the other bases in the table the same statement holds for the indicated labels.

Reduction modulo $m$ gives necessity because the shifted residue doubles and two is invertible. The zero label is covered by [AlignedZero](../../../zero_cycle/notes/AlignedZero.md). In the table a nonzero label is specified by the least positive representative $d$ on the **negative** stable lift modulo $D$ of the cycle of $x+e$. The second number in each pair is the integer $A$ used for the comparison.

| Base | Pairs $(d,A)$ | Base | Pairs $(d,A)$ |
|---:|:---|---:|:---|
| 11 | $(2,1)$ | 23 | $(2,1)$ |
| 13 | $(4,0)$ | 24 | $(1,1),(5,1)$ |
| 15 | $(2,0)$ | 25 | $(8,-1)$ |
| 16 | $(5,0)$ | 26 | $(1,1),(5,0)$ |
| 18 | $(3,0)$ | 27 | $(2,1)$ |
| 19 | $(6,0)$ | 28 | $(3,1),(9,-1)$ |
| 20 | $(1,2)$ | 29 | $(4,-1),(12,0)$ |
| 21 | $(4,1)$ | 31 | $(2,0),(6,0),(10,-1),(14,1)$ |
| 22 | $(3,0),(9,0)$ | | |

Let $c_i$ be the first finite-peak threshold of [ExactFloor](../comparison/ExactFloor.md) and $g_i$ the first coefficient of speed $b$ of [FastLines](../comparison/FastLines.md) on a rotation orbit. For every listed pair the calculation gives
$$
                c_i=A,\qquad g_i\ge A+5
$$
for every such orbit and the common early exit at $A$. In particular the individual early exits in WeightedBridge hold. We give the two modifications needed at small bases.

## 1. The fast passage with a smaller margin

[FourRowBarrier](FourRowBarrier.md) now supplies this crossing with the same width and a common proof for both ranges of the required coefficient. We retain the original argument here.

For $b\ge11$ the first conclusion of [SpeedB](../comparison/SpeedB.md) holds at coefficient $b-2$ or above. We give the argument because the bound in that note would require more than $D+A$ at the smallest bases.

Use nonnegative inputs from clocks zero, one or two, or a fixed later clock with $x_i\ge bi$. Up to the simple target $S=q b^h$, $1\le q<b$, require
$$
               x_{i+1}\ge x_i+s_b(x_i)+b-2-s_b(i).
$$
Use the barrier $x_i\ge bi-4b+6$. At early clocks through four there is no negative step from a nonnegative input. Below the line write $x_i=b(i-j)+z$ with $1\le j\le4$, $0\le z<b$. The next position minus $b(i+1)$ is at least $-bj+2z-2-j$. For $j=4$ use $z\ge6$, and for $j\le3$ use $b\ge11$. Thus only a step from at or above the line can lose the barrier.

Use the notation of SpeedB, Section 2, with the next multiple $Z$ of $b^k$ above $bi$, at the highest differing digit $k\ge1$ of $x_i$ and $bi$. If only the units digit differs or there is equality, the next step preserves the barrier immediately. Write $i=T-u$, $T=Z/b$, $u\ge1$, $K=Dk$. The next position minus $b(i+1)$ is at least $bu+1-D(k-1)-2$, so a loss requires $k\ge6$ and $u\le k$. A loss puts $x_{i+1}<Z$ with deficit $v=Z-1-x_{i+1}\le K-2D-1$. Before clock $T$, as long as the deficit remains nonnegative,
$$
                 v'\le F(v)-D-(b-2)-s_b(u-1),
                      \qquad F(v)=v+s_b(v).
$$
An earlier return above or to $Z$ restores the barrier. From clock $T+j$, $0\le j\le2$, a remaining deficit satisfies
$$
                 v'\le F(v)-K+1-(b-2)+s_b(j).                      \tag{1}
$$

For $6\le k\le47$ the pre-deadline deficit stays at most $2K-2D+k<b^3$. Indeed the digit cost is at most $3D$ below $b^3$, so the increase per step is at most $D+1$. These inequalities prove the bound by first crossing. Each recovery step decreases the deficit by at least $K-2D-4$. Three suffice since $3(K-2D-4)>2K-2D+k$.

For $k\ge48$ put $l=\lceil\log_b K\rceil$. Round $K$ up to the next multiple of $b^{l-1}$, allowing equality, unless its multiplier exceeds $b-2$, in which case take $b^l$. The result is between $K$ and $2K$, with digit sum at most $b-2$. As in SpeedB, Section 1, the excess enters at most at $Dl$ and has upper coefficient at most $-D$. When $l\le4$ the bound $4D$ on the excess is invariant since $F(x)\le5D$ through $4D$. Otherwise use the first bound of that section at $-\lceil D/2\rceil-3\ge-D$. The excess stays at most $3bDl<b^{l-1}/8<K/8$ since $l\ge5$ and $b\ge11$. Thus $v\le17K/8$. Its digit sum is below $K/4$ by $2+\log_b(3k)<k/4$. Equation (1) decreases it by more than $3K/4$ until recovery.

The bounds justify all complements by first crossing and keep the position positive. A return by $T+3$ restores the barrier. All watched multiples below the target satisfy $S-Z\ge b^k$, so every recovery has finished by clock $S/b$. If the target is still ahead then $x_{S/b}=S-1-v$ with $v<4b$. Its digit sum $q-1+Dh-s_b(v)$ gives the required crossing on the next step for large $h$.

## 2. Exclusion in the first two time cells

Use $P=b^h$, $Q=P/b$. We need the following estimate at coefficients $A,A+1,A+2$.

**Claim.** From entry at any clock at height at most $Q+o(P)$, no nonnegative portion reaches $P$ by clock $2Q+o(P)$.

If $\min_i g_i-A\ge6$, use the weight $7/9$ in [WeightedBridge, Section 2](WeightedBridge.md). Otherwise take four weights $z$ in
$$
                        \{.75,.82,.90,.948\}.
$$
Let $L_z=\sum_{j=0}^{D}z^j$ and let $V_z$ be the increasing cumulative distribution on $[0,1]$ with independent digit weights $z^j/L_z$. For each record limit $f$ at any of the three stated coefficients the increment bound of [BernoulliLines, (4)](../comparison/BernoulliLines.md) is
$$
 V_z(f(v))-V_z(f(u))\le
       z^{-2}\max(1,L_z z^5)\big(V_z(v)-V_z(u)\big).                 \tag{2}
$$
Use the interval through the proposed first hit, including constant extension before entry. Slope exponents at most zero give at most $z^{-2}$ by the lower coefficient $A$ from ExactFloor. The exponent one term uses $g_i\ge A+5$. For exponent $j\ge2$ the lower coefficient $b^j/2$ of FastLines suffices since $L_z z^{\lfloor b^2/2\rfloor-\lceil b/3\rceil-5}<1$ and $b^{j+1}/2-b^j/2$ is larger than the exponent in that inequality.

Partition $[0,2/b]$ into $2b^2$ time intervals of length $b^{-3}$. Starting at $X=1/b$, on each interval $[u,v]$ use (2) at each weight with $V_z(X)$ as the incoming upper bound. Truncate the resulting mass at one, take the inverse, round up on the grid of mesh $b^{-8}$, and keep the smallest of the four results as the new $X$. This bounds the endpoint by induction. In particular an interval containing a first hit would give one under all four tests. Compactness of the scaled limits includes the vanishing time and height errors in the claim.

The [driver](verify_short_carry.py) uses integer units of the mass of one depth-eight cylinder before applying the digit factors. More explicitly write $z=p/q$, $w_i=p^i q^{D-i}$ and $l=\sum w_i$. The mass of a cylinder of depth eight multiplied by $l^8$ is the product of its eight $w_i$. The time increment has just three digits, with an extra factor $l^5$ in the same units. Round the allowed increase in these units up to an integer, and find the first grid boundary covering it after adding the incoming mass. At each digit this uses the cumulative sums of $w_i$ and integer division, with the final boundary and its predecessor checked explicitly. The final $X$ is below $.78$ for all cases using this refinement. This proves the claim.

## 3. Passage to physical orbits

Apply the argument of WeightedBridge with $C=c=A$ and $\Delta=0$. Here are the dependencies of the two substitutions.

* The claim supplies (5) of that note at all three coefficients, including on smaller powers. Thus the finite early table in its Section 2 follows. In Section 3 the strict gap from speed $b$ follows from $g_i\ge A+5$. The early exit on each orbit and the lower bound for the exact threshold give the endpoint alternative (6) there.
* The fast launch in the delayed comparison of Section 4 there, and the two fast pivots in Section 5, use coefficients at least $D+A\ge b-2$. Section 1 above supplies the same deadline, including its possible extra step and all positive boosts. The other uses of the fast coefficient on limiting lines retain the original upper bound of FastLines.
* In block three the last hold leaves an entry to block two within $3Q+3Dh/2$ of the left end or of depth at most $Q+O_b(h)$ on the right. At the latter entrance the claim rules out an early hold, and in both blocks two and one it rules out another early hold from a reset. Hence the two terminal entrances of WeightedBridge apply. The placement of [PhaseBridge](PhaseBridge.md) merges the entire finite table at the permitted unequal times.

These steps prove the theorem. $\square$

## 4. Reproduction

Run `python -B verify_short_carry.py --jobs 4` in this directory. The program enumerates the stable nonzero cycles in the stated range, uses an integer graph on $b^3$ positions in the reverse direction and on $b^4$ or $b^3$ positions in the forward direction, and checks the word and mass inequalities. The forward graph uses $k=4$ through base 16 and $k=3$ thereafter. The reverse tests use 632 integer intervals and 140 single-order refinements. The remaining claims are the hand implications above.
