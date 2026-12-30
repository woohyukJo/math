# A finite entrance test from base 11 through base 256

**Status.** Hand proof candidate with finite checks. One computation takes the admissible labels of a last hold, rules out a long string of holds and checks the resulting time inequalities. The estimates that supply those labels still have two proofs. The [driver](verify_finite_entrance.py) regenerates both sets of inputs from the radices.

**Theorem.** Let $11\le b\le256$, $D=b-1=2^\alpha m$ with $m$ odd. For a fixed integer $e\ge0$ put $T_e(x)=x+s_b(x)+e$ on the nonnegative integers with $x+e>0$. Then
$$
   (\exists i,j\ge0)\ T_e^i(x)=T_e^j(y)
       \quad\Longleftrightarrow\quad
   (\exists k\ge0)\ x+e\equiv 2^k(y+e)\pmod m .
$$

One step doubles the shifted residue. The orbit of zero is covered by [AlignedZero](../../../zero_cycle/notes/AlignedZero.md). For a nonzero doubling cycle use the negative stable lift modulo $D$ and the notation of [EntranceChain](EntranceChain.md). In particular $C$ is the common early exit coefficient, $c_i$ the finite-peak threshold and $g_i$ the first coefficient at speed $b$ in group $i$. If the length of the cycle is $\ell$, the groups are indexed in doubling order modulo $G$, the largest divisor of $\ell$ supported on primes dividing $b$.

## 1. Reading the possible obstructions backwards

In the physical construction the blocks are visited in order $J,J-1,\ldots,0$. Write $P=b^h$ and $Q=P/b$ in this note. An obstruction in block $j\ge2$ is the last hold on a path whose arrival in block $j-1$ is outside the accepted interval on both sides. Use the group $i$ immediately **before** the hold.

For each group give a set $S_2(i)$ of positive integers for block two and another set $S(i)$ for every higher block. An obstruction must have a value in the indicated set. Two consecutive obstructions, with the second hold unique in its block, must have values $a,a'$ with $a\le a'+1$. A single dummy value $b$ suffices where there is no numerical constraint. Form
$$
 \begin{aligned}
      B_2(i)&=S_2(i),\\
      B_{j+1}(i)&=\{a\in S(i):\ \exists a'\in B_j(i+1),\
                                                   a\le a'+1\}.
 \end{aligned}                                                       \tag{1}
$$
Use the first $J\ge2$ for which $B_J(i)$ is empty for all $i$. In a nonempty successor set only its maximum is needed to compute the preceding set.

The required time exclusion on group $i$ in block $j$ is tested **only if** $2\le j<J$ and $B_j(i)$ is nonempty, in addition to the unconditional tests for blocks zero and one. It may use any lower bound on $g_i$ forced by the remaining values of $a$.

**Why this suffices.** Suppose a path misses the finite list. The proof of EntranceChain, Section 3, first yields a bad arrival into block one. Whenever the arrival in $j-1$ is bad there is an obstruction in $j$. For $j=2$ its value belongs to $B_2(i)$. At a later induction step the next obstruction is already known to be unique in its block. Thus its incoming group is $i+1$ and (1) applies. For $j<J$ the time test on this surviving value excludes any earlier hold in block $j$, since that would start a new portion at polynomial height. The same test excludes a right entrance. A left entrance forces an earlier hold than the obstruction. This proves uniqueness and the next bad arrival. At $j=J$ there can be no value. No time test on a hypothetical empty column, equality of ranks, or wrap around the cycle is required.

## 2. One mass inequality

On the starting group suppose $d\le c_i$ and $F\le g_i$. Let $a$ be a lower bound on every unit-line coefficient with
$$
                      d\le a\le t\le C .
$$
The simplest choice is $a=t=d$. We also use the actual first unit coefficient as $a$, with an upper estimate $t$. Consider a nonnegative portion from height at most $(a-d+w)Q+o(P)$ at any clock. We want to exclude a hit of $P$ by clock $vQ+o(P)$ at any coefficient through $A$. Introduce
$$
     p=F-t,\qquad h_0=t-d,\qquad u=A-d,\qquad L_z=\sum_{l=0}^{b-1}z^l.
$$
The whole test is indexed by $(b,p,h_0,u,v,w)$.

At $0<z<1$ require $L_z z^{h_0}\ge1$ and
$L_z z^{\lfloor b^2/2\rfloor-\lceil b/3\rceil-p}\le1$. The mass increment bound of [BernoulliLines](../comparison/BernoulliLines.md) is then at most
$$
                z^{a-A}\max(1,L_z z^p).                             \tag{2}
$$
For negative exponents use the lower coefficient $d$, for exponent zero use $a$, and for exponent one use $F\ge a+p$. At the higher exponents use the bound $b^j/2$ of [FastLines](../comparison/FastLines.md). Indeed the additional cost per exponent is at most $\lfloor b^2/2\rfloor-\lceil b/3\rceil-p$ in the weight coordinate, so the term at exponent two is no larger than the allowed first positive term, and the subsequent increments of $b^j/2$ are larger still.

Take $L_z z^p\le1$ and $2p\le\lfloor b^2/2\rfloor-\lceil b/3\rceil$. The other high-exponent condition follows. A single sufficient inequality is
$$
         \boxed{\quad z^{-u}(1-z^v)+z^{b-h_0}<z^w .\quad}           \tag{3}
$$
In fact a hit in the scaling limit would require $z^{a-A}(1-z^v)+z^b\ge z^{a-d+w}$. Multiply by $z^{d-a}$ and use $a\le t$. This proves the exclusion, including a strict gap by compactness. The rational proposal for $z$ uses integer bisection with denominator $10^7$. Every inequality is checked at the proposed weight.

### Short certificates for subdivided intervals

If $h_0=0$, apply (2) on successive intervals with possibly different weights. In units of $P$ let $x_0=w/b$, $s_0=0$, $s_n=v/b$. It suffices to provide increasing times $s_j$ and nondecreasing bounds $x_j$ with $x_n<1$, such that on each interval
$$
   V_z(x_{j+1})-V_z(x_j)\ \ge\
              z^{-u}\max(1,L_z z^p)\big(V_z(s_{j+1})-V_z(s_j)\big). \tag{4}
$$
Here $V_z$ is the cumulative mass of the same digit measure. The position bound follows by induction since $V_z$ is strictly increasing and every limiting record has constant extensions. Rational powers suffice at all cuts, whose denominators divide $b^8$.

A useful way to find short certificates is to start the search from the **last** cut. For a fixed weight and multiplier $K$ in (4), put
$$
                          U(i,x)=K V_z(s_i)-V_z(x).
$$
Suppose a fine forward search has bounds $y_i$ and we want to justify a later bound $x$ at cut $j$. A direct jump from $i$ suffices exactly when $U(i,y_i)\ge U(j,x)$. Thus the earliest such cut is among the successive record maxima of $U(i,y_i)$. Take the earliest over the allowed weights, increase the starting bound as far as (4) permits on the grid, and repeat from that cut. Begin with $x=1-b^{-8}$. The search uses the meshes of [EntranceChain, Section 6](EntranceChain.md). The separate function `intervals` checks just the selected endpoints in forward order. The numerical search and its choice of cuts are unnecessary for the implication from (4).

## 3. The inputs to the same recursion

Use (1) with two ways to certify that an obstruction has a value. All group subscripts are cyclic. The tests in blocks zero and one have $(A,v)=(C,C+2-d)$ and $(C+1,C+1-d')$, where $d'$ is the applicable bound on the group after a hold. Block zero uses $w=1$. In block $j\ge2$ take $(A,v)=(C+j,C+j-d')$. Use a common lower bound when specified below.

**Passage after a hold.** Use the signed word, the floor tests and the speed bounds in [GeneratedCycles](GeneratedCycles.md) for $11\le b\le127$. Take $d=d_i$ and $d'=d_{i+1}$, the certified individual floors, $F$ the lower speed bound of group $i$, and $a=t=d$. The right width is one unless [SinglePhaseLoss](SinglePhaseLoss.md) supplies width three. On group $i+1$ a mark certifies the passage and endpoint alternative in EntranceChain, Section 4. The left width there is $L_{j-1,i+1}$. Delete the dummy value if that group is marked and
$$
                     j+C-d_{i+1}\le L_{j-1,i+1}.                    \tag{5}
$$
Otherwise retain it. This gives $S_2(i)$ and $S(i)$, since from block three on every mark satisfies (5). Indeed $b+\min_i d_i-2$ is at least the required fast margin, and $J+C-\min_i d_i+2\le b$. The test of these sizes after finding $J$ justifies the entire interval through $J$.

**Passage before a hold.** For $128\le b\le256$ use [SuffixEntrance, Sections 1–3](SuffixEntrance.md) to supply a lower speed bound $g$, the individual floors $d_i$, the upper unit estimate $t=a_+$ and the common exit at $C$. With $d_*=\min d_i$ the support test (1) there is exactly (3) with $d=d_*$, $t=C$, $F=g$, $A=C+2$, $v=C+2-d_*$ and $w=2$. The driver also checks the size conditions in that note and the hypotheses just before (2). As there, strict support and the near passage imply that each first unit coefficient $a_i$ exists and $d_i\le c_i\le a_i\le a_+$. Blocks zero through two use $d=d'=d_*$ and $F=g$. Use $a=a_i$, with $w=2$ except for block zero.

Take $S_2(i)=\{b\}$. At $j\ge3$ an obstruction implies failure of the fast passage on group $i$ by EntranceChain, Section 5. The [inverse test](verify_radix_band.c) in mode `sets` returns every coefficient still possible on that group, using the preceding phases in group $i-1$ and a fixed horizon $80b$. The shift by one index is made when reading the data. As in [RadixBand, Section 4](RadixBand.md), overflowing a list keeps the candidate. These sets give $S(i)$. On consecutive failures $g_i\le g_{i+1}+1$ by [VariableHeights, (4)](VariableHeights.md). The edge to the dummy in block two always passes.

Use $F=\max(g,\min B_j(i))$, $d=d_i$, $d'=d_{i+1}$ and $a=a_i$ on a surviving group in block $j\ge3$. Use $w=2$ except at $j=J-1$, where $w=0$ suffices. Indeed the early block $J$ can be excluded on a passing pre-hold group using just that narrow arrival by [FullBand, Section 3](FullBand.md). Until then the argument uses the broad arrivals. If the pre-hold group in block $J$ also fails, its value contradicts (1). Equivalently one may keep the narrow right entrance throughout the step for $J-1$ and use its acceptance only in the implication at $J$. The actual narrow width $a_i-c_i$ is at most $a_i-d_i$. The larger floor tests needed for (3) are performed by the same group word used in the first construction, with classes modulo $\gcd(\ell,b^4)$ replicated to the full set of groups.

This supplies the inputs of Section 1. Every obstruction has been excluded, so [FiniteBridge](FiniteBridge.md) joins the finite list on the chosen label. This proves the theorem. $\square$

## 4. Verification and scope

The [Lean proof](../../lean/Classification/General/Obstruction.lean) identifies (1) with existence of a compatible string. [The generated data](../../lean/Classification/General/ObstructionData.lean) are checked using kernel reduction. This includes coverage of stable nonzero residues, the period and least representative of each cycle, uniqueness of the keys and the first empty column. The physical conclusion in `row_entrance` is conditional on `Passage`. The validity of the input comparison estimates is a separate obligation.

The [conditional classification](../../lean/Classification/General/FiniteReduction.lean) reduces the theorem to `RowSuccess` for the rows at the given base. Eight iterations bring the negative of each nonzero stabilized residue into the verified inventory. For a path missing the next entrance, `PhysicalPath.of_estimates` requires a signed hold, an allowed label on the last such hold and the transfer to the preceding block. It also requires capture from the accepted entrance of block one.

[The nonterminal timing theorem](../../lean/Classification/General/SiteTiming.lean) uses the surviving labels only. For all sufficiently large orders it allows an additive error of $h^3+1$ both in the starting bound and in the deadline. [The application to the actual signed marks](../../lean/Classification/General/SiteMarks.lean) shows that an on-time last hold at a surviving site must be unique and cannot have started at the prescribed right entrance. The relevant estimates on first-hit records are explicit hypotheses.

The [integer mass checks](../../lean/Classification/General/MassData.lean) establish (3) and the successive inequalities (4). Their [soundness proof](../../lean/Classification/General/MassIntervals.lean) compares cumulative masses at any common refinement of the grid. The theorem `timing_no_hit` assumes the indicated bounds on record increments. These are the inputs from Section 2 and have yet to be derived for actual trajectories in Lean.

The [line comparison](../../lean/Classification/General/LinePrice.lean) proves (2) for arbitrary integer line exponents from the four stated coefficient bounds. [The error check](../../lean/Classification/General/MassSlackData.lean) reserves two separate allowances of $10^{-14}$ in normalized mass, one for the starting error and one for an increment error. Both are checked by clearing positive denominators. [The limit theorem](../../lean/Classification/General/LimitPrice.lean) allows a different permitted line on every tested interval and at each order, with a vanishing normalized excess. It gives a single cutoff for all the required tests of a row. The hypothesis on the price of each increment is explicit in `Approximable`.

[The assignment of tests](../../lean/Classification/General/RequestsData.lean) is also checked. The kernel computes which groups require a test after pruning, checks the exact signed parameters before conversion to natural numbers, and matches all 13,017 occurrences with a certified request. The 742 rows with a common upper bound on the unit coefficient require 702 distinct additional guard tests. Every table calculation in these modules uses kernel reduction.

To regenerate and compare the [obstruction tables](emit_obstructions.py), [mass certificates](emit_mass.py) and [assignment](emit_requests.py) in a single run, use `python -B emit_requests.py --all --check --jobs 7`. The generators supply candidate data. Lean checks the stored integers without invoking Python or C.

Run the following command here with Python 3.10 or later, assertions enabled and a C11 compiler.

```text
python -B verify_finite_entrance.py --jobs 11
```

The [driver](verify_finite_entrance.py) obtains the inputs from [the direct word generator](verify_generated_cycles.py), [the ordered speed estimate](../comparison/verify_ordered_charge.c), [the digit comparison](../comparison/verify_digit_witness.c), the inverse test and [the group word](group_floors.c). It checks the keys against an independent inventory of the nonzero multiples of the full power of two in $b-1$, in doubling order. No table of exceptional cycles is an input.

| Input estimates | Cycles | Groups | Time inequalities | From block three |
|---|---:|---:|---:|---:|
| Passage after a hold | 400 | 1,278 | 3,621 | 142 |
| Passage before a hold | 742 | 2,618 | 9,396 | 1,542 |
| **Total** | **1,142** | **3,896** | **13,017** | **1,684** |

For $J=2,\ldots,10$ the counts of cycles are respectively $18,906,98,44,34,18,14,1,9$. In the second construction there are 2,145 initially possible coefficient values counted across groups. Testing the successor value in (1) reduces the 1,574 strings counted by positivity alone in SuffixEntrance to 1,542. No full-circle exclusion is used. The seven extra floors still require 27,250 cells.

There are 4,398 distinct tuples for the time test. Of these 4,389 use (3). The other nine use 470 intervals of (4) in total, selected from 24,523 intervals on their successful meshes. Counting the ordered inputs, 1,135 cycles use only one weight per inequality, five need a mesh through order three and two through order four. The count of selected intervals measures the size of the resulting time witnesses. The search as implemented still evaluates the fine intervals.

The recursion and mass tests are common to both sources of bounds. This does not identify the proofs of the input facts. In particular the signed word constructions, the implication of a passing fast group and the comparison of a scaled record with digit mass require their respective mathematical arguments. The calculation above is a finite part of the hand proof.
