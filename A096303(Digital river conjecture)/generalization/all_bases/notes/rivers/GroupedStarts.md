# Compressing many starts before the visits to powers

Use the finite constructions of [PowerStops](PowerStops.md) at a fixed base $b\ge4$, with $D=b-1=2^\alpha m$, $P=b^p$ and $A=L+1$ the subtraction on one nonzero label. Write $s=s_b$, $F(x)=x+s(x)$, and
$$
                  H_p=\lfloor P/p^{10}\rfloor .
$$
We allow a fixed finite number of groups with distinct positive integer centers $t_v$ satisfying $s(t_v)=A$, $b\nmid t_v$. For example $t_v=1+(A-1)b^v$, $v\ge1$, works as $1\le A-1<b$. Permit **all** initial low coordinates
$$
                      y=t_vP+z,\qquad 0\le z\le5H_p.               \tag{1}
$$
We only need the points for which $y-A$ is on our label modulo $m$.

**Lemma.** In the decreasing recursion $y_{j-1}=F(y_j)-A+S_j$ a common sequence of $O_b(H_p+p)$ steps sends every group to an interval $t_vP+[-U_0,U_0]$ for a fixed $U_0$. All $S_j$ are multiples of $D$, zero on multiples of $b$, with
$$
                       \sum_j |S_j|\ll_b H_p p+p^3 .
$$
The starting index may be arbitrary, so the steps can be inserted at the beginning of the active range in PowerStops. The same bounds apply if the input merely lies in the stated interval after a bounded number of preliminary steps.

## 1. An interval of groups of $b$ steps

In (1), while $|z|<P$, the natural increment of $z$ before adding $S_j$ is
$$
          s(z) \quad(z\ge0),\qquad
               Dp-1-s(-1-z)\quad(z<0).                             \tag{2}
$$
This follows from $s(t_v-1)=A-1$ and thus holds simultaneously for all groups. Let $a=\lceil\log_b p\rceil$. At each index not divisible by $b$ use $S_j=-D h$, and otherwise use zero. Take $h$ an integer nearest to $b(p-5a)/(b-1)$. Thus on any $b$ steps the mean adjustment is $-D(p-5a)+O_b(1)$.

Group steps into consecutive sets of size $b$. On a group with positive or zero inputs of size at most $6H_p$ the mean natural gain is at most $D(p-10a)+O_b(1)$. On an entirely negative group of magnitude at most $C_b p$, with $C_b$ fixed, it is at least $D(p-a)-O_b(1)$. Both estimates follow from the digit lengths. Thus the gain on a full group without a change of sign is directed toward zero and has magnitude at least one for large $p$. Every step is $O_b(p)$ while in this range. On a group with a change of sign the final magnitude is $O_b(p)$.

In detail, up to a first exit from $|z|<P$, the individual step bound can be taken as $4Dp$. A group with a sign change ends within $4bDp$ of zero. Once a group boundary has entered this strip it stays in it by the preceding direction estimates. The entire preceding path lies between $-8bDp$ and $5H_p+8bDp$ by the same argument, verifying the assumed ranges with $C_b=8bD$ for the negative one. Thus after $6H_p$ groups every offset has magnitude at most $4bDp$. This costs $O_b(H_p p)$ in total absolute adjustment.

## 2. From a logarithmic interval to a fixed one

Suppose now $|z|\le U$ with $U$ large and $U=O_b(p)$. At an index not divisible by $b$ translate by a multiple of $D$ to place the provisional offsets in
$$
                       Y+[0,5U],\qquad
                     Y=b^r,\quad r=\lceil 2\log_b U\rceil .
$$
To avoid a large jump from the negative branch of (2), first note that this branch can have size $O_b(p)$ even when $U$ is small. We use the following convention throughout the reductions. **After the first one, keep the offsets near their positive pivot** until the next translation. For the first one start with $U=20bDp$, allowing at most one extra step if the next index is a multiple of $b$. Thus the first provisional offsets are within $2U$ of zero by the step bound. A common multiple of $D$ puts them inside $Y+[0,5U]$ because the interval has a spare length $U>D$.

For $z=Y+w$, $|w|<Y$, still $0<z<P$. The natural increment of $w$ is now
$$
              1+s(w)\quad(w\ge0),\qquad Dr-s(-1-w)\quad(w<0).
$$
Take the same grouped adjustments with $h$ nearest to $3br/(4(b-1))$. At nonnegative inputs below $6U$, the natural increment is at most $Dr/2+O_b(1)$ and at negative inputs of magnitude $O_b(r)$ it is at least $Dr-O_b(\log r)$. Thus groups without sign change move toward zero by at least one, while the step sizes are at most $4Dr$. As before, after $6U$ groups the outputs lie in $Y+[-4bDr,4bDr]$. The same bounds keep all intermediate inputs in $(0,P)$.

Use $U'=20bDr$ as the new bound relative to this pivot, allowing one possible waiting step and the adjustment step on a free index. They still use the same local rule and bound. Thus we can move directly to a new positive pivot $(Y'=b^{\lceil2\log_b U'\rceil})$ with initial error in $[0,5U']$. Stop reducing when $U'$ is at most a sufficiently large fixed $U_0$. Use one last free adjustment to remove the old pivot, retaining offsets of magnitude at most $U_0$, including a possible wait and the digit cost of the last step. This adjustment can leave offsets of either sign. Choose the threshold so that $20bD\lceil2\log_b U\rceil\le U/2$ above it. The number of steps of all these reductions is $O_b(p)$ and the total absolute adjustment, including the translations between pivots, is $O_b(p^3)$ since every pivot is $O_b(p^2)$. This proves the lemma. $\square$

## 3. The extended use of PowerStops

Take any desired residue of the row correction modulo $\ell$ for each **group and phase**, allowing different requirements at the same initial phase in different groups. The requirements apply at the first index, before the contraction. At the end there are only boundedly many sites per group. The phase of $y-A$ doubles on each step, so any coincident inputs have the same requirement. Take sufficiently many preliminary steps for stability modulo $D$, which is automatic here for large $p$.

PowerStops applies to these sites with $a_i=t_v-1$. We explain three details.

1. Sites from different groups need not have different phases when they ask for different rows. The proof of PowerStops requires the phase implication **only among sites assigned together** in its Section 2. There the unassigned sites in the selected group have equal leading coefficients $a_i$ by Section 3, since they are within bounded distance after the provisional update. Hence they come from one $t_v$. Within it, equal phases then mean equal original phases modulo $m$, as required.
2. Use a fixed bound on the number of sites for the number of available stops and for the constant $M$ in PowerStops. Its scheduling proof works unchanged if some stops are unused. The preliminary length is now $o(P/p)$ instead of bounded, which changes the final time budget by $o(N)$ and the final displacements by $o(P)$. Thus $M,N,B_0$ in PowerStops can be fixed before preparing any of the assignments.
3. In (4) of PowerStops we may replace the multiplier $A$ of $B_0$ by **any fixed positive $c$**, changing $s(jA)$ there to $s(jc)$ while retaining the subtraction $A$ in the low rule. Use $r_j=jcB_0+y_j$. For the resulting
$$
              T_j=s(jZ)-v=-cB_0-s(jc)-A+S_j
$$
   the complementary slot gives $Z\equiv-c\bmod D$, $v\equiv c+A\bmod D$. The cost in digits and additional baseline is $O_b(p)$ for PowerStops, plus $O_b(p)$ per unit of $D$ of the new adjustments. Indeed they are at nonmultiples above $N/2$, where each column of [MultipleSums](MultipleSums.md) acts at just its own coordinate. Thus
$$
                   \log_b Z+|v-cB_0-A|
                          \ll_b H_p p^2+p^4=o(P).                 \tag{3}
$$
The distinction between the total baseline and its added part matters for the next carry. The [checks](verify_growing_targets.py) test (2), the translations at the internal pivots and the two residues of the construction. [GrowingTargets](GrowingTargets.md) places the resulting intervals in a single physical river.
