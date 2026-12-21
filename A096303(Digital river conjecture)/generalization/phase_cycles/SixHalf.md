# A coefficient-three lower bound from two simultaneous inductions

Use $s=s_6$, $F(x)=x+s(x)$. After the first repeat in [SixLaunch](SixLaunch.md) the trajectory from the initial shifted residue 1 has comparison phase 1 and starts at 9. We give a deadline for its second repeat.

**Theorem.** Put $T=6^k$, $k\ge3$. For the exact comparison
$$
 x'=F(x)+3-s(i),\qquad x-i+2\equiv2^i\bmod5 \tag{1}
$$
the following assertions hold.

* **A.** From any nonnegative value at clock 12, the path reaches $3T/2$ by clock $T$.
* **B.** From any value at least $T/2$ at a clock from 0 to 12, the path reaches $5T/2$ by clock $T$.

The path stays nonnegative up to the asserted attainment. In A, for $k\ge4$, it reaches $T$ by clock $5T/12+2$. The same conclusions A apply from $x_0=9$ since the values up to clock 12 are positive.

The half-block condition B is needed for propagation of A. The two assertions concern attainment during a word. One cannot replace that assertion by the same lower bound on its final value.

## 1. Initial arithmetic and a speed-six comparison

For $T=216$ a B input reaches clock 12 with value at least 99 unless the target was already passed: $\sum_{i=0}^{11}\max(0,s(i)-3)=9$. For a coefficient $c$ in phase 1, from a lower bound $v$ at clock $i$ use the least $y\ge v$ with $y-i+c-1\equiv2^i\bmod5$. Form the next lower bound
$$
 \min_{l\ge0} F(y+5l)+c-s(i).
$$
Only terms with $5l\le s(y)$ can improve on the first trial. The following bounds are from clock 12, displayed at intervals of six steps. The last column continues one step at a time, capping at the target in the first two rows.

| $c$ | Initial bound | Six-step lower bounds | Last steps |
|---:|---:|---|---|
|3|0|5, 18, 37, 30, 54, 77, 101, 119, 143, 161, 215, 233, 252, 255, 254, 247, 271, 294, 313|318, 322, 324|
|3|99|145, 178, 217, 210, 239, 272, 306, 329, 353, 371, 425, 458, 487, 510, 529|534, 538, 540|
|6|0|42, 85, 119, 157, 221, 264, 303, 356, 415, 443|455, 468|

The first two rows give the base cases. The last row gives the auxiliary fact below.

**Auxiliary fact.** Suppose $C\ge108$ is a multiple of 36. At coefficient 6 and phase 1 any nonnegative start at a clock from 0 to 12 reaches $6C-2$ by clock $C+2$ with no prior negative state.

The costs through clock 11 are at most 6. At clock 74 the last row gives a lower bound of 468 unless the target was already attained. For the subsequent comparison put $z=x+2$. Then
$$
 z'\ge F(z)+4-s(i),\qquad z-i+3\equiv2^i\bmod5
$$
by subadditivity. The argument in [SixFast](SixFast.md) applies starting at $74=108-34$ with first target $6\cdot108$, since $z\ge6(108-36)$. To check the use with an inequality, in the displacement coordinates all the update equalities of that proof become upper inequalities. Its maxima already allow smaller values on the prescribed residue, and a larger upward crossing qualifies immediately. At a fall the new target is selected from the input and the new displacement has the same upper bound as in that proof. In the ordinary blocks the starting state is at least 432 and the displacement below the target is at most 215. After a change of target to $6D$ at a fall the bounds there give displacement strictly below $6D-2$: for order at most 8 the displayed ceilings are at most 64, and at higher orders they are at most $2\cdot5\nu_6(D)+63$. Thus $z$ stays at least 2. This proves the auxiliary fact.

## 2. Transfer across levels

For the induction step put $R=T/6$ and $U=R/6$. We use the level retention and re-entry estimates in [SixLevels](SixLevels.md). They account for an earlier attainment followed by a possible fall back below a level. All translations below remove the same high digit sums from the congruence as from the coefficient, and all translated clocks begin at multiples of four. Thus the local phase stays 1. In every comparison we may stop on reaching its target; if a target has been passed earlier the same level estimates apply.

### Proof of A at $T$

From A at $R$ the path reaches $3R/2$ by clock $R$. By the second row of SixLevels there is an input at clock $R+j$, $0\le j\le12$, at least $3R/2$. Subtract $R$ from the state and clock. Up to the target $7R/2$ the new coefficient is still 3, and the initial value is at least $R/2$. By B at $R$ the target $7R/2$ is reached by clock $2R$.

At $2R$ we therefore have at least $3R$ by the third row of SixLevels. Subtract $3R$ from the state and $2R$ from the clock. The new coefficient is 4. Up to the target $6R$ the position prefix 3 leaves room for $3R$ and the clock prefix 2 leaves room for the entire required time. By SixFast with $C=R/2$, a multiple of 36, the target $6R$ is reached by
$$
 2R+R/2+2=5T/12+2 .
$$
Finally use the clock-$3R$ transition at level $6R$ in SixLevels. This gives $9R=3T/2$ by clock $6R=T$.

### Proof of B at $T$

Subtract $3R$ from the state at the initial input. The coefficient is 6 until reaching $6R$ or the end of the first $R$ clocks. The auxiliary fact with $C=R/2$ gives attainment of $6R-2$ by clock $R/2+2$. Apply the first row of SixLevels to obtain $13R/2$ by clock $R$.

At some clock $R+j$, $0\le j\le12$, we now have at least $13R/2$. Subtract $6R$ from the state and $R$ from the clock, giving coefficient 3. Use B at $R$ to reach $17R/2$ by $2R$. The transition at $2R$ gives at least $8R$. Now subtract $8R$ and clock prefix $2R$. Since $s(8)=3$, the coefficient is 4. The next target $12R$ is $4R$ away in local coordinates. There is room for the whole range because $8$ has last digit 2. By SixFast with $C=2R/3=4U$ this target is reached by $2R+2R/3+2<3R$.

Use the clock-$3R$ transition at $12R$ in SixLevels. This gives $15R=5T/2$ by clock $6R=T$. This proves both inductions. $\square$

## 3. Consequence for the two rivers

Use $h=6^l+11$, $P=6^h$, $Q=P/6$, $d=P-5h-4$ as in SixLaunch. In its physical rule the local coefficient from $i=Q$ to $i=P-1$ is 3 since $s(Q+t)=1+s(t)$ for $0\le t<5Q$. Until the next repeat the phase-1 trajectory follows (1) from 9. Assertion A with $T=P$ shows that the responsible input for its second repeat occurs no later than assigned index
$$
 Q+5P/12+1=7Q/2+1<P .
$$
The other trajectory repeats at $2Q-1$. To separate these times in the required direction one still needs a **lower** bound on the first trajectory's repeat time. Controlling the subsequent repetitions is a separate step.
