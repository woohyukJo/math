# Prescribing different displacements with a linear number of digits

Fix any $b\ge2$, and write $D=b-1$, $m$ for its odd part, $s=s_b$ and $F(x)=x+s(x)$. All limits in this note are at the fixed base. We give a quantitative alternative to the large displacements in [PhaseBridge, Section 3](PhaseBridge.md). The number of inputs is fixed. The number of updates will grow.

Let $d\to\infty$ be a positive integer, let
$$
                          \mu=\tfrac12 D\log_b d ,
$$
and fix a nonempty finite list of nonnegative real numbers $a_i$ and positive real numbers $k_i$. We want to start at $a_i d+o(d)$ and end at $-k_i d+o(d)$ using **one list of translations**. The values at the start must be distinct modulo $m$ whenever the targets differ. No such condition is imposed on two inputs with the same target.

**Theorem.** There are integers $N\asymp d/\log d$ and $B=b^f\asymp d$ depending only on the fixed data and $d$. Allow a fixed number $l$ of preliminary updates. At index $N-l$ suppose the given inputs are
$$
                r_{N-l}^{(i)}=(N-l)DB+a_i d+o(d),\qquad
          k_i\ne k_{i'}\ \Longrightarrow\
                   r_{N-l}^{(i)}\not\equiv r_{N-l}^{(i')}\pmod m .
$$
There exist positive integers $Z,v$ divisible by $D$, with
$$
                    \log_b Z+v=O(d),\qquad T_j=s(jZ)-v,
$$
such that for $j=N-l,\ldots,1$ the simultaneous updates
$$
            r_{j-1}^{(i)}=F(r_j^{(i)})+T_j
       \quad\text{give}\quad
            r_0^{(i)}=-k_i d+o(d).                                \tag{1}
$$
At positive indices the inputs are positive and $O(Nd)$. At **each** preliminary index $N\ge j>N-l$ the translations are prescribed as
$$
                             T_j=-DB-s(jD).
$$
Thus the preliminary inputs can also be computed before choosing $Z,v$. The constant in $N$ may be chosen sufficiently large, and that in $B$ sufficiently large in terms of it. The proof allows a bounded rounding error in a target displacement.

The principal idea is to keep one chosen position at a number of bounded digit sum in the moving coordinates. Other positions then gain $\mu$ per step on average relative to that position, unless they actually join it. We prove this deterministically by bounding how many times each possible difference is visited.

## 1. Coordinates and the admissible translations

Put $r_j=jDB+y_j$ and require
$$
             T_j=-DB-s(jD)+S_j,\qquad S_j\in D\mathbb Z .            \tag{2}
$$
Only indices $j>N/2$ not divisible by $b$ will use nonzero $S_j$. The resulting $T_j$ satisfy the required identities $T_{bj}=T_j$. For $|y_j|<B$ and $j\ge1$ we obtain exactly
$$
 \begin{split}
    y_{j-1}&=y_j+G_j(y_j)+S_j ,\\
    G_j(y)&=
      \begin{cases}
        s(y),&y\ge0,\\
        Df+D\nu_b(j)-1-s(-1-y),&y<0 .
      \end{cases}
 \end{split}                                                       \tag{3}
$$
Indeed below the pivot one borrows from $jD$, and $\nu_b(jD)=\nu_b(j)$ even for a composite base. The residue of $r_j$, hence of $y_j$, doubles modulo $D$ on each update. Two different targets therefore cannot coalesce, since $m$ is odd.

Use $f=\lceil\log_b d\rceil+C_0$ with a sufficiently large **fixed** $C_0$. All the low coordinates will be $O(d)$ and we will allow at least ten extra digits in $B$ beyond this bound. We justify these choices in Section 4. In particular, on the negative side of (3) the increment $G_j$ is positive on the range in use.

## 2. Keeping one coordinate small

Group descending indices in blocks of $b$ of the form
$$
                    v_0+b-2,\ldots,v_0,\ v_0-1,\qquad b\mid v_0,
$$
all above $N/2$. We choose the low coordinate of a specified input at every index other than $v_0-1$ to be
$$
                        \theta=\gamma b^r,\qquad 1\le\gamma\le D .
$$
The residue fixes $\gamma$, using $D$ for residue zero. The preceding update is at an index not divisible by $b$, so this choice uses a permitted $S_{j+1}$. At $v_0$ we must use $S_{v_0}=0$, so the next input is $\theta'=\gamma b^r+\gamma$ with digit sum $2\gamma$ provided $r\ge1$. We refer to these as the selected and forced inputs. An adjustment on the index immediately before the first group prepares its first input. The output of the very last step may be taken before applying its translation $S_j$.

At a selected input the differences $z$ of the other low coordinates from the chosen one are known before the common translation preparing that input. Their next values are
$$
                  z'=z+G_j(\theta+z)-\gamma .                       \tag{4}
$$
We show that $r$ can always be chosen from a fixed finite interval of integers at least six so that the following hold simultaneously.

* For $z>0$ with $s(z)<3D$, require no carry in adding $\theta$ to $z$ or to $F(z)+\gamma$. This excludes a bounded number of $r$, since $s(F(z)+\gamma)\le s(z)+s(s(z)+\gamma)=O_b(1)$. The next gap is $F(z)$. If the next input is forced, the change in the gap on that forced step is
$$
                s(F(z)+\gamma)-\gamma\ \ge\ 1-\gamma .
$$
* For $z>0$ with $s(z)\ge3D$, require $s(\theta+z)\ge3D$. A forbidden choice requires a carry at digit $r$ and the sum of all lower digits to be below $3D$. Since digit $r$ of $z$ must be nonzero, at most $3D$ positions are forbidden. This step gives an increase at least $2D$, paying even for a decrease of $2D$ on a following forced step.
* For $z<0$ require $|z|\le b^{r-5}$ or $|z|\ge b^{r+2}$. At most eight $r$ are excluded for each $z$. In the first case the increase in (4) equals $Dr-1-s(|z|-1)\ge5D-1$. In the second, $\theta+z<0$ and the ten extra digits in $B$ give an increase at least $4D$. A forced step can again subtract at most $2D$.
* At $z=0$ the inputs stay together.

These exclusions are bounded in terms of the base and list size alone, so a fixed sufficiently long interval works. At every **complete group** on which the input has not joined the chosen one, the gap strictly increases. Indeed every selected step increases it by at least one. In the first case on the last selected step, the $b-1$ increases pay for the final loss of at most $D-1$. In the second case the final loss is at most $2D-1$ since the new gap and the forced input are both positive. Thus the last two increments together are at least one. In the third case the last two increments together are at least $2D$. This proves the assertion also at $b=2$.

### Total relative displacement

On $n=O(d/\log d)$ steps of this construction, up to the step giving equality if any, the total increase of the gap is
$$
                                  n\mu+o(d).                        \tag{5}
$$
Here is a uniform proof. At all steps of a group the changes in a gap are $O_b(\log d)$ with the fixed data understood. The initial gaps at successive group boundaries strictly increase until equality. Thus any particular input gap occurs at most $O_b(\log d)$ times, by counting the possible initial gaps of groups containing it. This includes the last, possibly incomplete group.

For every constant $C_1$, among $0\le t\le C_1d$ at most
$$
                    O_b\big(d\exp(-c_b\sqrt{\log d})\big)
$$
integers have $|s(t)-\mu|>(\log d)^{3/4}$. Indeed pad to a common power with $\log_b d+O(1)$ digits and use the exponential moment bound for independent bounded digits. Apply this to each of the finitely many shifts of $z$ or $-z$ used in (3), including the forced inputs. Only $o(d/(\log d)^2)$ steps can be exceptional even with the multiplicity just proved. On all others the gain is
$$
              \mu+O_b(1+(\log d)^{3/4})
                   +D\nu_b(j)\,\mathbf1_{\theta+z<0},
$$
using the actual chosen coordinate in place of $\theta$ at a forced input. This uses $Df=2\mu+O(1)$ and bounded digit sum for the chosen input. The sum of all $\nu_b(j)$ over $1\le j\le N$ is at most $N/(b-1)$. This proves (5). No randomness or digit independence along an individual trajectory has been assumed.

We use the same estimate for an interval with $S_j=0$ when one low coordinate starts positive and stays positive, or starts negative and is followed through its first nonnegative value. On either portion it increases strictly, and (3) and the digit count give total gain $n\mu+o(d)$. This assertion need not hold for a long stay at zero.

## 3. Assigning the displacements

For site $i$ reserve a slot of $n_i$ steps, with $n_i$ the least multiple of $b$ at least
$$
                           (a_i+k_i)d/\mu .
$$
Use one slot per site in any fixed order. Take $N$ large enough in the stated range to place these slots consecutively above $N/2$. More explicitly, choose the greatest $j_0\le N-l$ congruent to $-1\bmod b$, and arrange that $M=j_0-\sum_i n_i>N/2$. The first slot begins at input $j_0-1$ and runs through $j_0-n_1$, with the analogous convention for the others. Each consists of full groups in Section 2. Adjustments from one slot to the next use the **last update** of the previous slot, whose index is $-1\bmod b$. We first discuss provisional outputs with this last $S_j$ set to zero, then choose that common translation. The first slot uses index $j_0$ for its initial adjustment. Use $S_j=0$ through any remaining preliminary steps before this adjustment.

Keep track of assigned sites. Up to a common additive constant of size $O(d)$, before each slot the low coordinates are
$$
    \begin{array}{ll}
       a_i d+o(d) & \text{unassigned},\\
       -k_i d+o(d) & \text{assigned}.
    \end{array}                                                     \tag{6}
$$
The preliminary steps and provisional $j_0$ step preserve the initial formula because there are only boundedly many and their gains are $O_b(\log d)$. A common translation never changes the claim.

If the site of the current slot is unassigned, keep its low coordinate small as in Section 2. On all sites which have not joined it, (5) gives the change of **relative** position $(a_i+k_i)d+o(d)$, here indexing the chosen site by $i$. Thus, after subtracting a common change, the chosen site has moved from $a_i d$ to $-k_i d$ to within $o(d)$, and the other sites which stayed separate retain their values in (6). Mark the chosen site and every site now equal to it as assigned. These additional assignments are valid even if the sites were unassigned with different $a$'s, since equal values imply equal $k$'s. In particular this rule does not pay twice for a coalescence.

If the site of this slot has already been assigned, translate all inputs at the beginning of the slot by a common multiple of $D$ to make their minimum lie in $[d,d+D)$. Use zero adjustments throughout this slot, up to its final common translation. All sites have provisional change $n_i\mu+o(d)$ by the last paragraph of Section 2. Hence (6) persists.

Use the final common adjustment $S_M$ to set the coordinates at index $M-1$ to
$$
                       -k_i d-(M-1)\mu+o(d),
$$
by rounding a common translation to a multiple of $D$. At all remaining indices use $S_j=0$. No coordinate can reach zero or become positive before the end: up to such a first crossing its gain would be at most $(M-1)\mu+o(d)$, whereas every $k_i$ is strictly positive. Applying the estimate through the whole tail gives (1).

## 4. Size bounds and digit cost

We detail the choice of $C_0$ to avoid a dependence between the bounds in (3) and the width of its chart. For any fixed $C_0$ and all sufficiently large $d$, the gains $|G_j|$ are at most $4D\log_b d$ within $|y|<B$, since $j\le N=O(d/\log d)$. All pairwise differences are therefore bounded by a fixed multiple of $d$, independent of $C_0$, up to a first failure. At each slot the common adjustment makes one input bounded, or the least input between $d$ and $d+D$. In a slot with a chosen site that coordinate stays bounded, and an idle slot has total gain bounded by $4DN\log_b d$. For the last adjustment one can set the first site's position to the specified formula by rounding, and its size and all remaining gains are bounded by the same type of estimate. Thus a fixed bound $C_2d$ on absolute coordinates and differences, enlarged to include all provisional outputs, follows before any first failure. Choose $C_0$ so $C_2d+1<b^{f-10}$. This verifies the chart and the negative-side margin. In particular $r_j>0$ for every $j>0$.

The only adjustments of size $O(d)$ are at the bounded number of connections, all at indices $i\equiv-1\bmod b$, $i>N/2$. All other nonzero adjustments have size $O_b(1)$ by (3) at the chosen site and its bounded inputs. To implement (2) use the following digit strings, adding their digit sums by concatenation with padding through multiplier $N$.

1. One complementary slot of [WindowChange, (1)](WindowChange.md) gives $-s(jD)$ plus a constant multiple of $D$ at digit cost $O_b(\log N)$. Add $DB$ to the baseline $v$ for the first term of (2).
2. For any $i>N/2$, $b\nmid i$, a column of [MultipleSums](MultipleSums.md) is $D$ at $i$ and zero at every other $j\le N$. Every bounded adjustment can therefore be paid at cost $O_b(\log N)$ by using boundedly many direct and complementary slots, as in [PhaseBridge, Section 2](PhaseBridge.md).
3. For a connection, $(i,b)=1$. An adjustment of magnitude $D t$ can be paid at cost $O_b(t+\log N)$. Take the least power $Q>N^2$ and $w=\lfloor(Q-1)/i\rfloor$. Choose $0\le l<b^{t+1}$ with $1+il\equiv b^t\bmod b^{t+1}$. Compare
$$
       A_l(j)=s(j(w+1+lQ))-s(j(w+lQ))
$$
   with $A_0(j)$. All low parts modulo $Q$ are independent of $l$. For $j\ne i$ the two quotients by $Q$ at fixed $l$ are equal, since the two unshifted arguments straddle $jQ/i$ within distance $N$ and $j/i$ is not integral. At $j=i$ the quotients are $il,il+1$. Hence $A_l-A_0$ is zero off $i$ and equals $-Dt$ there. Changing the sign is allowed by the same complementary slots. The product lengths including padding are $O_b(t+\log N)$.

The total digit cost including baselines is $O_b(N\log N+d)=O_b(d)$. We can add one dummy constant slot to make $Z,v$ positive. Since $s(Z)=v+T_1$ and both terms on the right are multiples of $D$, we have $D\mid Z$ as well. This proves the theorem. $\square$

[The application to actual orbits](ShortPrograms.md) uses the $o(d)$ accuracy in linear-width intervals. The [checks](verify_sparse_steps.py) test both signs, the forced updates, the progress of each nonzero gap, the ledger in (2), and the single-coordinate construction.
