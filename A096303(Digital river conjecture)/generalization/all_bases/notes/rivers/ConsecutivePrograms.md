# Independent time choices at consecutive physical boundaries

Write $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$, $F(x)=x+s(x)$ and $T_e(x)=F(x)+e$. We use the programming of [CommonHeight](CommonHeight.md), now with **fixed** outer drifts after the boundaries. Its earlier separation by different powers is replaced by a short sequence of digit carries that distinguishes tied values.

For each item $i$ prescribe integers $A_i,d_i$ with
$$
                 d_i>e,\qquad d_i\equiv2-A_i\pmod D .
$$
Assume the $d_i$ are distinct. The list at $i$ consists of a fixed finite set of pairs $(\tau,w)$, $\tau\ge1$, $w\ge0$, whose residues $\zeta=1-A_i-\tau-w\bmod m$ belong to a given doubling cycle. The list, cycle and integer correction $k_i(\zeta)\ge1$ can all depend on $i$. Use a correction depending on the residue at the listed point, allowing different choices on different lists.

Take $P=b^h$, $H=Dh$ and
$$
                 l_i=(P+H-A_i+1-d_i)/D.
$$
A boundary $Y_i=V_i b^{l_i}$ with $s(V_i)=d_i-e$ and $b\nmid V_i$ gives local drift $P-H-A_i$ just before the boundary in a block of length $P^2$, and drift $d_i$ just after it over length $b^{l_i}$. The integer $V_i$ here is a prefix, independent of $P$.

**Theorem.** In each of the two settings below there are arbitrarily large common $h$, even on any prescribed arithmetic progression of heights, with times $N_i$ such that within each list
$$
       T_e^{\,N_i-k_i(\zeta)}(Y_i-\tau P-1-w)                        \tag{1}
$$
are equal exactly when the corrected phases $2^{-k_i(\zeta)}\zeta\bmod m$ agree. These visits lie in $Y_i+[0,b^{l_i})$. This works at **all** the stated prefixes, on the same physical map. The height can depend on the whole set of prescriptions.

* **Adjacent boundaries.** Take a sufficiently large base, $0\le i\le l\le D-\lceil4b/5\rceil$, $A_i=A_0-i$, $d_i=d_0+i$. Then the exponents $l_i$ coincide, say with $l_*$. Choose a prefix $V$ with digit sum $d_0-e$ and units digit one. The boundaries $(V+i)b^{l_*}$ are consecutive multiples of one width.
* **Nested boundaries.** Take any $b\ge4$ and any fixed $l\ge1$. Use $A_i=A_0$, $d_i=d_0+Di$ for $0\le i\le l$. Then $l_i=l_0-i$. With a prefix $V$ as above take $V_i=(V+1)b^i-1$. The boundaries
$$
                     (V+1)b^{l_0}-b^{l_0-i}
$$
approach one right boundary in chronological order. Here the same terminal table can be used with independent prescriptions for the different drifts.

In particular all members of each list can be sent to one point in its next block. Choose the corrections from $1,\ldots,\ell_i$ for a cycle of period $\ell_i$. The program gives no control over an input that avoids the listed positions.

## 1. One family of final drifts

We will have a large integer $d\equiv1\bmod D$, a common digit sum $s_0$ and
$$
         d_i'=d_i+s_0,\qquad t_i=d-d_i'\ge0,\qquad t_i=O(\log d).
$$
The $t_i$ are distinct. At drift $d_i'$ we require a row experiment sending all starts
$$
                      x=k d_i'+O(\log d)                           \tag{2}
$$
at times $n_i-k$ to the same point precisely for equal $2^{-k}(x+d_i')\bmod m$. Only the fixed positive $k$ in the given lists are required. We will have $n_i\le 2d$.

For adjacent boundaries use $d=b^r$, $s_0=b^r-Dr-D-d_0$ with $r\to\infty$. Then $d_i'=b^r-Dr-(D-i)$ and [LinearRows](LinearRows.md) applies with $n_i=b^{r-1}+1$. Indeed the coefficients are in the whole permitted interval, the row numbers are fixed and the discrepancy from $k b^r$ is $O(\log d)$.

For nested boundaries take the multiplier and progression of [DelayedRemainder, Sections 1–2](DelayedRemainder.md). Write $d=P_* Z_*$ for its main product, congruent to one modulo $D$. Choose a member $C_0$ of its interval of subtractions such that all $C_0-Di$ are also members. This is possible since the length in progression steps tends to infinity. Put $s_0=d-C_0-d_0$. Thus $t_i=C_0-Di=O(\log d)$. Use that theorem on track zero, for which the row centers are $kd$. Both one-sided widths exceed every fixed multiple of $\log d$. The indicated time bound follows from that theorem. In both settings $s_0\to\infty$. Constants on $O(\log d)$ can depend on all the fixed data.

## 2. Separating tied inputs

Take $R$ sufficiently large but bounded, with $R\equiv s_0\bmod D$. Allow the additional congruence on $R$ in CommonHeight, Section 3, if prescribing a progression. Use $n=b^{q+1}-1$ with a sufficiently large fixed $q$. Read $j=n,n-1,\ldots,1$ using
$$
 \begin{split}
      r_n&=R+A_i+F(w)+s(\tau),\qquad u=\tau-1-(n-j),\\
      r_{j-1}&=F(r_j)+T_j+t_i+
        \begin{cases}d_i+A_i+s(u-1)&u\ge1,\\0&u\le0.\end{cases}     \tag{3}
 \end{split}
$$
Use common multiples $T_j$ of $D$, with $T_{bj}=T_j$ whenever both indices are used. Leave the first $\max\tau+1$ translations zero. By the congruences in (3), for $u\le0$,
$$
                 r_j+t_i\equiv -2^{n-j+1}\zeta\bmod m .            \tag{4}
$$
At this stage all entries are nonnegative and $O(\log d)$, since the $d_i$ themselves are fixed. Take $R$ large enough to cover all the bounded negative corrections.

In the remaining range above $b^q+1$ use disjoint triples of consecutive indices with no multiple of $b$. There are as many as needed since $b\ge4$. All are free in the constraint $T_{bj}=T_j$. We use only a fixed number depending on the lists. Outside the triples in this range set the translations to zero.

At the beginning and end of each operation keep all values in the form
$$
                             r_j=\nu d+O(\log d),
$$
where each item has an integer $\nu\ge0$ bounded in terms of the prescribed data. Initially the integers are all zero. Write $x=F(r_j)+t_i$. Given a threshold $a$ equal to one of the $x$ and a positive integer $H_0$ of bounded size, in two free steps we can add $H_0$ to the integers of **exactly** the items with $x\le a$, keeping nonnegative values. Take
$$
 \lambda=\lfloor H_0 d/D\rfloor,\qquad B_*=\gamma b^\lambda,\quad
 1\le\gamma\le D,\quad\gamma\equiv a+1\bmod D .
$$
Use $T_j=B_*-1-a$ and $T_{j-1}=\gamma-B_*+D\lfloor a/D\rfloor$. At the intermediate clock an item with $x\le a$ is at $B_*-1-f$ with $f=a-x\ge0$. Its next value is
$$
             D\lambda+2\gamma-2-F(f)+D\lfloor a/D\rfloor+t_i
                    = x+H_0d+O(\log d).
$$
An item with $x>a$ is at $B_*+z$, $z=x-a-1\ge0$, and then at $F(z)+2\gamma+D\lfloor a/D\rfloor+t_i=x+O(\log d)$. The formulas follow by complementation and addition, since $f,z=O(d)<b^\lambda$. All intermediate values and both final types are nonnegative for large $d$.

Call two items distinguishable if they have different $i$ or different $\zeta$. Whenever two distinguishable items have the same current integer, we can split them inside one free triple. If their $x$ values differ, use the lower of the two as threshold. If their $x$ values agree, (4) implies that the two $i$ differ. Use a zero translation on the first step. The resulting $r$ values agree **exactly**, so the next tested values $F(r)+t_i$ differ by the distinct $t_i$. Apply the two-step operation there. Any unused step in the triple has zero translation. In either case take $H_0$ strictly greater than all current integers. Two previously different integers cannot become equal. Thus at most the total number of items minus one such operations suffice, and all resulting integers are bounded by two to the power of the number of items. The comparison defining the threshold uses the actual values even when two of the leading integers coincide.

## 3. Assigning the corrections

Choose a fixed integer $E$ greater than three times the last bound plus $3\max k_i+10$. Process each integer group once in increasing order of its present integer $\nu$. Within the group $k=k_i(\zeta)$ is common. In two free steps with threshold the largest tested value of this group, add $E-k-\nu$ to its integer. This affects precisely that group, since assigned groups are strictly higher than every unassigned one. Equality between two groups that have both been assigned is harmless. There are enough triples by fixing $q$ for the combined number of separations and assignments before taking $d$ large.

Put $E'=D\lfloor E d/D\rfloor$. Each item now has value $E'-k d_i'+O(\log d)$. Use $T_{b^q+1}=qE'$ and $T_j=-E'$ at $1,b,\ldots,b^q$, with zero on all other remaining positions. This pays for the first $q$ subtractions, leaving every input nonnegative. The last subtraction gives
$$
                              r_0=-k d_i'+O(\log d).                 \tag{5}
$$
The extra digit sums and $t_i$ in the fixed number of steps have cost $O(\log d)$ in total, including the possible zero-translation positions after assignment. All nonzero translations other than the final repeated family are on free indices.

## 4. Placing the boundaries

Use [PhaseBridge, Section 2](PhaseBridge.md) to realize these translations as $s(jZ)-v=T_j$ with $Z,v$ positive multiples of $D$. As in CommonHeight take
$$
     W=b^f Z,\qquad
     \Lambda=(W+v-d+1)/D,\qquad
     X=U b^\Lambda,\qquad H=X-nW-R,\qquad h=H/D .
$$
Choose $f$ large enough for the digit separations of that proof and to have $b^\Lambda>20d^2$. Take $s(U)=s_0$ with nonzero units digit. The congruences for the height progression have a solution by CommonHeight, Section 3, since $s_0$ exceeds its fixed modulus for large $d$. In particular the highest one in $U$ can be moved to give arbitrarily large heights after the other choices are fixed.

At the boundary $Y_i$ the last prefix in units of $P^2$ has weight plus $e$ equal to $d_i-1+D(l_i-2h)=P-H-A_i$. An ordinary step from the listed point gives offset $H-1-A_i-F(w)-s(\tau)$ relative to the position $(\tau-1)P$ below $Y_i$. Complementing the distance $jW+r_j$ below $X$ gives exactly (3) by the calculation in CommonHeight, Section 3. Thus after $n+1$ ordinary steps from the listed point the position is $Y_i+X-1-r_0$, of local drift $d_i'$ and local phase $2^{n+1}\zeta$. Formula (5) is precisely the input required in (2). Apply the row test and take $N_i=n+1+n_i$. The steps fit in the local interval of width $b^\Lambda$ by the choice of $f$, and in the block of width $b^{l_i}$ for large $h$. This proves (1).

The prefixes in the theorem have the required weights and units digits. In the nested case successive boundaries differ by $D b^{l_i-1}$, which is much larger than $X+20d^2$ at these heights. Thus every programmed meeting takes place before the next boundary. In particular none of the local calculations requires two distinct rules on an overlapping part of a trajectory. $\square$

## 5. One trajectory must avoid many lists

Choose a nonzero label with $r\ge2$ pairwise disjoint earlier trajectories at drift $e$, and merge the list at each boundary of one such family. At most one of the $r$ trajectories can visit a listed point in each list. At least one trajectory therefore avoids the entire list at at least $\lceil(l+1)(1-1/r)\rceil$ of the boundaries. This conclusion concerns the **same** earlier trajectories at every boundary. In the nested setting one may take the whole $C$ table of [CoefficientSweep](CoefficientSweep.md) each time and prescribe the progression with $t_h=\ell$. Each avoidance then requires a failed physical passage through the consecutive blocks described there. The bound on the number of failed offsets at one height does not by itself prohibit these repeated avoidances.

The [checks](verify_consecutive_programs.py) test the discrimination after an equality, the two-step formulas for arbitrary lower subsets, the final corrections and the serial prefix identities.
