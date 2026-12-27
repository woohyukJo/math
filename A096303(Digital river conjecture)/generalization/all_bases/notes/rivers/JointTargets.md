# A common start for independent choices at finitely many drifts

Let $b$ be sufficiently large, $D=b-1=2^\alpha m$ with $m$ odd, $F(x)=x+s_b(x)$ and $T_e(x)=F(x)+e$. Permit $x,e\ge0$, $x+e>0$. Denote the meeting relation at drift $e$ by $\sim_e$ and the doubling cycle of $x+e\bmod m$ by $\mathcal R_e(x)$.

**Theorem (hand proof candidate).** Fix any finite collection of **distinct** nonnegative integer drifts $e_i$, with no bound on their differences. For prescribed starts $z_i$ at the respective drifts and a residue $a\bmod D$, the following are equivalent.

* For each $i$ the residue $a+e_i\bmod m$ belongs to $\mathcal R_{e_i}(z_i)$.
* There are arbitrarily large $x\equiv a\bmod D$ satisfying $x\sim_{e_i}z_i$ simultaneously for every $i$.

More generally, for fixed $L$ prescribe a permitted start $z_{i,\phi}$ at drift $e_i$ for each phase $\phi$ in that drift, requiring $\phi\in\mathcal R_{e_i}(z_{i,\phi})$. One can arrange simultaneously
$$
          x+u\ \sim_{e_i}\ z_{i,\phi},
            \qquad 0\le u<L,\qquad \phi=a+u+e_i\bmod m.             \tag{1}
$$
Each comparison in (1) uses a single fixed drift. The meeting times need not agree. In particular the joint map from one residue progression to the product of the corresponding sets of permanent classes is onto, with every tuple occurring infinitely often. This is compatible with a product of singleton sets.

Here we use two spatial scales following the initial digit construction. At the first scale the local drift depends on $i$. A further prefix sends each of these drifts to the **same** drift admitting a short row test. We need the partition consistency of [CommonRectangle](CommonRectangle.md), since earlier orbits can jump past the second prefix when they cross the first boundary.

## 1. The scales and colors

Choose arbitrarily large parameters $n$ and the simultaneous rectangle of CommonRectangle with drift interval $[d_-,d_+]$ and exponent interval $[K_{j_1},K_{j_2}]$. Set $E=\max_i e_i+1$. Use a drift $d$ in one of its selected $\mathcal D_p$ with $d-E\ge d_-$, taking an interior $p$. We can take $d\bmod D$ fixed as $n$ varies by using one fixed integer $A$ in (1) there. Put
$$
     s_0=d-E,\qquad a_i=e_i+s_0,\qquad t_i=d+\delta-a_i,
                   \qquad \delta=[1-d]_D .
$$
Then the $a_i$ are all in the rectangle, the $t_i$ are fixed distinct positive integers, and $d'=d+\delta$ is one modulo $D$. Use
$$
                 \kappa=K_{j_1+1},\quad B=b^\kappa .
$$
Choose fixed positive integers $v_i$ with $s_b(v_i)=E-e_i$, for instance repunits. Thus $a_i+s_b(v_i)=d$. Take $V$ any fixed integer greater than every $v_i$.

We use an exponent $\Lambda$ with
$$
                     2\kappa+4\le\Lambda<K_{j_2},                   \tag{2}
$$
chosen later. At $X=U b^\Lambda$ take the prefix $U$ with $s_b(U)=s_0$ to be a repunit of length $s_0$. At drift $e_i$ the entire block $[X,X+b^\Lambda)$ uses the rule $T_{a_i}$ in local positions. Within it the block with prefix $v_i$ at length $B$, starting at $X+v_iB$, uses $T_d$.

Give all input offsets below $b^{\Lambda-2}$ at drift $a_i$ colors by their first offsets at $b^{\Lambda-1}$, separately on each label. There are $r_{\mathcal R}$ colors on label $\mathcal R$ by CommonRectangle. Each occurs among
$$
                  v_iB+w,\qquad 0\le w<m,\quad
                                      w+d\bmod m\in\mathcal R .     \tag{3}
$$
Indeed the colors all occur below $b^{\kappa-1}$ by the smaller rank and consistency. The translation in CommonRectangle, part 3, applies with top exponent $\Lambda-1$ by the same proof, since (2) leaves room and $v_i<B$. Thus the $r_{\mathcal R}$ parts are identified with the local ones at drift $d$. These latter parts are represented below $m$. Equivalently each earlier color reaches this block at a small offset. This is why we do not need an entry bound at $v_i B$ from the jump across $X$.

If $\ell=|\mathcal R|<b^{3/4}$ the color count is one. Otherwise the row argument in [RepresentativeTowers, Section 3](RepresentativeTowers.md) applies to this $d$ on $\mathcal R$, by the common coefficient check in CommonRectangle, Section 1. In particular an offset $k d+O(\log d)$ at $X+v_i B$, for fixed positive $k$, meets the bounded representative of its row-corrected phase within the block of length $B$. All colors and positions used for comparisons in this section occur before exiting the $b^\Lambda$ block: in particular $b^{\Lambda-1}+a_i+D\Lambda<b^\Lambda$.

## 2. The finite assignment problem

First take the ordinary case (1). Prepare every choice of one representative phase $\eta_{i,\phi}$ on the cycle of each $\phi$ at drift $e_i$. There are finitely many choices, independent of $n$. For each choice take one positive integer $R\equiv s_0-a\bmod D$, to be separated below. Choose a fixed sufficiently large $q$ and $N=b^{q+1}-1$. The physical origins will be $x=X-NW-R$ with $W\equiv0\bmod D$ independent of the choice. For the item $(i,u,R)$ require $1\le k\le m$ with
$$
                 2^{N-k}\phi=\eta_{i,\phi}\pmod m .
$$
As in [LocalTargets](LocalTargets.md), read indices $j=N,\ldots,1$ with residuals
$$
        r_N=R-1-u,\qquad
        r_{j-1}=F(r_j)+T_j+t_i .                                    \tag{4}
$$
Use common multiples $T_j$ of $D$ subject to $T_{bj}=T_j$ when both are present. The aim is
$$
                    r_0=-v_i B-kd+O(\log d).                        \tag{5}
$$
All inputs at positive indices will be nonnegative. The phase identity is $r_j+t_i\equiv-2^{N-j}\phi\bmod m$.

We also allow the following variant, **in place of** the ordinary initialization. For each $i$ choose $A_i$ with $e_i\equiv2-A_i\bmod D$ and a fixed finite table $(\tau,w)$ as in [TargetPassage](TargetPassage.md). Use $a=0$, a common $H=X-NW-R$ in place of $x$, and the offsets (3) of LocalTargets with $A_i$ in place of $A$. For this case take $r_N=R+A_i+F(w)+s_b(\tau)$, adding $e_i+A_i+s_b(l-1)$ on updates in (4) while $l=\tau-1-(N-j)\ge1$. Choose the target by $2^{N+1-k}\zeta=\eta_{i,\zeta}$ for $\zeta=1-A_i-\tau-w\bmod m$, just as there. The remaining argument is common.

### Separating tied values before the large carries

All the following initial preparations are at fixed integer sizes, independently of $n$. Take $q$ with enough free triples and pairs above $b^q+1$ for the operations below, none using an index divisible by $b$. The number required is bounded by a constant times the total number of items. Begin with zero translations through all the fixed corrections in the variant. Values at this point are nonnegative, with the indicated phase rule. Use $R$ in an arithmetic progression of large fixed spacing $C$ divisible by $D$ and with all its terms positive of order $C$.

First separate different choices of $R$ into groups of different leading sizes. Here is the bounded operation used for this and the remaining ties. With a large auxiliary integer $D_0$ taken after $C$, let the leading size of an item be $\nu$ when its residual is $\nu D_0+O(\log D_0)$, allowing constants depending on $C$. All leading sizes are zero initially. The two-step operation in [ConsecutivePrograms, Section 2](ConsecutivePrograms.md) with $D_0$ as size parameter increases the leading size by any fixed positive integer $l$ at exactly those sites with
$$
                             F(r_j)+t_i\le a_* .
$$
It leaves the others at the same leading size. Its translations are $Z_*-1-a_*$ and $\gamma-Z_*+D\lfloor a_*/D\rfloor$, with $Z_*=\gamma b^{\lfloor l D_0/D\rfloor}$ and $1\le\gamma\le D$ congruent to $a_*+1\bmod D$. Indeed the lower values acquire the term $D\lfloor lD_0/D\rfloor$ by complementation, and the upper values incur only digit-sum errors. This formula includes $t_i$ in the tested value and again on the second step. All inputs are nonnegative.

Select the groups of different $R$ in increasing order, each time taking as threshold the greatest tested value in the next group still at size zero. Raise this group to a fresh positive size above all previous ones. The remaining size-zero inputs change by $O(1+\log C)$ at each pair or idle step by the ordinary formula (7) in LocalTargets with $t_i$ in place of $\delta$. Thus they stay separated by choice of $R$ when $C$ is sufficiently large. Already raised groups are above the next threshold.

Within a leading size still shared by items with different drift or different initial phase, select a pair of such items. If their tested values differ, use the smaller as threshold. If equal they must have different drifts by the phase rule. One zero translation makes their residuals identical, so the next tested values differ by the distinct $t_i$. Use the operation there. Always choose $l$ above the current maximum leading size. This preserves all earlier distinctions and increases the total number of different sizes. It takes at most the number of items many triples, and each size stays bounded independently of $D_0$. Now fix $D_0$ sufficiently large. Even after a fixed number of further ordinary steps or pairs of the bounded-update type on these still unassigned items, different leading sizes cannot tie. Such operations change their values by $O(1+\log D_0)$ each. At a remaining tie the required $i,k$ are the same.

## 3. A large displacement with a small low part

The following step sends different drifts to different spatial prefixes. We keep the high and low parts of a residual separate; an estimate $O(\log B)$ on a residual error would be far too large relative to $d$.

Put $K=m+2$. Take the minimum $a_*$ of the tested values $F(r_j)+t_i$ among unassigned items and use a free pair as above, now with
$$
                \lambda=\left\lfloor
                    \frac{(V-v_i)B+(K-k)d}{D}\right\rfloor,\qquad
                   Z_*=\gamma b^\lambda .                          \tag{6}
$$
All minimizers share $i,k$. Use the same two translations $Z_*-1-a_*$ and $\gamma-Z_*+D\lfloor a_*/D\rfloor$. In two steps the minimizers reach
$$
                     (V-v_i)B+(K-k)d+O(1) .                         \tag{7}
$$
All other unassigned sites have the previous ordinary bound independent of $n$. Each already assigned site keeps its own form (7) with $O(\log d)$ error. Indeed its tested value $y$ gives intermediate position $Z_*+z$, $z=y-a_*-1$, with $0\le z<b^\lambda$. The low part of $z$ in units of $B$ is positive and $O(d)$ since $K-k\ge2$, and its high part is exactly that site's fixed $V-v_i$. Thus $s_b(z)=O(\log d)$, and the ordinary formula after the pair preserves the claimed accuracy. Unused zero translations have the same property. This also proves that assigned sites remain above all thresholds on subsequent pairs.

After all assignments take
$$
                            E'=D\lfloor(VB+Kd)/D\rfloor .
$$
Use $T_{b^q+1}=qE'$ and subtract $E'$ at each of $1,b,\ldots,b^q$. End with zero translations elsewhere. Prior to the final subtraction, every input still has a fixed nonnegative high part in units of $B$ and a positive low part of order $d$. In fact before the update at index one the possible high parts are $(1+j')V-v_i$ with $0\le j'\le q$ and corresponding low parts $((1+j')K-k)d+O(\log d)$. Thus digit sums are still $O(\log d)$ even though $B$ can be much larger than $b^d$. The final subtraction proves (5).

## 4. Placing the common origin and choosing the targets

Apply [PhaseBridge, Section 2](PhaseBridge.md) to get $s_b(jZ)-v=T_j$ with $Z,v$ positive multiples of $D$. The bound of TargetPassage, Section 1, gives both the digit length of $Z$ and $v$ at most $b^{O(B)}$ since all the data sets are fixed and (6) has $\lambda=O(B)$. Take
$$
       f=b^{B^2},\qquad W=b^f Z,\qquad
                        \Lambda=(W+v-d'+1)/D .
$$
It is integral and $\log_b\Lambda=f+o(f)$. This supplies (2): $\kappa=K_{j_1+1}$, $B=b^\kappa$, and $K_{j_2}$ exceeds any fixed number of exponentiations of $\kappa$ eventually by the growing stage difference. All the intermediate values at positive indices are below $b^f$, and $NW+R=o(b^\Lambda)$. Thus every candidate origin $x=X-NW-R$ is positive, arbitrarily large and has the prescribed residue.

Follow each target, allowing even any permitted target below $X$, at its prescribed drift $e_i$. At the first approach to $X$ from below the jumps are $O_b(\Lambda)$ since the digit length of $X$ is $\Lambda+s_0$. The entry offset is below $b^{\Lambda-2}$, and the drift in the next block is $a_i$. Section 1 therefore assigns it the color of some point in (3). For each $i,\phi$ choose its representative phase $\eta_{i,\phi}$ there. The entire preceding construction of $X,\Lambda$ and all the candidates is independent of these choices. Select the $R$ for this assignment.

At an input $X-1-y=jW+r_j$, $j\ge1$, the digit sum is
$$
                   s_b(y)=s_0-1+D\Lambda-s_b(jZ)-s_b(r_j).
$$
This gives (4) for the physical update under $T_{e_i}$ because $d'-a_i=t_i$, including the corrections of the specified variant if used. The final offset at $X$ is $v_i B+kd+O(\log d)$. For long labels, (4) of LocalTargets at drift $d$ in the corresponding small block gives the prescribed representative in (3). For the other labels there is just one color throughout the large block. In either case the programmed site meets its target by the common exit at local exponent $\Lambda-1$. Those exit positions are below $X+b^\Lambda$. This proves (1), its variant, and the nontrivial implication of the theorem. The other implication follows from $T_e(x)+e\equiv2(x+e)\bmod m$. $\square$

The [integer checks](verify_joint_targets.py) test the conversion to different prefixes, the bounded low residues during the large displacements, and the two-level comparison of colors. No actual assertion about a particular number of permanent classes is used in the construction.
