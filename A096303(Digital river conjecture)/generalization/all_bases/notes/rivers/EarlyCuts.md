# Removing the last two extra first offsets

Fix a sufficiently large base $b$, write $D=b-1=2^\alpha m$ with $m$ odd, and use $T_e(x)=x+s_b(x)+e$ on $e,x\ge0$, $x+e>0$. A label $\mathcal R$ is a doubling cycle of $x+e\bmod m$. Its length is $\ell$. Use $B_{e,k}(\mathcal R)$ for the number of distinct first positions at or above $b^k$ from permitted starts below $b^{k-1}$ on this label. Use $R(e,k)$ for the rank of the same map on $[0,e+Dk)$ at positive drift, as in [NaturalRanks](NaturalRanks.md).

**Theorem (hand proof candidate).** For every sufficiently large $k$ at this base, simultaneously on all labels,
$$
 \boxed{\quad
   0\le e\le k-(b+1)\log_b k-6b
    \quad\Longrightarrow\quad
       B_{e,k}(\mathcal R)\le\ell,\qquad
          \sum_{\mathcal R}B_{e,k}(\mathcal R)\le m .
       \quad}                                                       \tag{1}
$$
The same bounds hold for the natural ranks in this range and throughout [AllLinearDrifts, (3)](AllLinearDrifts.md). In [QuadraticWindows](QuadraticWindows.md) one may now use $\ell$ marks on each label, hence $m$ in total, throughout all three conclusions.

The point is the uniformity over both the drift and the exponent. [TwoExtra](TwoExtra.md) had an allowance of $\ell+\lfloor5\ell/(2b)\rfloor$ at this range of drifts. For much smaller drifts [ProgrammedExits](ProgrammedExits.md) gives a different, usually smaller allowance. Equation (1) allows several classes on a single label.

**Idea.** Put the physical carry **before** reaching the bottom of the usual list of coefficients. Paths which have already reached an early hit fit a row just above the new boundary. Paths which continue to avoid early hits for four more blocks fit the adjacent row by the passage-time law. Only at a transition between these cases can a path obstruct the test. There are few different continuations to account for, even at a height where the early hits fail to cover all paths.

## 1. A small number of continuations at an earlier cut

It suffices to treat long nonzero labels, $\ell\ge b^{3/4}$. Use the notation of [TwoSlopes](TwoSlopes.md) on the negative stable lift. In particular set
$$
 \begin{gathered}
  P=b^h,\quad Q=P/b,\quad H=Dh,\quad L=\log b,\qquad
  \epsilon=\exp(-(\log L)^{3/2}),\\
  K=\beta b/L,\qquad 1/2<\beta\le2/3,\qquad
  j_*=\lfloor0.93K\rfloor,\qquad i_*=\lfloor0.40K\rfloor .
 \end{gathered}
$$
As usual take the height $h$ sufficiently large at the given base. Read successive blocks of length $P^2$ with local drifts $P-H-C-j$, in order $j_*,j_*-1,\ldots,0$. First allow all stable entrances of the given label at $j_*$ with offsets in $[0,P+H+2b]$. Denote a path's first offset at the end of block $j$ by $x_j$. It depends only on the blocks through $j$, and is the entry for block $j-1$. Write $E_i$ for the table at coefficient $C+i$ and call the path listed at $i$ if it visits a corresponding point $-\tau P-1-w$ relative to the end of that block.

We use the following facts, with absolute constants. They hold at **every** sufficiently large height.

* The tables exist for $0\le i\le i_*$. At a listed block $i$ we have $x_i=H+O_b(\log h)$. Thus the entrance to $i-1$, when present, is acceptable in the sense of TwoSlopes. In particular the path is listed at every $i'\le i-3$.
* If the path is unlisted at $i\le i_*$, then through blocks $j_*,\ldots,i+3$ it has the one-hold behavior of TwoSlopes, (2), on a positive pre-hold segment. For each such $j$ with $j/K$ in a fixed compact subinterval of $(0,0.93)$ the entrance depth $P-1-x_{j+1}$, when present, is $O(KQ)$.

For these uses of TwoSlopes, Section 1, the upper starting index there can be increased from $0.88K$ to $0.93K$. The fresh-entry bound with the same $J'=\lfloor0.02K\rfloor$ then uses normalized parameter at most $0.95+o(1)$ and time at most $(0.93+o(1))KQ$, both strictly below the threshold in [UniformHarmonic](../comparison/UniformHarmonic.md). This is also the argument of [HarmonicRuns, Section 2](HarmonicRuns.md) with a separate right allowance. All launch and terminal estimates at $i\le i_*$ are unchanged. The offset formula is [LeadGraph, Section 3](LeadGraph.md). The depth assertion follows from (2) of HarmonicRuns at clock zero. Its proof only needs the one-hold time bound on that particular block.

Let $F_*$ count **different** $x_{i_*}$ from paths unlisted at $i_*$. We claim
$$
                             F_*\ll\epsilon\ell .                   \tag{2}
$$
Here is the verification of the earlier stopping index in [TwoExtra, Section 1](TwoExtra.md). Keep one realizing path per such offset. For $0.80K\le j\le0.89K$ both $j$ and $j-1$ are strictly above $i_*+3$. Thus $w_j=P-1-x_j$ is the entrance depth at $j-1$, and the same inversion of [SharpPassage, (2)](../comparison/SharpPassage.md) gives
$$
                     w_j/Q=2K'-2(j-1)+O(\epsilon K)                 \tag{3}
$$
with its scale $K'$. The visits $(Z_j,p_j)$ of [AdjacentVisits](AdjacentVisits.md) at index $\lfloor1.35K\rfloor$ lie before the hold. Their total number **as distinct pairs over all paths and indices** is $O(\ell)$. Indeed the depth profile and the hold-time window just used give the identical visits and at most three $p_j$ per $Z_j$ by Section 1 of that note. The grid estimate of [GridTransport, Section 4](GridTransport.md) through the bound $|\mathcal A_h|\le5R$ uses only those pre-hold visits. The rank $R$ there is $O(\ell)$ by [CoefficientSweep, (3)](CoefficientSweep.md) since $\beta>1/2$. Neither estimate uses continuation below block $i_*$.

A fixed pair restricts $\lfloor w_j/Q\rfloor$ to an interval of diameter two, again by AdjacentVisits, Section 1. By (3) it can occur at only $O(\epsilon K)$ indices. At a fixed index the pair specifies the clock and depth, hence the path through the end of block $i_*$. It can occur only once there in the chosen family. Since each path supplies $\gg K$ pairs counted with multiplicity, this proves (2).

## 2. Each continuation excludes at most seven cuts

Consider the integers
$$
                        0.03K\le j\le0.38K .
$$
At each such $j$ the proposed post-carry coefficient and drift are
$$
          A_j=C+j+D-1,\qquad d_j=P-H-A_j .
$$
We have $-0.084<C/b<-0.007$ eventually by [HalfCell](HalfCell.md) and TwoExtra, hence $0.90b<A_j<b$. As $U=1/2+o(1)$, [SuccessiveRows](SuccessiveRows.md) covers the two windows
$$
          0\le x\le\delta_b P\quad\text{or}\quad
                   P-0.40P\le x\le P+\delta_b P                     \tag{4}
$$
at rows zero and one respectively, for some fixed positive $\delta_b$. Choose it less than $1/10$ and common to all the finitely many labels and indices at this base. Each covered position at this drift meets the representative in $[0,m)$ of the row-corrected phase, within the post-carry block of width $P^2$. Indeed (3) of SuccessiveRows uses $O(\log b)(Q+1)$ steps of size $P+O_b(h)$ there, giving positions below $P^2$ for large bases.

Call $j$ obstructed by a path when $x_j$ lies outside (4). Then all three statements hold.

1. The path is unlisted at $i_*$, since $j\le i_*-3$.
2. The path is unlisted at $j$, by the listed offset formula.
3. The path is listed at $j-4$. Otherwise Section 1 applies to block $j-1=(j-4)+3$. Its entrance depth is $P-1-x_j=O(KQ)=o_b(P)$, which puts $x_j$ in the second window.

Consequently the path is listed at every $j'\le j-7$. Its obstruction indices have diameter at most six. All paths with the same $x_{i_*}$ have identical continuations below $i_*$. Thus over **every** allowed entrance together the number of obstructed indices is at most
$$
                       7F_*=O(\epsilon\ell)=o(K).                  \tag{5}
$$
This argument needs no frequency estimate in $h$. In particular there are many choices for a single carry with no obstruction, even if some paths avoid the early tables all the way to block zero.

## 3. Placing the carry

Take an unobstructed $j$ and any $1\le q\le b-1$. Use the external drift $d_j-q$ and boundary $Y=qbP^2$. The first block after the boundary has local drift $d_j$, since $s_b(qb)=q$. The preceding blocks at distances $v=1,\ldots,j_*-j+1$ in units of $P^2$ have local drifts
$$
        d_j-q+s_b(qb-v)=d_j-1+b-v=P-H-C-(j+v-1).                   \tag{6}
$$
They realize exactly the required part of the list, since $v<b$. All starts below $(q-1)bP^2+P^2$ lie well before the list. They enter its first block in the stated range with stable phases, since the entire approach takes many steps and the preceding block bounds the last jump by $P+H+2b$. The shifted label is preserved on passing to local coordinates. The whole continuation through the row meetings is below $b^2P^2$.

Consequently there are at most $\ell$ first offsets at $b^{2h+2}$ from these starts. In particular
$$
         R(d_j-1,2h+2)\le\ell,\qquad B_{d_j-q,2h+2}(\mathcal R)
                                      \le\ell\quad(2\le q<b).       \tag{7}
$$
For the natural rank at $q=1$ use $d_j-1+D(2h+2)<P^2$. This supplies (4) of AllLinearDrifts with allowance $\ell$. For $0<\ell<b^{3/4}$ the same test requirement with allowance $\ell$ follows from [TwoExtra, Section 2](TwoExtra.md), since $\lfloor5\ell/(2b)\rfloor=0$. The zero label uses [ZeroExit](ZeroExit.md) as in AllLinearDrifts. Sections 2–3 of AllLinearDrifts now give (1) and the stated power windows, using each label's test separately. Summing the periods gives $m$. The proofs in QuadraticWindows use only these two rank bounds and hence carry over with the new allowances. $\square$

## 4. Simultaneous choices for the long labels

For each large $h$ one can choose the **same** post-carry drift in (7) on every long label. More precisely, in the interval $\mathcal D_h$ of [CommonRectangle, (1)](CommonRectangle.md) at most $O(\epsilon b)$ drifts need be excluded. Indeed for
$$
                    0.04 b/L\le A+b\Lambda_*\le0.12 b/L
$$
we have $j=A-C$ in the range of Section 2 for every long label. This follows from $C=-b\Lambda_*+o(b/L)$ by CommonRectangle, Section 1 and $1/2<\beta\le2/3$. Thus $d_j=P-H-(A+D-1)$ does not depend on the label. Sum (5) using $\sum\ell\le m$. Since $\epsilon L\to0$, a proportion tending to one of this interval remains. This conclusion is about an actual row covering property at small exponent $2h+2$, even if no larger rectangle of equal ranks has been chosen.

The [integer checks](verify_early_cuts.py) test the obstruction count, the index and prefix identities and the physical block calculations. They do not certify a numerical starting base or determine infinite-time classes.
