# Finite clock budgets for two base-six phases

Write $s=s_6$. The [upper paths](../../classification/lean/Classification/Six/Track.lean) are sequences of nonnegative integers indexed by consecutive clocks. We require
$$
 x_{i+1}+s(i)+d\le x_i+s(x_i)+c,\qquad
 q_i=i+1+d-x_i-c\bmod 5,\qquad q_{i+1}=2q_i\bmod5 .
$$
Label $a$ means $q_i\in\{\pm a\}$ for even $i$ and $q_i\in\{\pm(3-a)\}$ for odd $i$. In [the first-passage note](LeanSixLaunch.md), $q_i=-2^i p$ when $d=0$. This sign convention has no effect on a label.

## Statements checked in Lean

For $d=0$, label 2 and an arbitrary starting clock, we have the following strict bounds. The time column refers to the output clock.

| Coefficient | Height at entry | Output clock at most | Conclusion |
|---|---|---|---|
| $4$ | $x<6^{k+1}$, $k\ge4$ | $19\cdot6^{k+1}$ | $y<6^{k+4}$ |
| $2,3$ | $x<6^{h-6}$, $h\ge10$ | $6^{h-1}+2\cdot6^{h-6}$ | $y<6^h$ |

The [first row](../../classification/lean/Classification/Six/Cell/Delay.lean) with $k=r-3$ proves [Fast.delay](../../classification/lean/Classification/Six/Fast/Word.lean) since $5r+13<6^{r-2}$ for $r\ge19$.
The [second row](../../classification/lean/Classification/Six/Cell/Window.lean) covers case I of [SixWindows](SixWindows.md) for the indicated entries. It also gives part of the coefficient-three exclusion for label 2. It does not reach $7P/36+6^{-7}P$, and case II uses a [separate proof for exact phase-one paths](LeanSixOne.md).

## A certificate for the cost of crossing one cell

Use $D=5^5$, $S=\sum_{v=0}^5 4^v5^{5-v}$ and $w_h(t)=4^{s(t)}5^{5h-s(t)}$ on $0\le t<6^h$.
Write $B=1296$. A cell $[BA,B(A+1))$ is good if
$$
 z+s(z)\le BA+s(A)+40\quad(0\le z<BA).
$$
At clock $i=36J+u$, put $b=35+c+s(A)-s(J)$ and $k=b+s(35-u)$. The local increment apart from the current digit sum is $k-45$. The local height on entry satisfies $x+5\le k$.

At a boundary between blocks of 36 clocks, group the 1296 local heights into 162 bins of width eight. Within each block use the envelope
$$
 E(t)=\max_{0\le z\le t,\ z\equiv t\bmod5}(z+s(z)).
$$
It is increasing in the weak sense along each residue class and has residue $2t$. Thus a single run from the largest eligible height dominates all paths with that residue, even if they take smaller steps. For $n$ steps left, the current height must satisfy
$$
 x+b+q+4(36-n)+4\equiv0\pmod5.
$$
Here $q\in\{2,3\}$ for even $n$ and $q\in\{1,4\}$ for odd $n$. Round down accordingly at the beginning of the run.

For $0\le b<69$ use $H(k)=\lfloor5000(4/5)^{49-k}\rfloor$.
Charge $H(k)$ on entry and exit, and $2H(k)$ per interior step. A run takes the next height $E(x)+k-45$ or stops if this is negative. The [packed tables](../../classification/lean/Classification/Six/Cell/Data.lean) specify the envelope, rates and a nondecreasing credit for the bins. The [kernel checks](../../classification/lean/Classification/Six/Cell/Certified.lean) certify two inequalities.

* From a partial entry, the credit needed at the next boundary is covered by the charges so far.
* From the top of the last bin of a given credit, that credit plus the charges covers the next boundary. For either type of run, an exit requires at least 407000 including the exit charge.

The [comparison proof](../../classification/lean/Classification/Six/Cell/Account.lean) propagates both inequalities to every input in the bins. When $b<0$ a step inside the cell cannot increase height, and a fresh entry is at most four. When $b\ge69$ the first half-charge already suffices. The [reconstruction script](verify_six_cells.py) obtains 407211 before capping the exit credit at 407000. The Lean proof uses only the certified lower bound.

## Summing the charges

In units of $5^{4-c}w_h(A)$ a half-charge costs at most $5000\cdot4^{4-c}w_h(i)$ in absolute terms. This follows by substituting $k=45+c+s(A)-s(i)$ in the [rate inequality](../../classification/lean/Classification/Six/Cell/Rate.lean).
A step has at most two incident cells. A cell jumped over in one step is charged separately. For each such good cell, with $\ell$ further complete cells between it and the output, the digit sum gap satisfies $s(A)-s(i)\ge192+10\ell$. The resulting geometric bound on all skipped charges is $4\cdot4^{4-c}w_h(i)$.

Let $G_h(M,N)$ be the sum of $w_h$ over good indices in $[M,N)$ and $W_h(i,j)$ the sum over all indices in $[i,j)$. For a path from below $BM$ to at least $BN$, the [passage theorem](../../classification/lean/Classification/Six/Cell/Passage.lean) gives
$$
 407000\cdot5^{4-c}G_h(M,N)\le10004\cdot4^{4-c}W_h(i,j).
$$
It handles returns below previously visited cells by keeping cumulative charges separately for each cell.

For $k\ge4$ the [weight lemma](../../classification/lean/Classification/Six/Cell/Weight.lean) gives
$$
 1000 G_{4+k}(0,6^k)\ge994 D^4 S^k .
$$
At four digits every cell is good. On prepending one digit at depth $k$, goodness persists for indices at least $k-4$. The lost weight per copy before multiplying by its digit factor is bounded by $D^k(k-4)$. The margin $D^k(2k-7)$ absorbs these losses because $3D\le S$.

For the first row take $h=4+k$, $N=6^k$ and $M=6^{k-3}$. The initial segment costs at most $D^7 S^{k-3}$ in discarded weight. The available clock weight is at most $W_4(0,114)S^k$. Substitution contradicts the [strict budget inequality](../../classification/lean/Classification/Six/Cell/Budget.lean).
For the second row put $h=10+n$, $N=6^{6+n}$ and $M=6^n$. The discarded weight is at most $D^{10}S^n$. The first sixth and the following two short words together have weight at most $(D S^5+2D^6)S^{4+n}$. The two resulting integer comparisons are checked in the proof of the second row.

## A consequence at coefficients one and two

Moving each clock forward one and increasing $c$ by one preserves $q_i$. Since $s(i+1)\le s(i)+1$, [this shift](../../classification/lean/Classification/Six/Unit/Shift.lean) sends label 1 at coefficient one to label 2 at coefficient two. The second row has sufficient slack for the extra clock.

For $a=c\in\{1,2\}$ and $r\ge30$, start with $d=0$ and $x\le25r+100$. The [block argument](../../classification/lean/Classification/Six/Unit/Word.lean) delays the hit of $6^r$ until after clock $6^{r-1}+6^{r-6}$. All remaining six-digit clock prefixes have sum at least two, so the excess over $6^r$ has coefficient at most $a-1$. The subcritical bounds keep the peak below $2\cdot6^r$ and the endpoint at most $6^r+5r+8$.

For $h\ge38$, concatenate blocks with $r=h-8$, moving the spatial origin by $6^r$ at each block. For $d>0$ translate heights down by $d\bmod5$. If the final height permits the translation, every previous height also permits it. Indeed the only candidate for an upward crossing of the translation threshold at coefficient two has phase zero. Consequently [Unit.speed](../../classification/lean/Classification/Six/Unit/Speed.lean) gives
$$
 x\le20h,\quad j\le6^h\quad\Longrightarrow\quad y\le j+2\cdot6^{h-8}+4 .
$$
This explicit finite-horizon estimate suffices to exclude a hit of $P=6^h$ through $4Q=4P/6$ on the branch starting from 11. The error here is a fixed fraction of $P$. The sharper logarithmic error in the hand argument is a separate claim.
