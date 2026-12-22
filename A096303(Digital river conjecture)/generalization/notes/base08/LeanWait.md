# The nine-step wait and retention in base eight

This closes the waiting hypothesis in [LeanAscent](LeanAscent.md). The [aligned lower theorem](../../classification/lean/Classification/OctalLower.lean) now holds for both comparison cycles and both choices of coefficient in each. The [remaining conditions](../../classification/lean/Classification/OctalUpperTasks.lean) concern the first three blocks and upper estimates on the ordinary comparison.

Write $F(x)=x+s_8(x)$, $c\ge1$. Suppose $B$ has order $m\ge4$ and put $K=7m$. At an input clock $i=B-1-j$ with $0\le j<8^m$ suppose that $x\ge B$ and $s_8(x)\ge s_8(B)$. We prove that after at least one step, by clock $B+9$, the path has a value at least $B$. All intermediate values are nonnegative. This is the statement used in the moving-boundary argument.

The first deficit is at most $K-2-c-s_8(j)$. During the decreasing clock the deficit update is $r'=F(r)-c-s_8(j)$. Thus a reverse bound with floor $K$ and coefficient $-1$ controls this part. At and after clock $B$ we have
$$
 r'=F(r)-K+1-c+s_8(t),\qquad t=i-B .
$$
All ceilings below are less than $8^m$, as required by complementation.

## 1. Orders 4 through 73

An upper bound for $\max_{0\le x\le v}F(x)$ when $v<1024$ is obtained from four numbers. Use $F(v)$ and $8q+s_8(q)+14$ for $q=\max(0,\lfloor v/8\rfloor-j)$, $j=1,2,3$. In the last partial row $F$ increases by two with each step. The three earlier rows are bounded by their endpoints. Still earlier inputs satisfy $x\le v-25$ and $s_8(x)\le22$.

The following checks run a descending word of length 512, starting with the indicated ceiling. Each uses the maximum of the floor and the upper bound for $F$ plus the coefficient minus the current digit sum. The ceiling holds at every intermediate time. The end value is at most the starting value. Repeating this bound with period 512 covers all higher prefixes because $s_8(i)\ge s_8(i\bmod512)$.

| Floor | Coefficient | Ceiling | Lower endpoint of $K$ for the return |
|---:|---:|---:|---:|
| 63 | −1 | 105 | 28 |
| 126 | −1 | 226 | 70 |
| 350 | −1 | 609 | 133 |
| 511 | −1 | 674 | 357 |
| 64 | 0 | 162 | |
| 512 | 0 | 740 | |

The first four rows also test the post-boundary rule with the indicated lower endpoint and $c=1$. Each becomes negative within nine steps. The final two rows enter the unbounded induction. See [finite checks](../../classification/lean/Classification/OctalReverseCheck.lean), [periodic extension](../../classification/lean/Classification/OctalReverse.lean) and [returns](../../classification/lean/Classification/OctalMedium.lean).

## 2. All larger orders

For $K\ge518$ choose $p$ so that $8^{p-1}\le K<8^p$. Thus $p\ge4$. We use the reverse comparison definition in [LeanClock](../all_bases/common/LeanClock.md).

**Claim.** For every $p\ge10$, the floor $7p$ at coefficient zero admits the bound $8^{p-2}$.

For $10\le p\le73$ the floor-512 check suffices. Otherwise set $t=\lfloor p/8\rfloor$. Then $9\le t<p$, $4t<p-2$ and $7p\le8^t$. At floor $7t$ coefficient zero admits the bound $8^t$ by induction, or by the floor-64 check at $t=9$. One coefficient raise gives $8^{4t}$ for coefficient one. Pivot at $8^t$, whose digit sum is one. The resulting bound at coefficient zero is $8^t+8^{4t}\le8^{p-2}$. This proves the claim without searching for a logarithmic cutoff.

Now pivot at $8^p$ for coefficient $-1$ and floor $K$. Below the pivot, $s_8(x)\le7p$. The bound for the full comparison is $V=8^p+W$ with $W=162$ when $4\le p\le9$ and $W=8^{p-2}$ otherwise. In both cases
$$
 W+9(7p+8)<K,\qquad V+9(7p+8)<9K.
$$
At $p=4$ use $K\ge518$. At $5\le p\le9$ use $K\ge4096$. For $p\ge10$ the growth bound $300(p-2)+600<8^{p-2}$ suffices. In particular $V<9K<8^m$. Also $V<2\cdot8^p$, so every deficit up to $V$ has digit sum at most $7p+1$. For $0\le t\le8$, the deficit decreases by at least $K-7p-8$ per step until it becomes negative. The second strict inequality guarantees this within nine steps. See [long ceilings](../../classification/lean/Classification/OctalLong.lean) and [the return argument](../../classification/lean/Classification/OctalLower.lean).

## 3. What upper estimates suffice

Put $P=8^h$, $I=P-8192$. It is enough that every legitimate nonnegative path from an eligible start to any clock $j\le I$, with last value $y$, satisfy
$$
 y<P,\qquad y\ge I\Longrightarrow j+4096\ge I,\qquad j=I\Longrightarrow y<I .
$$
These are upper estimates on existing paths. There is no assumption that such a path extends to clock $I$.

The lower theorem gives some hit of $I$ by time $I$. It occurs in the last 4096 clocks by the second estimate. In this interval the reverse bound with floor 63 and ceiling 105 controls any deficit below $I$. Indeed a new entry from above has deficit at most 29, since $s_8(y)\ge7h-29$ for $I\le y<P$ and the clock cost is at most $7h$. The unbroken part below $I$ follows the reverse rule by complementation. The bound also keeps every update nonnegative. Thus the path extends to $I$ with a value in $[I-106,I-1]$, using the third estimate. This is precisely the interval needed by [the terminal verification](LeanWindow.md).

The [retention proof](../../classification/lean/Classification/OctalRetention.lean) and [reduction](../../classification/lean/Classification/OctalUpperTasks.lean) are formalized. The displayed upper estimates and the earlier three-block transfers remain to be proved in Lean.

### Numerical lead for the upper estimate

The [upper-bound pilot](verify_octal_upper_pilot.py) recomputes the full residue-wise maxima up to 8191. At every tested $x$ the maximum of $F(y)$ over $0\le y\le x$ with $y\equiv x\pmod7$ occurs either at $x$ or at the largest such $y$ below the start of the current 512-block, if it exists. At coefficient $a-1$ with floor 140, across both cycles the six 4096-step tests have peak at most 1105 and final height at most 118. At coefficient $a$ with floor 120, the corresponding maxima are 5201 and 4087. [LeanUpper](LeanUpper.md) now proves the two-candidate formula and certifies sufficient peak and endpoint bounds in Lean.
