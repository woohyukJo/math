# Compressing an interval with translations that repeat at multiples of the base

Fix $b\ge4$, write $s=s_b$, $F(x)=x+s(x)$, $D=b-1$, and let $m$ be the odd part of $D$. We require
$$
                T_j\in D\mathbb Z,\qquad T_{bj}=T_j .               \tag{1}
$$
This is the exact restriction for prescribing $s(jZ)-v$ on a finite list with $D\mid Z,v$, by [MultipleSums](MultipleSums.md) and [PhaseBridge, Section 2](PhaseBridge.md).

**Theorem.** Put $N=b^p$. For all sufficiently large $p$ there are integers $R_p$ and translations satisfying (1) through $N$ such that
$$
            r_{j-1}=F(r_j)+T_j,\qquad j=N,N-1,\ldots,1              \tag{2}
$$
works on the interval
$$
                          R_p\le r_N\le R_p+\delta N                 \tag{3}
$$
with fixed $\delta>0$. Every input to (2) is nonnegative. Put $K=m+2$. Choose one representative per doubling cycle modulo $m$, including the zero cycle. Fix a sufficiently large $p_0$, $N_0=b^{p_0}$ and any $d\in[N_0^5,2N_0^5]$ with $d\equiv1\bmod D$. Let $k$ be the least positive integer such that $2^k r_{N_0}$ is the chosen representative of the cycle of $r_{N_0}$ modulo $m$. Then $1\le k\le m$ and
$$
            r_0=-(K-k)d+O_b(N_0\log d),\qquad
                        r_0\equiv 2^N r_N\bmod m .                  \tag{4}
$$
The error here is uniform in $p_0$. One can allow bounded nonnegative additions on a fixed number of the **first** updates, for sufficiently large $p$, using the actual $r_{N_0}$ in the phase rule and propagating residues with the additions.

Fix the initial construction, allowing constants below to depend on it in asymptotic estimates as $p\to\infty$. All translations can be realized as
$$
              T_j=s(jZ)-v,\qquad Z,v>0,\quad D\mid Z,v,\qquad
                 \log_b Z+v=O_b(Np^{42}) .                         \tag{5}
$$
The maximum input is $O_b(Np^{40})$. This length estimate is used for [placing consecutive heights](ThickBridges.md). The final drift is fixed while the interval of initial data grows without bound.

## 1. A fixed final segment

Take $\delta=10^{-7}$ and $p_0$ sufficiently large. Put $E=D\lfloor Kd/D\rfloor$ and $R_{p_0}=2E$. Construct the translations through $N_0$ for the entire interval starting at $2E$ in (3). Use $T_{b^a}=-E$ for $0\le a\le p_0$, $T_{N_0-1}=-E$ and $T_{N_0/b+1}=(p_0-1)E$. Except for the pairs below, use zero elsewhere. After the first two steps every value is between zero and $\delta N_0+O_b(\log d)$.

Reserve disjoint consecutive pairs $j,j-1$ in $[0.8N_0,0.9N_0]$ with neither index divisible by $b$, one per possible initial integer. This is possible since $b\ge4$. They have no multiples by higher powers of $b$ in this segment. As in [PhaseBridge, (6)](PhaseBridge.md), take one group at each pair. Among the still unassigned members take $a=\min F(r_j)$. The minimizers have the same $k$ because their residues double at every step and $m$ is odd. For this $k$ use
$$
    C=\gamma b^{\lfloor kd/D\rfloor},\qquad 1\le\gamma\le D,\quad
    \gamma\equiv a+1\bmod D,\qquad T_j=C-1-a,\quad T_{j-1}=\gamma-C .
$$
The minimizers leave the pair at $kd+O_b(1)$. Every other member, including those already assigned, goes through $C+z$ with $z=F(r_j)-1-a\ge0$ and then to $F(z)+2\gamma$.

Here are bounds that justify the construction for a growing number of pairs. Before the positive payment at $N_0/b+1$ all values outside the intermediate carry steps are $O_b(d)$. Indeed one may discard the subtractions on nonminimizers in an upper bound, each digit sum off the intermediate carries is $O_b(\log d)$ up to a provisional bound $2(K+1)d$, and $N_0\log d=o(d)$. In particular the low parts of the intermediate values fit below $b^{\lfloor kd/D\rfloor}$. The **sum** of successive minima $a$ is $O_b(N_0\log d)$. Follow a last assigned member. All earlier subtractions are paid for by its initial value after two steps and the $O_b(\log d)$ gains per index. Include its last digit sum to bound the sum through its own assignment. Thus assigned members retain $kd+O_b(N_0\log d)$ and stay positive. Unneeded pairs use zero. The positive payment covers the next $p_0-1$ subtractions at powers of $b$, with intermediate digit sums $O_b(\log d)$. The subtraction at one gives (4).

Mark every nonzero index in the initial segment. Apart from at most four indices in $(N_0/b,N_0]$, all marks there belong to the chosen pairs. The large translations of these pairs have absolute values
$$
                 \gamma b^\lambda-a',\qquad
                          0\le a'\ll_b N_0\log d .                  \tag{6}
$$

## 2. Extending by one digit

Inductively let $p>p_0$, $N=b^p$, $M=N/b$ and put
$$
 \begin{split}
 t_p&=\lceil\log_b(p+2)\rceil,\quad
 k_p=p+40t_p+40p_0,\quad A_p=p+20t_p+20p_0,\\
 B_p&=b^{k_p},\qquad R_p=B_p+E .
 \end{split}                                                        \tag{7}
$$
We send (3) to $[R_{p-1},R_{p-1}+\delta M]$ at index $M$.

The first index $N$ has translation $-E$, forced by (1). It leaves $r_{N-1}-B_p$ between zero and $\delta N+O_b(p)$ since $E=O_b(N_0^5)$. Keep this index marked. The last index $M+1$ is free. Mark it and use the multiple of $D$ nearest to
$$
                        R_{p-1}+\delta M/2-B_p .                    \tag{8}
$$
At all other multiples of $b$ in $(M,N)$ copy the earlier translation by (1).

* If a copied index is marked, mark both the copy and one adjacent index. For a negative copy use its preceding step in the decreasing list, and for a positive copy use its following step. At this free index use the opposite translation. The pairs are disjoint and avoid both ends already fixed since $b\ge4$. They act in decreasing order by
$$
                       r\longmapsto F(F(r)+|T|)-|T| .                \tag{9}
$$
  This order keeps the intermediate value nonnegative.
* At every remaining free index use $-DA_p$. An unmarked forced index has translation zero or $-DA_i$ for some $p_0<i<p$.

Group the middle list $N-1,\ldots,M+2$ into these pairs and single steps. At group boundaries write $w=r-B_p$. We claim
$$
                 -DA_p\ \le w\le Np^2 .                            \tag{10}
$$
For the lower bound, (9) only increases the value. On a single step a nonnegative $w$ loses at most $DA_p$. When $-DA_p\le w<0$,
$$
                 s(B_p+w)=Dk_p-s(-1-w)\ge DA_p
$$
for large $p_0$ by (7). Thus there is no further loss.

Work up to a first failure of the upper bound. Each single step gains at most $D(k_p+2)$, and a pair in (9) gains at most $2D(k_p+5)$. Indeed the absolute values copied from (8) at smaller orders are at most $B_p$ for large $p_0$, as are all original payments except possibly (6). In that case $F(r)>a'$ since $r\ge B_p-DA_p$. Hence
$$
                   s(F(r)+|T|)\le\gamma+s(F(r)-a')\le D(k_p+4).
$$
This applies also when such a shift is copied with its sign reversed. The total possible increase is $O_b(Np)$, strictly below the allowance in (10). A fixed number of bounded nonnegative additions at the beginning makes no difference to the estimates. In (9) allow one addition inside the digit sum and count both additions in the total gain. We take the outermost $p$ sufficiently large after fixing these bounds. All intermediate values are nonnegative.

## 3. Why the interval contracts

We prove that at $M+1$ we have $|w|\le O_b(p^2)$, with a constant independent of $p_0$. This is less than $\delta M/4$ at every extension once $p_0$ is large. On a single step starting at $w\ge0$,
$$
                      s(B_p+w)=1+s(w)\le D(p+2t_p+3)                \tag{11}
$$
by (10). Count the indices which do not make a sufficiently large subtraction.

Consider a suffix of length $Y$ of the middle list. Each marked index copied up by $a$ stages has at most $2^a$ descendants. If the original index was $b^{i-1}+u$ with $u\ge1$ in stage $i=p-a$, their distances from $M$ differ from $u b^a$ by at most $(b^a-1)/(b-1)$, by the offsets $0,\pm1$ at every copy. This includes every descendant that actually occurs.

The two ends marked at a stage and the bounded number of initial marks outside the chosen pairs therefore contribute $O_b(\sqrt{Y+2})$ indices in total. Indeed only $b^a\le 2(Y+2)$ can occur and $2\le\sqrt b$. The chosen pairs of Section 1 contribute at most
$$
                       10\delta(2/b)^{p-p_0}(Y+2)                  \tag{12}
$$
indices for large $p_0$. There were at most $2(\delta N_0+1)$ such indices, and any descendant has distance at least $N/3$ from $M$. Use these estimates on suffixes of whole groups, charging at most $2D(k_p+5)$ per marked index.

First take $p_0<p\le2p_0$. Every fresh free single step beginning at $w\ge0$ decreases $w$ by at least $19Dp_0$ by (11). There are at most $Y/b+1$ forced indices in the suffix. After allowing for the marked indices the sum of increments on any such suffix starting every group at $w\ge0$ is at most
$$
                        -Dp_0Y+O_b(p_0\sqrt{Y+2}).                  \tag{13}
$$
Indeed each other unmarked step gains at most $3Dp_0$, and $2(k_p+5)\le100p_0$ for large $p_0$. The factor $10\delta$ in (12) suffices here.

For $p>2p_0$ every unmarked single step originating at stage $i\ge p-5t_p$ decreases $w$ by at least $8Dt_p$ when $w\ge0$. Here $t_i\ge t_p-1$ for large $p_0$. The remaining unmarked indices are divisible by $b^{5t_p}$ because their translations have been copied at least that many times. Their number in a suffix is at most $Y/p^5+1$. The factor $(2/b)^{p-p_0}$ in (12) is exponentially small in $p$. Thus the sum of the same increments is at most
$$
                        -Dt_pY+O_b(p\sqrt{Y+2}).                    \tag{14}
$$
Fixed initial additions cost only a bounded endpoint error on the outermost stage.

If every group starts at $w\ge0$, apply (13) or (14) to the full middle list. This pays for the incoming $\delta N+O_b(p)$ and gives a negative upper bound at the end. Otherwise start the suffix immediately after the last group beginning at $w<0$, whose output is at most $O_b(p)$ above $B_p$. The maximum of the right sides of (13) and (14) is $O_b(p^2)$ by completing the square in $\sqrt{Y+2}$. The lower bound in (10) proves the claim. The step at (8) adds only $O_b(p)$ from the digit sum and $O_b(1)$ from rounding beyond the specified translation. This gives the required entry to stage $p-1$, completing the induction.

## 4. Length of the digit construction

Let $M_i'$ be the sum of the absolute translations in $(b^{i-1},b^i]$. For $i>p_0$ the marked copies with their compensations cost at most $2M_{i-1}'$ in total. All unmarked costs are $O_b(i b^i)$, and the new ends cost $O_b(b^i i^{40})$ by (7). Thus $M_i'=O_b(b^i i^{40})$ since $b>2$, allowing a fixed initial contribution. The bound on actual inputs follows from (10), the intermediate values in (9) and the fixed final segment.

For the implementation through $N$, write $i^\circ=i/b^{\nu_b(i)}$. The integer column for $j$ in [MultipleSums, (1)](MultipleSums.md) has value one in the coordinates $i^\circ=jw$ with $(w,b)=1$ and zero elsewhere, after dividing by $D$. The coefficient of this column is
$$
            \sum_{\substack{w\mid j\\(w,b)=1}}\mu(w)T_{j/w}/D ,
                       \qquad b\nmid j ,
$$
where $\mu$ is the Möbius function. Substitution verifies the formula by $\sum_{d\mid l}\mu(d)=\mathbf1_{l=1}$. The sum of the absolute coefficients is at most
$$
             \frac{N}{D}\sum_{j\le N}\frac{|T_j|}{j}
                       =O_b(Np^{41}).
$$
Each signed difference costs $O_b(p)$ digits including padding and a baseline of $O_b(p)$ by the complementary slots of [PhaseBridge, Section 2](PhaseBridge.md). The result gives $Z,v$ divisible by $D$ and proves (5). $\square$

The [integer checks](verify_thick_bridges.py) test forced translations, contraction at carries and the column inversion, separately from the physical placement.
