# Controlling signed sums on intervals of multipliers

Let $b\ge4$ be fixed, $D=b-1$, $s=s_b$ and $\nu(j)=\max\{r:b^r\mid j\}$ for $j\ge1$. In this note
$$
 p=b^k,\quad w=b^{\lfloor k/20\rfloor},\quad f=b^{\lfloor9k/10\rfloor},
                 \qquad p/k^{310}\le a\le p/k^{290},\quad w\mid a .
$$
Take $k$ sufficiently large. All intervals of indices are half-open and use integer points. The notation $k^{O(1)}$ allows fixed constants, including dependence on $b$. This is preparation for [PowerPlacements](PowerPlacements.md).

We implement a signed function on $1\le j<p$ as $s(jU)-s(jV)$, counting the digits of $U,V$. Adding signed functions costs the sum of their padded lengths. Indeed we can concatenate the individual positive and negative fields separately, leaving enough places for multiplication through $p$. There is no restriction on $j$ when computing the digit sum of the resulting integer, but these particular identities are required only below $p$.

## 1. A translation on one interval and all its integer multiples

For integers $d\ge a$, $l>0$ with $d+l\le 2p$, $pl<d^2/2$, there is a signed function $H_{d,l}$ of cost $O_b(k)$, including padding, given by
$$
 H_{d,l}(j)=
 \begin{cases}
  D(\nu(j+r)-\nu(r)),&rd\le j<r(d+l)\quad(r\ge1),\\
  0,&\text{otherwise}.
 \end{cases}                                                       \tag{1}
$$
The displayed intervals are disjoint up to $p$. For a power $B>10p^2$ take $u=\lceil B/d\rceil$, $v=\lceil B/(d+l)\rceil$. The quotients of $ju,jv$ by $B$ are $\lfloor j/d\rfloor,\lfloor j/(d+l)\rfloor$ since the rounding adds less than $p/B$ in the quotient and the nonzero distances to the next integer are at least $1/(2p)$. Use
$$
              s(ju)-s(jv)-s(j(u+B))+s(j(v+B)).
$$
The lower fields cancel. The two quotients differ by one precisely on the listed intervals, where they equal $r,r-1$. The difference between the digit increments ending at $r$ and $j+r$ proves (1). Take the least such power $B$ for the length assertion.

On any subinterval of length $m$ inside the $r$th interval we have
$$
                 \sum H_{d,l}(j)=m h_r+O_b(k),\qquad
                       h_r=1-D\nu(r).                              \tag{2}
$$
Indeed $D\nu(t)=1+s(t-1)-s(t)$, so the error is a difference of endpoint digit sums. In particular $h_1=1$. Every index used here may be multiplied by a power of $b$ without violating the necessary equality of the corresponding digit sums. The other copies in (1) are part of the construction.

## 2. A large prescribed change and its later copies

For $|\lambda|\le p^{7/4} k^{O(1)}$ we can realize a signed function $V_\lambda$ of length at most $p^{17/20}k^{O(1)}$, zero outside
$$
                  I_q=[qa,q(a+f))\cap[1,p),\qquad q\ge1,
$$
such that
$$
 \begin{split}
     \sum_{I_1} V_\lambda &=\lambda+O(f)+O(p^{17/20}k^{O(1)}),\\
     \sum_{I_q} V_\lambda &>0\qquad
                   (q\ge2,\ I_q\text{ of full length }qf).
 \end{split}                                                       \tag{3}
$$
On any subinterval of the first interval the sum differs from its length times the nearest integer to $\lambda/f$ by $O(p^{17/20}k^{O(1)})$. On any subinterval of a later copy it differs from its length by the same error.

Use the integer coefficients
$$
       c_1=\operatorname{round}(\lambda/f),\qquad
       c_q=1-\sum_{\substack{r\mid q\\r>1}} h_r c_{q/r}\quad(q>1).
$$
Take $V_\lambda=\sum_{q a<p} c_q H_{qa,qf}$. These functions satisfy the size condition of Section 1 since $a^2/(pf)\to\infty$. At $I_q$ the mean terms in (2) add to $\sum_{r\mid q} h_r c_{q/r}$, which is $c_1$ for $q=1$ and one otherwise. Choose a fixed $s_0$ so that $\sum_{r\ge2}|h_r|r^{-s_0}\le1/2$. Induction gives $|c_q|\le 2(1+|c_1|)q^{s_0}$. There are only $k^{O(1)}$ indices, so both the digit length and the errors in the subinterval sums are at most $p^{17/20}k^{O(1)}$. This is $o(f)$, proving (3), even for negative $\lambda$. Signs in the implementation exchange the two fields. At the very top interval $[p-f,p)$ the same effect with no copies is available simply by multiplying $H_{p-f,f}$ by $c_1$.

## 3. Correcting many shorter intervals

Partition $[a,p)$ into cells $C_i=[i,i+w)$ with $w\mid i$. Use a given signed function $E$ on this range with
$$
 \sum_{a\le j<p}|E(j)|\le p k^{O(1)},\qquad
                 \max_i\sum_{j\in C_i}|E(j)|=o(p) .                \tag{4}
$$
Mark all cells on which the sum of $|E|$ exceeds $p^{1/4}$. We may mark further cells of total length at most $p^{9/10}k^{O(1)}$. Propagate a mark at $C_i$ to all cells in $[ri,r(i+w))\cap[a,p)$ for $r\ge2$. These are unions of whole cells. This operation is transitive, since a subinterval, on dilation by an integer, stays inside the dilated containing interval. The total marked length is at most $p^{9/10}k^{O(1)}$. Indeed the original marks in (4) have length at most $w p^{3/4}k^{O(1)}$, and the total dilation factor costs at most $\sum_{r\le p/a}r=k^{O(1)}$.

Let $t_i$ be a real target per index on $C_i$, with $|t_i|=O_b(k)$. There is a correction $V=\sum_i z_i H_{i,w}$ with integer coefficients, of length at most $p^{19/20} k^{O(1)}$, having the following properties for $F_0=E+V$.

* On any union of consecutive whole cells the sum of $F_0$ differs from $\sum_i w t_i$ there by $O_b(w)$.
* Inside any one cell the absolute value of the sum on every subinterval is $o(p)$. In an unmarked cell it is at most $p^{1/3}$.
* More precisely, in any cell the bound is
$$
          O_b\left(wk+\sum_{C_i}|E|+k\sum_{l\ {\rm acting\ on}\ C_i}|z_l|\right),
                                                                    \tag{5}
$$
where acting means that some interval of (1) for $H_{l,w}$ contains this cell.

Process the cells from the smallest index up. The diagonal coefficient of $z_i$ in the sum on its own cell is $w+O_b(k)>w/2$ by (2), and its function vanishes at all lower indices. Choose $z_i$ by nearest integer rounding to make the accumulated discrepancy through this cell at most $w$. Subtraction gives the first assertion. On any subinterval the contribution of a given acting column differs from the proportional share of its whole-cell sum by at most $O_b(k)$ times the absolute coefficient, by (2). Each earlier column acts either throughout this cell or nowhere on it, by alignment at multiples of $w$. Including the error from $E$ proves (5).

For the length bound we give details on the cumulative cost of all the extra copies. Let $H_r^*=C_b(1+\log_b r)$, with $C_b$ sufficiently large. By (2) and the rounding rule,
$$
 |z_i|\le L_i+\sum_{\substack{r\ge2,\ l\\ C_i\subset [rl,r(l+w))}}
                         H_r^* |z_l|,\qquad
 L_i=C_b\left(1+k+w^{-1}\sum_{C_i}|E|\right).                      \tag{6}
$$
Choose $s_1$ with $\sum_{r\ge2} r^{1-s_1}H_r^*\le1/2$. For each $r,l$ at most $r$ cells are affected and $i\ge rl$. Multiply (6) by $(a/i)^{s_1}$ and sum. Absorbing the last term gives
$$
        \sum_i |z_i|\le 2(p/a)^{s_1}\sum_i L_i
                      \le p^{19/20} k^{O(1)} .                      \tag{7}
$$
Thus the full length has the stated bound, and (5) is $o(p)$ everywhere. For unmarked cells all the acting columns, including all their predecessors, are unmarked. For each $r$ there is at most one $l$ at a given $i$. Induction in (6), or taking the maximum of $(a/i)^{s_1}|z_i|$ there, yields $|z_i|\le p^{1/4}k^{O(1)}$ on unmarked cells. Equation (5) gives the sharper bound.

We shall also use the following case of (5). When $a\le i<2a-w$ there is no earlier acting column. Consequently the subinterval bound there is $O_b(wk+\sum_{C_i}|E|)$ by (6). The choice of growing order for this calculation matters even though the eventual orbit reads the translations in decreasing order. $\square$

The [integer checks](verify_mean_windows.py) test the functions on every index of short examples, including overlaps of different copies, the sums on partial cells and the cumulative rounding rule. The proofs of the unbounded estimates above do not use the examples.
