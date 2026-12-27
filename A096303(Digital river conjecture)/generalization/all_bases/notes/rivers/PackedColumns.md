# Short digit strings for many prescribed columns

Fix $b\ge4$, $D=b-1$, $s=s_b$. Write $j^\circ=j/b^{\nu_b(j)}$ where $\nu_b$ counts trailing zero digits. For $b\nmid i$ let
$$
              f_i(j)=D\,\mathbf1_{j^\circ=iw,\ (w,b)=1}.
$$
These are the columns of [MultipleSums](MultipleSums.md). Put
$$
           M=b^u,\qquad h=u^2,\qquad G=u^{120}
$$
for an integer $u$ tending to infinity at this fixed base. Fix a constant $C$ and assume the integer coefficients satisfy
$$
    \sum_{i\le M}|c_i|\le C M u^{41},\qquad
    \sum_{i\le M}|c_i|/i\le C u^{42},\qquad c_i=0\ \text{if }b\mid i. \tag{1}
$$

**Theorem.** There are nonnegative integers $P,Q$ of digit length $O_b(Mu^{161})$ such that $E(j)=s(jP)-s(jQ)$ has the following properties. Constants may also depend on $C$.
$$
 \begin{split}
 E(j)&=\sum_{i\le M} c_i f_i(j)
                                 &&(1\le j\le b^{G-20h}),\\
 \frac1Y\left|\sum_{j=1}^Y E(j)\right|
       &\ll_b u^{42}+1+\log_b Y+
          \frac{M}{u^{70}}\,
            \mathbf1_{\{b^{G-20h}<Y<b^{2G+20h}\}}
                                 &&(Y\ge1).                         \tag{2}
 \end{split}
$$
The second assertion takes the absolute value **after summation**. There is no upper cutoff on the multipliers in this assertion. The length bound is paid only once even if the second estimate is needed at much larger $Y$. This is used in [LongPlacements](LongPlacements.md).

The construction packs one signed column per copy of a coefficient. At small multipliers the high part of a product sees the prescribed change of a quotient by one. At larger multipliers we make most of the individual digits have almost uniform averages. The transition between the two estimates is placed at different sizes for different copies.

## 1. An elementary digit estimate

The digit at position $r-1$ in $jP$ is $\lfloor b\{j\theta\}\rfloor$ where $\theta=\{P/b^r\}$ and braces denote fractional part. Write $\|\cdot\|$ for distance to an integer. Suppose the base-$b$ fractional digits of a random $\theta$ contain a block of $h$ uniform digits immediately after $d$ digits, conditionally on those $d$ digits. The remaining less significant digits are arbitrary and may depend on the block. If $d\le g+3h$ and $1\le k\le M^{12}$, then
$$
             \Pr\big(\|k\theta\|\le b^{-g-6h}\big)
                      \ll (1+M^{12})b^{-h}.                        \tag{3}
$$
Indeed in the interval of length $b^{-d}$ given by the first digits there are at most $k+2$ candidate intervals of length $2b^{-g-6h}/k$. Each meets at most three of the possible next grid cells of length $b^{-d-h}$. Count all their cells even if the remaining digits are chosen unfavorably.

Outside the union of these exceptional sets over $k$, for **every** $Y\ge b^{g+20h}$ the mean of the digit over $1\le j\le Y$ is
$$
                             D/2+O_b(M^{-12}).                       \tag{4}
$$
To verify this, two of the $M^{12}+1$ fractional parts from zero through multiplier $M^{12}$ are within $1/M^{12}$, by partition into $M^{12}$ intervals. Use the difference $1\le q\le M^{12}$ and put $\gamma=\|q\theta\|$. Then $b^{-g-6h}<\gamma\le M^{-12}$. In each residue class modulo $q$ the points advance by $\gamma$ or $-\gamma$ around the circle. Their relative frequencies in a fixed interval differ from its length by $O(\gamma+q/(\gamma Y))$, by counting complete turns with at most two endpoint errors per turn, and the incomplete turns. This is $O(M^{-12})$. Apply it to the $b$ digit intervals to get (4). In particular no union over $Y$ is necessary.

## 2. The two words

Expand the coefficients as signed copies of columns. Distribute the copies as evenly as possible among the integer values
$$
                              G\le g\le2G .
$$
Each value is used at most $1+C M u^{41}/G$ times. For one copy let $i=kt$ with $(k,b)=1$ and $t=\prod_{l\mid b} l^{e_l}$, using only prime $l$ in the product. Put $a_l=v_l(b)$ and $K=2+\max_l\lfloor e_l/a_l\rfloor$. In particular $K=O_b(u)<h-1$ for large $u$. Use
$$
              R=100G,\qquad B=b^R,\qquad S=B/b^g .
$$
For every subset $A$ of the prime divisors of $b$ choose one class of $L_A$ modulo $b^{K+1}$ satisfying
$$
                v_l(1+kL_A)=K a_l-e_l-\mathbf1_{l\in A}.           \tag{5}
$$
The choice exists by the congruences of MultipleSums, Section 1. Choose the rest of this $R$-digit word uniformly. Choose two more integers
$$
        V_\pm=S(\lfloor b^g/k\rfloor\pm 2)+U_\pm,\qquad
                     0\le U_\pm<S
$$
with independent uniform $U_\pm$. These integers are on opposite sides of $B/k$, at distances between $S$ and $3S$. For $k=1$ the word $V_+$ contributes one extra unit to the next field.

Choose a uniform $R$-digit word $F$, used at the bottom of **every** block in both numbers. The choices for the $L_A$, the $U_\pm$ and $F$ are independent except for the indicated use of the same words. Each copy uses one block per subset $A$, each block with $3R$ digits. In the two numbers place, in the same order,
$$
       F+B V_+ + B^2 L_A,\qquad F+B V_- + B^2 L_A                  \tag{6}
$$
with the two expressions exchanged as needed. For a positive column use $V_+$ in $P$ and $V_-$ in $Q$ if $|A|$ is odd and reverse them if $|A|$ is even. For a negative copy reverse all choices. Concatenate all blocks without additional spacing. If the extra unit would overflow the high field, discard the choice. This costs probability at most $b^{-R+K+1}$ per block. The length is $O_b(Mu^{41}G)$ as required. With no copies use $P=Q=0$.

## 3. Simultaneously good choices

We require the following condition on the common word:
$$
              (jF\bmod B)<B-b^{10G}\qquad(1\le j\le b^{10G}).       \tag{7}
$$
Its failure probability is $O(b^{20G}/B)$. At each $j$ the multiples of $\gcd(j,B)$ are uniform, and $\gcd(j,B)\le b^{10G}$.

We also impose the nonexceptional conditions in Section 1 on individual digit positions in the two words. We describe exactly where to find their blocks of $h$ uniform digits in $\theta$. Here the first digit of $\theta$ is the digit at the position being tested, and one reads **downwards** in significance.

* In the middle field $V_\pm\bmod B$ of a block, the highest $g$ digits are fixed. Below them all remaining digits are uniform. If fewer than $h$ of these are available below and including the position, use the top $h$ digits of the preceding $F$ field. Thus $d\le g+3h$.
* In the high field, write the stored word as $(L_A+\lfloor V_\pm/B\rfloor)\bmod B$ before excluding the overflow event. The bottom $K+1$ digits are fixed and the rest uniform, since addition of the fixed possible unit bijects the progression onto another one. If fewer than $h$ uniform digits are available, use the first $h$ random digits of the middle field below its $g$ fixed digits. Again $d\le g+3h$. Except for the bottom $2h$ positions we may take $d=0$.
* In a field $F$ other than the lowest, take the available block in this field, or use the top $h$ digits of the preceding high field. Here $d\le h$. The lowest field is identical in the two products.

In each case the uniformity is conditional only on the intervening more significant digits **in the fraction**. In particular the repeated copies of $F$ cause no conditioning on an earlier occurrence. For the high positions outside the bottom $2h$ and for every tested $F$ position, impose (3) with parameter zero. Elsewhere use the parameter $g$ of this block. Throughout, imposing (3) means avoiding its exceptional event for every indicated multiplier $k$.

There are $O_b(Mu^{161})$ digit positions. The union of the bounds (3) over these positions and $k\le M^{12}$ tends to zero since $h=u^2$. Together with (7) and the overflow exclusions this proves existence of one simultaneous choice. Fix it. We use (4) only on the stated positions and in its stated ranges.

## 4. Reading one column

Consider first $1\le j\le b^{10G}$. In multiplication by $j$, the carry into any $F$ field is at most $j-1$. By (7) the carry from $F$ to the middle field is always
$$
                              c(j)=\lfloor jF/B\rfloor ,
$$
even at the lowest block. The middle output is $(jV_\pm+c(j))\bmod B$. The sum of the middle digit contributions to the difference cancels **inside each copy**, since the two parities of $A$ occur equally often and $V_\pm$ are shared over them. The high field before reduction modulo $B$ is
$$
                       jL_A+\lfloor(jV_\pm+c(j))/B\rfloor.          \tag{8}
$$
This identity also holds for $k=1$.

Associate each high field with the field $F$ immediately **above** it, using the final product carry for the highest block. This accounts once for all the remaining differences. For $j\le b^{g-20h}$, both quotients in (8) agree if $k\nmid j$. Indeed the perturbation from $j/k$ is at most $4jb^{-g}<1/k$. For $j=kd'$ the two quotients are $d'$ and $d'-1$ since $c(j)<j$ and the lower perturbation has magnitude at least $jS$. The difference of the high digit sums in the order $+,-$ is then
$$
                              1-D\nu_b(d'(1+kL_A)).
$$
In fact the valuation is at most $10G+O_b(u)<R$, by (5) and $d'\le b^{10G}$. Thus the quotient of the high field by $B$ is identical on the two sides. The next $F$ field contributes no difference, and this holds also for the final product carry.

Summing in the prescribed order gives exactly the signed column. To recall the sign, the constant cancels and the remaining sum for a positive copy is
$$
 D\sum_A(-1)^{|A|}\nu_b(d'(1+kL_A))
     =D\,\mathbf1_{j^\circ=iw,\ (w,b)=1}.
$$
Indeed expand the valuation as the sum of tests of divisibility by $b^r$, $r\ge1$. The alternating difference at $r$ requires $v_l(d')=e_l+(r-K)a_l$ at every prime $l\mid b$. Since $b\nmid i$, some $e_l<a_l$ and this requires $r\ge K$. At most one such $r$ is possible. This proves the claim and the first line of (2).

## 5. Summing over the three ranges

Write $y=\log_b Y$. For $y\le10G$ the middle fields cancel as above. Separate the copies by their assigned $g$.

* If $y\le g-20h$, the exact signed column contributes at most $D/i$ in absolute mean since $i$ must divide $j$. The sum costs $O_b(u^{42})$.
* If $y\ge g+20h$, the averages of all high digits and the following $F$ digits differ from $D/2$ by $O_b(M^{-12})$ by (4). Summed over all positions this is $o(1)$. For the single final product carry, if not already canceled exactly, use $O_b(1+y)$.
* For the remaining copies $|g-y|<20h$, only the bottom $2h$ digits of each high field need a trivial bound. All others and the following $F$ fields have (4) with parameter zero. The number of these copies is at most $(40h+1)(1+C M u^{41}/G)$, so the total additional cost is
$$
                   O_b(h^2(1+M u^{41}/G))=O_b(u^{42}+M/u^{70}).
$$
  This case occurs only inside the indicated transition in (2).

For $y>10G$ every tested digit, including the middle ones, has (4). The lowest $F$ field still cancels. The two final product carries have at most $1+y$ digits each. This proves (2) throughout. $\square$

The [integer checks](verify_packed_columns.py) include mixed-radix-factor indices, the clearing of the carry into $F$, and the reduction of a high field across a quotient change. The existence assertion uses the probability estimates, not an independence assumption on digits of a product.
