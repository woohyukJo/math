# A square-root scale for the extra digits in a return

Write $b\ge2$, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$. Fix any positive integer stride $q$. Put
$$
 E_*(p)=\sqrt{p\log(2+p)} .
$$
In this note $E_*$ denotes the new error scale. The conclusions below improve the scale $p^{3/4}(\log(2+p))^{1/4}$ of [NearLinear](NearLinear.md).

**Theorem.** There are positive integers
$$
 n_p=p+O_{b,q}(E_*(p)),\qquad A_p=O_{b,q}(E_*(p))
$$
with the following property. In $[0,b^{n_p})$ take the entire list of clocks in any one residue class modulo $q$, read in decreasing order. Every nonnegative trajectory satisfying
$$
 y'\ge F(y)+A_p-s(t) \tag{1}
$$
throughout this list reaches at least $b^p$ at some point. The initial value can be zero.

Two consequences are
$$
 \frac{c_{b,q}a^2}{\log(2+a)}\le\log_b R_a(1)
 \le \frac{a^2}{2D}+O_{b,q}(a\log(2+a)) \tag{2}
$$
for large positive $a$ in the notation of [AnyStride](AnyStride.md), and a sufficient return length
$$
 M\exp\!\left(O_{b,q,a}\left(\sqrt{\log M\log\log M}\right)\right)
 \tag{3}
$$
for the increasing comparison with ceiling $M$ and the restart floors specified below. In particular $\log_b R_a(1)=a^{2+o(1)}$. The bounds in (2) leave a logarithmic factor.

## 1. Assigning the clock intervals

Use the tree of [BalancedPrefixes](BalancedPrefixes.md) for spatial words of length $p$, and let $E$ be the integer in its theorem. Put
$$
 e=\lceil\log_b q\rceil,\quad n_p=p+E+e,\quad
 L=\lceil\log_b(Dn_p+1)\rceil,\quad
 A_p=E+D(3E+e+L)+2 .
$$
The output word at a node is a clock prefix. Spatial children are taken in increasing order. Their assigned clock intervals appear in this order on the decreasing clock because the output words are in reverse order and prefix-free. Unassigned clocks may lie between them.

At a node with spatial prefix length $i$, clock prefix length $k$ and excess $Y$ of clock digit sum over spatial digit sum, write
$$
 m=p-i,\qquad n=n_p-k,\qquad a=A_p-Y.
$$
Thus $m$ and $n$ are the remaining spatial and clock lengths. At every node
$$
 e\le n-m\le 2E+e,\qquad a\ge D(3E+e+L)+2 . \tag{4}
$$
We prove the crossing assertion at each node for target $b^m$, coefficient $a$ and an arbitrary complete descending residue list in $[0,b^n)$. The hypothesis is that the path is nonnegative and obeys (1) with $a$ in place of $A_p$. At a leaf $m=0$, at least one step is available since $b^n\ge q$, and (4) gives $a>Dn$, forcing the target 1.

## 2. Holding a level between assigned intervals

At a node let $Z=\max(0,Dn-a)$. For a child consuming $l$ spatial digits put $B=b^{m-l}$. Here $l\le E$, so if $Z>0$, (4) gives
$$
 Z+DL+1\le D(m-l),\qquad Z<B . \tag{5}
$$
The second inequality uses $D(m-l)<b^{m-l}$. The child with input word of value $j$ corresponds to the spatial interval $[jB,(j+1)B)$. These intervals partition the parent's range even when different children have different $l$.

After the state first reaches $jB$, it stays at least at $jB-Z$ for the rest of the parent's clock. Indeed it can lose at most $Z$ on a single step from above the level. If $y=jB-r$ with $1\le r\le Z$ then $j\ge1$, $r-1<b^L$, and
$$
 s(y)=s(j-1)+D(m-l)-s(r-1)
 \ge s(j)-1+D(m-l)-DL\ge s(j)+Z .
$$
Consequently $F(y)\ge jB+s(j)$ on that lower strip, giving the same bound after an update. When $Z=0$ the path is nondecreasing.

## 3. Reaching the next level

Assume the assertion for the children. Process each child in order. The left endpoint $jB$ has already been reached before its assigned subinterval, by the preceding child or by nonnegativity at the beginning. If the right endpoint has already been reached there is nothing to prove. Otherwise, until that event use the clipped state
$$
 x=\max(0,y-jB).
$$
For $jB\le y<(j+1)B$ one has $F(y)=jB+s(j)+F(x)$. For $y<jB$ the lower strip of Section 2 gives the corresponding inequality with $\ge$. In the clock subinterval of the child, let the appended output word have length $l'$ and value $d$. Write $t=d b^{n-l'}+t'$ there. Since $s(t)=s(d)+s(t')$, the clipped rule satisfies
$$
 x'\ge F(x)+a+s(j)-s(d)-s(t').
$$
The coefficient is exactly the child's $A_p-Y_{\rm child}$. The $t'$ form a complete decreasing list in some residue class modulo $q$ below $b^{n-l'}$. The child assertion therefore forces $x$ to reach $B$, as required. This proves the induction. At the root it gives (1). $\square$

The lower length bound in BalancedPrefixes is used in the upper inequality for $n-m$ in (4). It controls the loss in (5) even when many clocks between two assigned intervals are unused.

## 4. Peak growth and return

The update defining $R_a(1)$ is $\max(1,G(y)+a-s(t))$, where $G(y)=\max_{0\le x\le y}F(x)$. This is a nonnegative path satisfying (1) whenever $a\ge A_p$. For a sufficiently small constant $c>0$, take $p=\lfloor ca^2/\log(2+a)\rfloor$. This proves the lower bound of (2). The upper bound is (3) of AnyStride.

For the increasing comparison, fix $a$ and take an integer
$$
 N_p=\max\left(p+\lceil(A_p+a)/D\rceil,\quad
                    n_p+3\lceil\log_b(p+1)\rceil+C\right)
      =p+O_{b,q,a}(E_*(p))
$$
with $C$ a sufficiently large constant. Before a positive multiple $T$ of $b^{N_p}$ consider all clocks of a fixed residue modulo $q$ in $[T-b^{n_p},T)$, now in increasing order. A path
$$
 x'\le F(x)+a-s(t)
$$
cannot stay in $[0,b^p)$ from start to finish of this interval, counting the final output. In fact put $y=b^p-1-x$ and $u=T-1-t$. Then $u$ traverses a complete decreasing list below $b^{n_p}$ and
$$
 s(t)=s(T/b^{N_p}-1)+DN_p-s(u),\qquad
 y'\ge F(y)+D(N_p-p)-a-s(u).
$$
This contradicts the crossing theorem. Taking $p$ least such that $b^p>M$ gives (3).

If fresh starts are allowed, suppose the peak remains below $b^p$. The final output when present is at most the restart floor in the following two cases.

* For a floor $H\le C_2 p$ with fixed $C_2$, increase $C$ if needed. Throughout the terminal segment the cost is at least $D(N_p-n_p)$, greater than the digit sum up to $H$ plus $a$. Thus any restart preserves this floor.
* For a floor $H=b^h<b^p$, every crossing from below injects at most $Dp+|a|$ into the excess above $H$. On this excess the coefficient is at most $a+1$ by subadditivity. The same prefix bound ensures strict decrease for nonnegative excess up to $Dp+|a|$. In the final $\lceil Dp+|a|+3\rceil$ steps the full cost exceeds $Dp+|a|$ by the complementary formula, since $u=O_{b,q,a}(p+1)$ there. Thus an old excess disappears and no new one can occur. Enlarge $C$ for bounded $p$.

A surviving path must use such a fresh start during the segment by the no-restart assertion. The proof permits a stride not dividing $T$.

## 5. Earlier estimates with the new error

In the settings of [GrowthGap](GrowthGap.md) and [NearLinear](NearLinear.md) one can replace their later error scale by $E_*$ of this note. For clarity, the main substitutions are as follows.

* In the bounded case take a power of $b$ just above the floor $H$ and then a ceiling $M=O(H)$ from the bounded test. The second restart case proves return at multiples of a clock length $H\exp(O(E_*(\lceil\log_b H\rceil)))$. Removing a nonzero clock prefix gives the same late-entry threshold at the next coefficient.
* In the other case take the short-test clock exponent $n=H/D-O(\log H)$ from Section 2 of GrowthGap and $p=n-O(E_*(n))$ with $N_p\le n$. If every short comparison stayed below $b^p$, the first restart case would give the return used in that section to prove success of the bounded test. Hence
  $$
    \log_b K_a(H)\ge H/D-O(E_*(H)).
  $$
  This concerns the upper comparison with its phase restrictions, as in GrowthGap.
* In Section 3 of [ClockRates](ClockRates.md) use $n_l,A_l$ above in place of its crossing parameters for the smaller exponent $l$. Both $A_l$ and $D(n_l-l)+D\lceil\log_b(Dn_l+1)\rceil+2$ are $O(E_*(l))$. Thus under the bounded test at the preceding coefficient, a surviving trajectory at clock $t$ satisfies
  $$
    x_i\ge t\exp\!\left(-O\left(\sqrt{\log\log t\ \log\log\log t}\right)\right)
  $$
  for large $t$. The upper estimate $O(t)$ in that setting is unchanged.

The same replacement in the signed-window argument at the end of NearLinear follows because its only uses of the earlier scale are the return length, the excess threshold and the crossing lemma, and $E_*(k)=o(k)$. These substitutions do not assume the existence of successful bounded or exit tests in a general base.
