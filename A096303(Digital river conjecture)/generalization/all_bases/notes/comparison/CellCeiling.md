# A short word for an upper bound at speed $b$

**Status.** Proof with two integer certificates. The first covers finitely many bases. The second uses one set of inequalities for an unbounded interval of bases. The statement allows the unrestricted upper inequality, arbitrary entrance clocks and early stopping.

Write $D=b-1$, $s=s_b$, $F(x)=x+s(x)$. Use nonnegative portions of
$$
                       x(t+1)\le F(x(t))+a-s(t).                      \tag{1}
$$
Let $P_k(a,r)$ be the supremum of the peak divided by $b^{k+1}$, for entry at any clock in $[0,b^k]$ with height at most $r b^{k+1}$. Include the floor $r$ itself in the supremum. One may always use an upper envelope that retains the running peak and permits a fresh entry at the floor at each step. The estimates below also work with any number of restarts from the floor.

**Lemma.** For every $b\ge128$ there exist
$$
              k\in\{3,4,5\},\qquad 1/40\le r\le1/4,\qquad
                  P_k(\lfloor b/2\rfloor+4,r)\le 1+r.             \tag{2}
$$
For $b\ge4096$ the same choice $k=3,\ r=388/2048$ works. It is enough to close **one** interval per base. In particular the allowance on the right of (2) is part of the bound. We do not assert a deficit or a bounded overshoot at this order.

## 1. Subdivision at a fixed base

The [first certificate](verify_cell_ceiling.c) checks $128\le b<4096$. Every step of the recursion rounds outwards. In a word of order $k$, split the clock into $b$ children of length $b^{k-1}$. Put $V=b^k$ and express position in units of $V$. Suppose our peak including the floor through child clock $i$ is at most $q+u$ in these units, $q$ integral and $0\le u<1$. In child $i$ remove $qV$ in space and $i b^{k-1}$ in time. On every nonnegative excess the upper coefficient is
$$
                        a'=a+s(q)-i
$$
by subadditivity in position. A crossing into this excess has height at most
$$
                        (k+1)D+a'-2                                \tag{3}
$$
when $0<q<b^2$ and $k\ge2$. Indeed among inputs below the pivot the maximum of $F$ is at most $qV-1+kD+s(q-1)$. Earlier prefix cells lose at least $V$ in position and their prefix digit sums are at most $2D$. Use $s(q-1)\le s(q)-1+D$. A later original entry over the pivot has height at most $uV$. Hence a bound for the end of the child, including every intermediate result, is
$$
              q+P_{k-1}\big(a',\max(u,((k+1)D+a'-2)/V)\big).         \tag{4}
$$
One may keep the extra allowance even at $q=0$.

At order one let the current **integer** bound be $x=qb+w$, $0\le w<b$, and put $j=\lfloor q/b\rfloor<b$. For every input through $x$ one has
$$
 F(\text{input})\le qb+s(q)+
               \max(2w,b-3+D\mathbf 1_{\{q>0,\ b\mid q\}}).
$$
The previous prefix gives the second term. At any prefix at most $q-2$, use $s(\text{prefix})\le D+j$ and $s(q)\ge j$. For $q=0$ the first term in the maximum suffices. Add $a-i$ and take the maximum with $x$ at each step. The initial integer bound is the floor of the allowed height.

The code keeps (4) on a grid of denominator $m$, rounding up. It rounds the coefficient up to a grid starting at $-b$ on recursive calls, and uses a lower bound for $V$ in the positive allowance in (3). It verifies the prefix range and the bounds used in tabulation. A test succeeds if its final numerator is at most $m$ plus the input numerator. The valid order, grid and input need not be the same at successive bases. The counts in the order of the five trials in the code are
$$
                              3366,\quad 526,\quad 74,\quad 1,\quad 1.
$$

## 2. Lifts for the unbounded range

Here $b\ge B=4096$. In this section coefficients such as $\alpha$ denote **upper bounds for $a/b$**. Use the grid of denominator $M=2048$ in position. The following lifts $L$ on $\mathbb R$ are nondecreasing, commute with translation by one, and satisfy $L(y)\ge y$. They can depend on $b$.

* At order zero use
$$
   L_{0,\alpha}(q+u)=q+\max(u,1+\alpha,2u+\alpha),\qquad 0\le u<1.
$$
* At order $k=1,2$ let $P(r)=P_k(\lfloor\alpha b\rfloor,\max(r,1/M))$. Set
$$
 L_{k,\alpha}(y)=\inf\{v+P(r):\
          v\in\mathbb Z,\quad r\in\{0,1/M,\ldots,(M-1)/M\},\quad v+r\ge y\}.
$$
It suffices to take $v=\lceil y-r\rceil$ at each $r$. In particular $y-1<v\le y+1$. These formulas immediately give the stated properties, including monotonicity at the integers.

A rate $R$ is usable if for all positive integers $l$ and real $y$,
$$
                       L^l(y)\le y+lR+1 .                           \tag{5}
$$
To certify one, follow any chain $x_{i+1}\ge L(x_i)$ on the position grid. Then $\lceil x_t-x_s\rceil/(t-s)$ is usable for any $s<t$. In fact $L^{t-s}(x_s)\le x_s+\lceil x_t-x_s\rceil$ can be iterated. For $l$ fixed, the integer $\lfloor L^l(y)-y\rfloor$ is a lower bound on the shift per $l$ steps starting from $y$, also by iteration. Compare the two at common multiples, translating $x_s$ by a fixed integer to start above $y$ and letting the multiple tend to infinity. This proves (5) without any continuity assumption. To form a chain it is enough to use the integer part of $x_i$ and an upper bound at its own fractional part, by the infimum formula. This is the calculation in the function named rotation.

## 3. Using a rate over several children

Consider a parent of order $k\in\{1,2,3\}$ with $a/b\le\alpha\le3$. Use $V=b^k$ as in Section 1 and a real upper bound $Y$ for the peak in units of $V$. Keep a fixed integer band $j\ge0$ through the steps being bounded. At the start require $Y\ge jb$, and for $k=1$, $j>0$ require $Y\ge jb+1$. An artificial increase of the upper bound to satisfy this condition is allowed.

At child $i$ the next peak is bounded by $L_{k-1,\beta}(Y)$ provided
$$
       \beta\ge\alpha+(Y-i)/b-j+(j+\mathbf 1_{\{k\ge2\}})/b .      \tag{6}
$$
For $k=1$ and an actual input $x$ with $q=\lfloor x/b\rfloor\ge jb$, use $s(q)\le q-Dj$ and apply the order-zero lift at $x/b\le Y$. For $q<jb$ use $s(q)\le j-1+D$ and $x\le jb^2-1$ to bound the output divided by $b$ by $jb+2+\alpha+(j-i)/b$, covered by the lift at $jb+1$ with (6). At $k\ge2$ use each $v+r\ge Y$ in the infimum with $v=\lceil Y-r\rceil$. Then $v\ge jb$ and $s(v)\le v-Dj$. The removed prefix gives coefficient at most $\beta b$. A new crossing into the excess over $vV$ fits the allowance $V/M$ by (3) and $k\le3$, $b\ge4096$, since $v<b^2$. This last range holds in the calculation below. An original entry fits $rV$. Thus every term in the infimum bounds the next peak including the stored floor. This proves (6) even if the real path does not reach the artificial band.

Put $J=128$. At index $p$ record $z$ bounding $(Y-i)/b$ with $i=\lceil bp/J\rceil$. On an edge from $p$ to $p+l$ put $h=l/J$, $t=p/J$. Choose $j$ as either $\lfloor t+z\rfloor$ or the next integer and first raise $z$ if necessary so that
$$
               t+z\ge j+\mathbf 1_{\{j>0,\ k=1\}}/B .
$$
Initialize $Y=i+bz$. If a rate $R$ at $\beta$ for order $k-1$ satisfies
$$
  \beta\ge\alpha+z-j+(j+1+\mathbf 1_{\{k\ge2\}})/B+(R-1)_+h,          \tag{7}
$$
one can take the new bound
$$
                      z'=z+(R-1)h+(1+|R-1|)/B .                   \tag{8}
$$
Indeed before the last update, fewer than or equal to $bh$ steps have elapsed. For the successive **virtual** upper positions $L^d(Y)$, (5) bounds the relative increase by $(R-1)_+h+1/B$ through those inputs. Thus (6) holds inductively. The number of steps to the endpoint differs from $bh$ by less than one, giving (8). The computation starts edges only at $z<63$ and uses $0\le R\le16$. Thus $Y/b<84$ throughout the calculation of an edge, which gives $v<b^2$ as required. Taking the minimum over edges ending at the same point preserves upper bounds.

## 4. The integer calculation

The [second certificate](verify_uniform_ceiling.c) uses (7) and (8) on edges of lengths $1,2,4,\ldots$ in grid indices. Coefficients are rounded up on the grid of denominator $1024$. All $z$ bounds use denominator $2^{32}$ with upward rounding. The value $64$ for an unreached endpoint is never used as a bound. Such an endpoint cannot start an edge and gives no final estimate. The rate calculations use chains of at most $64$ steps. Their range in $\alpha$ is $[-2,4-k]$ at orders $k=0,1,2$. No estimate outside this grid is used. The respective counts of usable rates are $6145,5121,4097$. The final order-three test gives
$$
          P_3(\lfloor(513/1024)b\rfloor,388/2048)
                                 \le 2436/2048=1+388/2048 .
$$
As $513/1024=1/2+4/4096$, this suffices for (2).

Both programs use C99 integer arithmetic. Compile the files separately as indicated at the top of each, then run each executable without arguments. The small-base program uses 64-bit products for the conversions at order one and checks the bands before proceeding. For the uniform certificate the largest products in the propagation are bounded by $2^{32}\cdot 1024\cdot 4$. The rates use integer pairs of denominator at most 64. In particular the uniform check does not approximate a limiting speed from sampled bases. $\square$
