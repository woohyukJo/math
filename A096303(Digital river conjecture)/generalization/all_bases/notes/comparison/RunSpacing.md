# Binary run spacing and a period-only entrance test

**Status.** Hand proof candidate with [rational endpoint checks](verify_run_spacing.py). It replaces the short end of the phase calculation in [ThreeLevels](../rivers/ThreeLevels.md). The argument counts fractions near zero and one in a single period. No enumeration of binary words or individual cycles is needed.

**Theorem.** In the range $2^{18}\le b<2^{23}$ take any nonzero label of period $\ell$ and put $P=b/\ell$. If $P\ge1536$, or if $b\ge2^{22}$ and $P\ge1500$, all starts on this label meet at every fixed nonnegative drift in the sense of ThreeLevels.

Use the negative stable lift, $D=b-1$, its fractions $\alpha_i$, and the first sign endpoints $p_1,q_1$ and width $d_1=1+p_1-q_1$ of the empirical field as in that note. Write $m$ for the reduced denominator of the fractions and $g_*$ for the least first coefficient of speed $b$.

## 1. Both ends of a run

Read the binary digits of the fractions as one circular word. Let $v_2$ be the frequency of zeros among the last two zeros preceding a one. A singleton zero counts once. For every integer $k\ge2$,
$$
               k v_2\ge1-\frac{5m}{4\cdot2^k\ell}.                  \tag{1}
$$
Indeed, pair a zero run of length $r$ with the following one run of length $s$. We have
$$
      \min(r,k+1)+\min(s,k-1)\le k\min(r,2).
$$
The discarded positions in the first run start at least $k+2$ zeros. In the second they start at least $k$ ones. They therefore give distinct fractions in $(0,2^{-k-2})$ and $(1-2^{-k},1)$, respectively. Their numerators are distinct integers on a grid of denominator $m$. Counting the grid points proves (1).

In our range $v_2\ge1/23$ since each constant run has length at most 22. Indeed a one-pair block with one zero has length at most 23, and one with two or more zeros has length at most 44. Put
$$
                    v=1/24+32/P .
$$
Then $v\le1/16$ and $v_2\ge v$. In (1) use $m/\ell\le P$ and $k=15$ for $1536\le P\le4096$, $k=17$ for $4096\le P\le17664$. The proposed lower bound follows at the endpoints and between them by convexity of $1/P$. Above 17664 use $1/23$.

## 2. A lower bound at exponent $3/4$

Write $\delta=1-q_1$, $H=\tfrac12\operatorname{avg}_i\|\alpha_i\|$, $J=H/(1+2H)$. We will show
$$
 \boxed{\quad g_*/b-\delta>
          \max\{d_1,\ 5v/6+v^2\}-1.83/P-35/b.\quad}                \tag{2}
$$
Use the integer minima $m(c)$ of [LatticeJump](LatticeJump.md), with $c=1,3/4$. We have $\delta\le J$, $\delta<1/16$, $d_1+\delta\le1/4$ and $m(1)-\delta\ge d_1$ by [CyclicPrefix, Sections 1–2](CyclicPrefix.md). Here is the argument at $c=3/4$.

As in that proof write $\lambda(x)=\operatorname{avg}_i\{x-\alpha_i\}$. Minimize
$$
        x+j-\tfrac43\log(1+x+j-\lambda(x))
$$
at phase representatives $x$ and admissible integers $j$. Once the argument of the logarithm is at least one, a further unit increases the expression by at least $1-\tfrac43\log2>0$. We want a lower bound $5v/6+v^2\le5/96+1/256$ after subtracting $\delta$.

For $x<1/2$ put $u=\Pr(x<\alpha_i<1/2)$ so $\lambda(x)=x+u$. Only $j=0,1$ need consideration. At $j=1$ the expression is at least $x+1-\tfrac43\log2+2u/3$. For $x\le1/4$ and $u\le1/2$ use $\delta\le H\le(.5+2x)u$ from CyclicPrefix. Otherwise use $\delta<1/16$. Both give the desired bound.

At $j=0$ use $x+4u/3+2u^2/3$. The cases $x>1/4$ or $u>1/8$ follow already from $\delta<1/16$. Otherwise $\delta\le u/(2+2u)+2xu$ by the same bound on $H$ and the derivative of $H/(1+2H)$. The difference is at least
$$
                  x(1-2u)+5u/6+u^2 .
$$
If $x+u\ge1/8$ this is at least $3/32$. Otherwise $u\ge v_2$ since every counted zero has fraction above $1/8$.

For $x>1/2$ let $s=\Pr(1/2<\alpha_i\le x)$, $u=1-s$ and $\eta=1-x$. Here $u\ge v_2$ and $\delta\le u/(2+2u)$. The indices $0,-1$ give $x-\tfrac43\log(1+s)$ and $x-1-\tfrac43\log s$. For $s\le2/3$ use the six prefix bounds (3) of CyclicPrefix. At upper endpoints $1/4,1/3,2/5,1/2,3/5,2/3$ use the respective lower bounds $1/2,17/30,9/14,41/62,5/6,53/62$ on $x$. Both expressions exceed the target after subtraction of $1/16$.

If $s>2/3$, take $k\ge3$ with $1/(k+1)\le u<1/k$. By that same prefix argument $\eta\le1/(2(2^k-1))$. At index zero use $1-\tfrac43\log2+2u/3-\eta$. If $k=3$ subtract $1/16$ and use $u\ge1/4$, $\eta\le1/14$. Otherwise $\eta\le u/6$ and one may subtract $u/2$. At index $-1$ the result after subtraction is bounded below by
$$
          5u/6+\left(\tfrac23+\frac1{2+2u}\right)u^2-\eta .
$$
For $u\ge1/12$ use $\eta\le8u^2/7$ to get at least $5u/6-u^2/8$, sufficient at $1/12$ and increasing. For $u<1/12$ we have $k\ge12$ and $\eta\le u^2/10$, giving at least $5u/6+u^2$. This proves the required bound on $m(3/4)$.

### Moving the translate

For either exponent put $m'=\min(m(c),1/4)$ and $\mu=m'-(1.5\ell+4)/D$. The cap preserves both lower estimates. If $\mu\le0$ use $g_*\ge2$ directly for this exponent. Otherwise on the graph of LatticeJump the reward satisfies
$$
            R_i\le .31,\qquad R_i+|y_i-1|\le1.5 .
$$
Indeed $R_i\le y_i-\exp(c(y_i-1.25))$. Its maximum is $1.25-(1+\log c)/c$. Above $y_i=1$ the maximum after adding $y_i-1$ is at most $1.5+(2/c)(\log(2/c)-1)<1.5$. Below one use $R_i\le y_i$.

Now apply Section 3 of CyclicPrefix. In a positive period the total variation of the translate is below $1.5\ell/D$. The magnitude of the slope of its integer maximum lies between $c/(\exp(c)-1)>1/2$ and $c/(1-\exp(-c))<2$. Hence the loss at the separate jump arguments is at most the total variation. The reserve $4/D$ pays more than $2\ell/D$ over a period, a contradiction. The arbitrary-interval reward is therefore at most $.31(\ell-1)$. In Section 3 of LatticeJump take $M=1+\lceil.31(\ell-1)\rceil$ and the same $T$. Since $\ell\le5592$, $A=M+T-1\le.31\ell+25$. Its error satisfies $E/(c(1-E))<.32/P+28/b$. This proves (2).

## 3. Coupling the width with the gain

Use the full-period argument of [ThreeLevels, Sections 2–4](../rivers/ThreeLevels.md) at $P$ itself. It applies for every $P\ge320$. At $2^h=B\le b<2B$ keep the same reductions $r_2,r_3$, using $Br_2=70$, $Br_3=405$ at $h=22$ as in [BandEntrance](../rivers/BandEntrance.md), and $\eta=2.36/P+60/b$.

If $d_1\le.14$, use the strengthened coupling factor $\nu=11$ in (2) of ThreeLevels. Indeed with the three cells of [InverseSeams](InverseSeams.md) the third iterate from one of
$$
          x\longmapsto\min(2x/3,x/2+.125/6,x/3+.675/6)-25/b
$$
exceeds $.14$. The endpoint $Q_2+w_2=1+a_2\le Q_1+d_1$ gives $M_2\le1/3$ through $w_2$ as in that argument. Thus the two width factors are $1/3,1/4$. For $d_1>.14$ use $\nu=8$ as before.

Set $x=1/b$, $u=1/P$, and
$$
 (a,d)=
 \begin{cases}
 ((23/24)v-1/256,\ .14) &\nu=11,\\
 (.14,\ .181)&\nu=8 .
 \end{cases}
$$
In the first case $a$ is the tangent bound to $5v/6+v^2$ at $1/16$. In the second it is the lower bound on $d_1$. Thus (2) and the coupling of ThreeLevels give, for some $0\le t\le d/(\nu+1)$,
$$
 \begin{aligned}
   (g_*-C_*)/b&\ge G=\max(a,(\nu+1)t)+\nu t-4.19u-r_2-2r_3-195x,\\
   (C_*-c+N+3)/b&\le W=t+5.72u+r_3+220x .
 \end{aligned}
$$
Here $C_*,c$ are its early and least finite-peak coefficients. Use $N\le\ell$ including the closing edge, so $N/b\le u$.

In [AutomaticWeight](../rivers/AutomaticWeight.md) take the auxiliary parameter 14 and
$$
  q=\min(15000,B/256),\quad j=\lfloor\sqrt q/2+q/160\rfloor,\qquad
  \sigma=\min(.922,.85+.02(h-18)),\quad N_0=\lceil 2B/1536\rceil .
$$
The lower bound (3) of that note exceeds $\sigma$ in each of the five cases. With $V=\max(W,\sigma qx)$ take $n=V/(\sigma x)$. The width condition follows. For speed we require
$$
             \sigma G\ge V\log(1+V/(\sigma x)).
$$
The right side is convex jointly in $V,x$ since it is the perspective of $y\log(1+y/\sigma)$. It increases in $V$. Split the interval of $t$ at $a/(\nu+1)$ and check the two ends and the split point. At each such argument $G$ is affine in $u,x$ and $V$ is a maximum of affine functions. Therefore the four corners of $0\le u\le1/1536$, $1/(2B)\le x\le1/B$ suffice. The remaining restrictions in (1) of AutomaticWeight hold at the same corners by monotonicity or by clearing their positive denominators. The [rational checks](verify_run_spacing.py) give $G-(n/b)\log(1+n)>.0002128$. This proves the assertion for $P\ge1536$.

### The last part for $b\ge2^{22}$

For $1500\le P\le1536$ take $v=1/16$. Indeed (1) with $k=15$ gives at least this bound even at $P=1536$. The estimate (2) only needs $v\le1/16$ and $v_2\ge v$. We have $\ell\le5592$ and the same logarithmic bound in the potential. In [CircularReturns](../rivers/CircularReturns.md) the choice $N\le1300$ suffices since $1.5\cdot23^2+22\cdot23<1300$ and $b-1>60\cdot23^2$. Thus use
$
                   W=t+4.72u+r_3+1520x
$
and the same $G$ with the constant $v$. The old bound $N_0=\lceil2^{23}/1536\rceil$ used in the weight fraction exceeds 1300. The four corners now use $1/1536\le u\le1/1500$ with $B=2^{22}$. The minimum slack exceeds $.0059$. This proves the remaining assertion. $\square$
