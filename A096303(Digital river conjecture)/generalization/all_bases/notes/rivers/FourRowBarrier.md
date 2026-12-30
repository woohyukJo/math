# A four-row barrier for the first fast passage

The [Lean theorem](../../lean/Classification/General/BarrierSpeed.lean) gives one crossing estimate for the two ranges in [FiveSteps](FiveSteps.md) and [SpeedB](../comparison/SpeedB.md). The order cutoff is explicit. The stronger exact deadline in part 2 of SpeedB is a separate conclusion.

Fix $b\ge11$, $D=b-1$, $s=s_b$ and $F(x)=x+s(x)$. Put
$$
 B_0=\min\left(b-2,\left\lceil b/2\right\rceil+8\right).
$$

**Theorem.** Take integers $h\ge6$, $1\le q<b$, $B\ge B_0$, and let $S=q b^h$. Start with any nonnegative integer at clock $0,1$ or $2$, and until the first hit of $S$ require
$$
             x_{i+1}\ge F(x_i)+B-s(i).
$$
The trajectory hits or exceeds $S$ by clock $S/b+1$, with all earlier values nonnegative. The conclusion holds from any clock $i\le S/b$ at which $x_i\ge0$ and
$$
          x_i+4b\ge bi+\rho,\qquad \rho=4+\max(0,b-B).              \tag{1}
$$

## 1. Reverse ceilings

For a reverse word on consecutive clocks, allow the update $X'\le F(y)+a-s(t)$ from any $0\le y\le X$, or a restart at most $H$. Write $R_a(H)$ for the largest possible height, or its supremum, starting at most at $H$. All outputs kept in the word are nonnegative. We prove
$$
       R_{-A}(H)<3bH,\qquad A=\lfloor b/2\rfloor+3,\quad H\ge1.    \tag{2}
$$

Write $G(v)=\max_{0\le z\le v}F(z)$. Call $v$ a ceiling of cost $a$ if $G(v)\le v+a$. If $Dp\le v+a+2$, the value $b^p+v$ is then a ceiling of cost $a+1$. Below the pivot use $G(b^p-1)\le b^p-1+Dp$, and above it use $s(b^p+y)\le1+s(y)$.

Take $v=2b+D+2-A$. It is a ceiling of cost $A-2$. For $z<2b$ use $F(z)\le2b+D$, and from $2b$ to $v$ use $s(z)\le D+4-A\le A-2$. To show $R_{-A}(b^p)<3b^p$ for $p<32$, use these ceilings of cost at most $A$:
$$
 1\ (p=0),\quad v\ (p=1),\quad b^p+v\ (p=2,3),\quad
 b^p+b^3+v\ (4\le p<32).
$$
Each lies in $[b^p,3b^p)$. The two additions are justified by $3D\le v+A$ and $31D<b^3$.

For larger $p$ put $l=\lfloor p/8\rfloor$. We have $Dp\le b^l$, since $p\le8l+7$ and $8l+8\le b^{l-1}$ for $l\ge4$. By induction the peak at coefficient $-A$ from $Dp$ is below $3b^l<b^{l+1}$. The [coefficient induction](../../lean/Classification/General/Reverse.lean) of [AnyStride, Section 1](../comparison/AnyStride.md) gives
$$
             R_{1-A}(Dp)<b^{4(l+1)+4}\le b^p .
$$
Indeed its initial descent uses blocks of depth $2(l+1)+2$ and the size condition $2Dn<b^n$ for $n\ge2$. Crossing $b^p$ from below injects excess at most $Dp$, while above the pivot the excess has coefficient at most $1-A$. Thus the whole peak is below $2b^p$. This proves the bound on powers. Rounding $H$ up to a power proves (2). See [ReverseCeiling](../../lean/Classification/General/ReverseCeiling.lean).

## 2. The deficit at a carry

For $k\ge6$ put $K=Dk$. We claim that $R_{-D-B}(K)\le C_k$, where
$$
 C_k=
 \begin{cases}
 K,&6\le k\le11,\\
 2K+\max(4D,\lfloor K/4\rfloor),&k\ge12 .
 \end{cases}
$$
In fact $G(Dk)\le Dk+D+c$ whenever $k\le b$ and $2k\le b+c+3$. At the last row the largest digit sum reached is $D$. On the preceding rows use $y\le b(k-1)-1$ and $s(y)\le k-2+D$. The second condition pays precisely for this earlier endpoint. Apply the bound with $c=B\ge9$ when $k\le11$.

For a general $K$, let $b^p\le K<b^{p+1}$. Take the next multiple of $b^p$ above $K$ if the multiplier is at most $\lceil b/2\rceil$, and $Y=b^{p+1}$ otherwise. Then $K\le Y\le2K$ and $s(Y)\le\lceil b/2\rceil$. A fresh excess over $Y$ is at most $D(p+1)$ and the translated coefficient is at most $-D$. For $p\le3$ use the ceiling $4D$ of cost $D$. Otherwise (2) gives a bound below $3bD(p+1)\le b^p/4$, using $12(p+1)\le b^{p-2}$ for $p\ge4$. This proves the claim.

The useful consequence, proved in [HighCarry](../../lean/Classification/General/HighCarry.lean), is
$$
 C_k+3\big(s(v)+3\big)<3(K+B)\qquad(0\le v\le C_k).              \tag{3}
$$
For $k\le11$ use $K<b^2$ and $s(v)\le2D$. For $k\ge12$ put $m=\lfloor k/4\rfloor$. Since $3k\le12m+9\le b^{m-1}$ for $m\ge3$, we have $C_k\le3K<b^m$ and $4s(v)\le K$. Now $4D\le K/4+D$ and $3(B-3)>D$. These inequalities give (3).

## 3. Loss and recovery

Write $\delta=\max(0,b-B)$. At a point satisfying (1) below $bi$ write $x_i=b(i-j)+z$ with $1\le j\le4$, $0\le z<b$. Subadditivity gives
$$
   x_{i+1}-b(i+1)\ge-bj+2z-\delta-j .
$$
For $j=4$ we have $z\ge\rho$. For $j\le3$ use $b\ge 2\delta+7$. Hence (1) persists. A step satisfying (1) at the new clock cannot give a negative output. This follows directly for the new clock at least four, and from $B\ge9$ for the first few steps.

Suppose instead that $x_i\ge bi$ and (1) is lost at the next step. Then $i<\lfloor x_i/b\rfloor$. At the highest differing place $k-1$ of these two numbers let $T=p b^{k-1}$ be the first multiple of $b^{k-1}$ above $i$. Then $b\nmid p$, $s(x_i)\ge s(p)$ and, with $u=T-i$,
$$
    s(i)=s(p)-1+D(k-1)-s(u-1).
$$
Thus $x_{i+1}\ge bT+1+B-D(k-1)$. Comparing with the loss yields $k\ge6$, $x_{i+1}<bT$ and $bT-1-x_{i+1}<K$. The [carry calculation](../../lean/Classification/General/BarrierCarry.lean) also gives $1\le u\le b^{k-1}$. Since $bT\le x_i<S=q b^h$, necessarily $k\le h$, so $T+b^{k-1}\le S/b$.

Until the return to $bT$ use the signed deficit $v=bT-1-x$. At clock $T-u$, $u\ge1$, the complement identities give
$$
          v'\le F(v)-D-B-s(u-1).
$$
The preceding reverse bound holds through clock $T$. At clocks $T+j$, $0\le j\le2$, the inequality becomes
$$
          v'\le F(v)-K+1-B+j.
$$
By (3) the decrease is strictly greater than $C_k/3$ while the deficit remains nonnegative. Thus the return is by $T+3$. These arguments are valid by first crossing, since $C_k<b^k\le bT$. In particular a negative output is impossible. The return restores (1) since $\rho\le b$. This is the [three-step recovery](../../lean/Classification/General/CarryRecovery.lean).

Continue from every restored point. If the target has not already been reached, (1) holds at $i=S/b$. Write $x_i=S-1-v$ with $0\le v<4b<b^2$. Then $s(x_i)=q-1+Dh-s(v)$ and $s(i)=q$. The gain is at least $Dh-2D+B-1>4b$, proving the crossing. $\square$
