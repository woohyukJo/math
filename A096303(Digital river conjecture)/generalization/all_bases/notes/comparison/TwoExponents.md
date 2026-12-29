# Two exponents for the integer jump at speed $b$

**Status.** A hand bound uniform over the nonzero labels. The [scalar checks](../rivers/verify_matched_range.py) use rational logarithms. The argument uses [LatticeJump](LatticeJump.md), which retains the integer part of a jump in the maximization of its reward.

Let $B=2^{24}\le b<2B$, $D=b-1$, and use a nonzero stable cycle of fractions $\alpha_i$ with period $\ell$, $P=b/\ell$. Write $p=\operatorname{avg}\alpha_i$, $\lambda=\min_x\lambda(x)$ for $\lambda(x)=\operatorname{avg}\{x-\alpha_i\}$, and use $p_1,q_1,d_1=1+p_1-q_1$ for the first rotation of the original field $f_0$. Let $\delta_1=1-q_1$ and let $g_*$ be the minimum first speed-$b$ coefficient on the rotation orbits, as in [FastLines](FastLines.md).

In the cyclic binary word for the phases, count each zero among the last two zeros immediately before a one. Let $v\le.07$ be a lower bound for the fraction counted. We can always use $1/25$. Assume $P\ge1300$. Then
$$
 \boxed{\quad
 \frac{g_*}b+q_1-1>
     \max\left\{\min(d_1,.1418),\ \min(.0775,3\lambda/4),\
                        .75v+.9v^2\right\}
                  -\frac{4.62}P-\frac{40}B .\quad}                  \tag{1}
$$

## 1. Passing to a function of one phase

Let $x$ be a representative on the cycle. In the increasing list of phases let its position be $h$, beginning at one. Since $\lambda(x)=x+1-h/\ell-p$, the candidates in LatticeJump, (1), at exponent $c$ are
$$
             M_c(x,j)=x+j-\frac1c\log(1+x+j-\lambda(x))
                                                                    \tag{2}
$$
for integers $j$ with positive logarithm argument. We use $c=1$ for the first bound in the maximum of (1) and $c=4/5$ for the other two.

For either exponent the minimum of (2) is at least $\lambda-.03$. Indeed the minimum of $y-1-c^{-1}\log y$ on $y>0$ is $(1+\log c)/c-1>-.03$. Also $\lambda>.039$ by [BinaryWidth, (2)](BinaryWidth.md). Capping the minimum at $1/2$ will preserve all the bounds below, since $\delta_1<1/16$ by [SignedEntrance, Section 3](../rivers/SignedEntrance.md). Thus the positive trial parameter of LatticeJump is available. Its total deduction is less than $4.62/P+40/B$. To see this, $M\le .6\ell+2$, $A\le .6\ell+30$ there, using $\ell<2B/1300$. With $a=.6/P+30/B$ one has
$$
       E/c\le a+6a/B+6/B^2,\qquad E/(c(1-E))<.61/P+34/B .
$$
The last test at $P=1300$ bounds the additional loss over $.6/P+30/B$ there and at every larger $P$, by monotonicity of this additional loss in $a$. Adding $(4\ell+5)/D$ suffices.

Set $H=\tfrac12\operatorname{avg}\|\alpha_i\|$, $J=H/(1+2H)$. The two first-area estimates of [RelativeWidth](RelativeWidth.md) give
$$
            \delta_1\le J,\qquad d_1+\delta_1\le 2J,\qquad
                          H\le1/6 .                                \tag{3}
$$
For $x\le1/2$ put $u=\Pr(x<\alpha_i<1/2)$, so $\lambda(x)=x+u$. Then $\lambda(x)\ge\min(2H,1/4)\ge2J$ by the low-representative argument in that note. In particular for $x\le1/4$ the last zero of each run is above $x$, and the fractions at most $x$ in the run sum to at most $2x$. This gives $H\le(.5+2x)u$. For $x\le1/8$ we have $u\ge v$. No constant binary run has length 25 since every representative is between $1/D$ and $1-1/D$. In a block of one zero and a run of ones the length is at most 25, and in a block with at least two zeros the length is below 50. This proves the count $1/25$ and also $u\ge1/50$ through $x\le1/4$.

For $x>1/2$ put $\eta=1-x$, $u=\lambda(x)+\eta$. We have $u\ge1-p$ and $u\ge2H$, so $u$ is at least the frequency of zeros. In the notation of [BinaryWidth, Section 2](BinaryWidth.md),
$$
 k=\lceil\log_2(1+1/\eta)\rceil\le25,\qquad
                  u\ge1/k,\qquad\eta<1/(2^{k-1}-1).
$$
The gap counts there apply at every representative, since they use the recurrence of $\{x-\alpha_i\}$ at that fixed $x$. In particular $\lambda(x)\ge1/6$ for $\eta\ge1/15$, with $u\ge1/4$ through $\eta\in[1/15,1/12]$. If $k=5$ and $\eta>1/20$ we also have $u\ge1/4$ by the pairing argument of RelativeWidth.

## 2. The first exponent

Always $M_1(x,j)\ge\lambda(x)$. This and (3) suffice for $x\le1/2$. On the high side only $j\ge-1$ is possible.

If $\eta\ge1/15$, at $j\ge0$ we have $x+j\ge1/2$ and $M_1(x,j)\ge1/2-\log(4/3)>.2043$. At $j=-1$ the expression is $-\eta-\log(1-u)$. On $[1/15,1/12]$ use $u\ge1/4$. For larger $\eta$ use $u\ge\eta+1/6$, for which the lower bound increases with $\eta$. In both ranges $-1/12-\log(3/4)>.2043$ suffices.

For $\eta<1/15$ and $j\ge0$ take $14/15-\log 2>.2043$ by monotonicity in $x+j$ with $\lambda(x)\ge0$. For $j=-1$ we claim
$$
                -\eta-\log(1-u)\ge u/(1+u)\ge2J .
$$
The first difference is increasing in $u$. At $k\ge6$ use $u\ge1/k$ and the displayed upper bound on $\eta$. At $k=5$ use $u\ge1/5$ through $\eta\le1/20$ and $u\ge1/4$ otherwise. These are the logarithm checks in the script. Thus $M_1(x,j)-\delta_1\ge\min(d_1,.1418)$ throughout.

## 3. The second exponent

For $x\le1/2$ necessarily $j\ge0$. For $j\ge1$,
$$
 M_{4/5}(x,j)\ge x+1-\tfrac54\log(2-u)
                     \ge x+1-\tfrac54\log 2+\tfrac58 u .
$$
When $x\le1/8$ and $u\le1/8$, subtract $\delta_1\le(.5+2x)u$. The result exceeds $.0775$. If $x>1/8$ or $u>1/8$, subtract $1/16$ directly, again giving more than $.0775$.

At $j=0$ use $x+5u/4+5u^2/8$. For $x\ge1/4$ the term $x$ suffices. Between $1/8$ and $1/4$ use $u\ge1/50$, and for $u>1/8$ the linear term alone suffices, allowing $\delta_1<1/16$ in all three cases. On the remaining range $x,u\le1/8$ the estimate
$$
 J\le \frac{u}{2+2u}+2xu
$$
follows from $H\le(.5+2x)u$ and the one-Lipschitz function $H/(1+2H)$. Consequently
$$
 M_{4/5}(x,0)-\delta_1\ge (1-2u)x+\tfrac34 u+.9u^2 .
$$
This is at least $3\lambda(x)/4$ and at least $.75v+.9v^2$.

For $x>1/2$, $\eta\ge1/15$, and $j\ge0$, use $M_{4/5}(x,j)\ge1/2-\tfrac54\log(4/3)$, since $z-\tfrac54\log(1+z-1/6)$ increases at $z\ge1/2$. This leaves more than $.0775$ after subtracting $1/16$. For $j=-1$ the bound at exponent one suffices. If instead $\eta<1/15$ and $j\ge0$, use
$$
        M_{4/5}(x,j)\ge1-\eta-\tfrac54\log2+\tfrac58 u .
$$
At $k=5,6$ substitute the upper bound on $\eta$ and $u\ge1/k$. At $k\ge7$ use $\eta\le u/8$ and $u\ge1/25$. These bounds again leave more than $.0775$.

Finally, at $\eta<1/15$ and $j=-1$, using $J\le u/(2+2u)$ gives
$$
      M_{4/5}(x,-1)-\delta_1\ge
           \tfrac34u+\left(\tfrac58+\frac1{2+2u}\right)u^2-\eta .
$$
Here $u<1$ by admissibility. For $k=5,6$, already $3/(4k)-\eta>.0775$. At $k\ge7$, $\eta\le(7/8)u^2$, leaving $3u/4$. This also covers the quadratic claim through $k=11$ or when $u>1/8$, since $v\le.07$. For $k\ge12$ and $u\le1/8$, subtract at most $k^2u^2/(2^{k-1}-1)$ and retain coefficient $.9$ on $u^2$. This proves (1). $\square$
