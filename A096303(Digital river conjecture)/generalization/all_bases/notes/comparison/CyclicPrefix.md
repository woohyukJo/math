# A cyclic prefix bound for the first fast coefficient

**Status.** Hand proof with [rational checks](verify_cyclic_prefix.py). Counting the positions in an upper interval of the cycle gives a bound for the entire first width. We also reduce the loss for a moving phase by using both slopes of the integer maximum.

Fix a nonzero doubling cycle $\alpha_i$ of period $\ell$ on the circle. Set
$$
 H=\tfrac12\operatorname{avg}_i\|\alpha_i\|,\qquad
 J=H/(1+2H),\quad \lambda(x)=\operatorname{avg}_i\{x-\alpha_i\},
 \qquad\lambda=\min_x\lambda(x).
$$
Let $p_1,q_1$ be the sign endpoints after one rotation of the original mean $f_0$ in [RotationIteration](RotationIteration.md), $d_1=1+p_1-q_1$, $\delta=1-q_1$. Write $v\le.07$ for any nonnegative lower bound on the frequency of zeros in the cyclic binary expansion that are among the last two zeros immediately preceding a one. Count one zero in a run of length one.

**Theorem.** In [LatticeJump](LatticeJump.md) the two exponents satisfy
$$
 \begin{split}
 m(1)-\delta&\ge d_1,\\
 m(4/5)-\delta&\ge
     \max\{\min(.09,3\lambda/4+\lambda^2/2),\ .75v+.9v^2\}.
 \end{split}                                                       \tag{1}
$$
These inequalities are independent of the radix. In particular there is no truncation of the first term at $.1418$ as in [TwoExponents](TwoExponents.md). If $2^{16}\le b<2^{24}$, the cycle is a stable cycle modulo $D=b-1$ divided by $D$, and $P=b/\ell\ge448$, then the least first speed-$b$ coefficient over its minimal rotation orbits satisfies
$$
 \boxed{\quad
 \frac{g_*}b+q_1-1>
    \max\{d_1,\ \min(.09,3\lambda/4+\lambda^2/2),\ .75v+.9v^2\}
                   -\frac{2.42}P-\frac{40}b .\quad}                \tag{2}
$$

## 1. A binary constraint at every upper representative

For $1/2<x<1$ put $s=\Pr(1/2<\alpha_i\le x)$ and $u=1-s$. Erase the bits corresponding to $\alpha_i>x$ by replacing them by zeros. The resulting cyclic binary word $r_i$ has density $s$ of ones and **every** rotation has value at most $x$. Indeed a rotation beginning with one has not increased and its original value was at most $x$.

Start just after a minimum of the partial sums of $r_i-s$, including the empty sum. Every prefix of the repeated word then has at least $sk$ ones in its first $k$ places. By summation by parts,
$$
       s>t\quad\Longrightarrow\quad
       x\ \ge\ B(t)=\sum_{k\ge1}\frac{1+\lfloor kt\rfloor}{2^{k+1}} .
                                                                    \tag{3}
$$
For $t=a/h$, group $h$ terms at a time, increasing the numerator by $a$ on each new group. The six values we use are
$$
\begin{array}{c|rrrrrr}
 t&1/4&1/3&2/5&1/2&3/5&2/3\\\hline
 B(t)&17/30&9/14&41/62&5/6&53/62&13/14 .
\end{array}
$$
For $s>2/3$ take $k\ge3$ with $1/(k+1)\le u<1/k$. Such a $k$ exists since the original word has a zero. By (3) at $t=1-1/k$,
$$
        \eta=1-x\le\frac1{2(2^k-1)}\le\frac87 u^2.                  \tag{4}
$$
Indeed $(k+1)^2/(2(2^k-1))$ decreases from $8/7$ at three, and is below $.1$ from twelve onwards.

## 2. Estimating the integer minimum

We use the estimates of [RelativeWidth, Section 1](RelativeWidth.md), [EightRotations, Section 1](EightRotations.md) and [SignedEntrance, Section 3](../rivers/SignedEntrance.md),
$$
       H\le1/6,\quad \delta\le J,\quad d_1+\delta\le 2J\le1/4,
                      \qquad \delta<1/16 .                         \tag{5}
$$
At a representative $x$ write the terms of the minimum in LatticeJump as
$$
       M_c(x,j)=x+j-c^{-1}\log(1+x+j-\lambda(x)).
$$
Only integers with positive logarithm argument are admitted. For $c=1$ always $M_1\ge\lambda(x)$. At either exponent it suffices to check $j=0,1$ on the low side, and $j=-1,0$ on the high side. Indeed, once the logarithm argument is at least one the next difference is bounded below by $1-\tfrac54\log 2>0$.

### Low representatives

For $x<1/2$ write $u=\Pr(x<\alpha_i<1/2)$, so $\lambda(x)=x+u$. Here the mean of the cycle equals the frequency of ones by doubling. By RelativeWidth, $\lambda(x)\ge\min(2H,1/4)\ge2J$, proving the first claim. For $x\le1/4$ we also have $H\le(.5+2x)u$, by summing the geometric tail of each zero run as there.

For the second exponent the term at $j=1$ is at least $x+1-\tfrac54\log 2+\tfrac58u$. At $x\le1/4$ subtract $\delta\le(.5+2x)u$ when $u\le1/2$. For larger $u$ or $x>1/4$ subtract $1/16$. All three give more than $.09$.

At $j=0$ we have $M_{4/5}\ge x+5u/4+5u^2/8$. This suffices if $x>1/4$ or $u>1/8$. For the remainder use $J\le u/(2+2u)+2xu$ by the bound on $H$ and the derivative of $H/(1+2H)$. Thus
$$
    M_{4/5}(x,0)-\delta\ \ge\ \tfrac34(x+u)+(\tfrac14-2u)x+u^2 .
$$
This exceeds $.09$ if $z=x+u\ge1/8$. Otherwise $u\ge v$, since each of the counted low representatives exceeds $1/8$. Also
$$
      (\tfrac14-2u)x+u^2-z^2/2
          =3x^2+(\tfrac14-4z)x+z^2/2\ge0
$$
by $(4z-1/4)_+\le2z$. This proves both required estimates.

### High representatives

Now $\lambda(x)=x-s=u-\eta$, $u\ge2H$ and $u\ge v$ since $u$ is at least the fraction of zeros. In particular $J\le u/(2+2u)$. We have
$$
          M_c(x,0)=x-c^{-1}\log(1+s),\qquad
          M_c(x,-1)=x-1-c^{-1}\log s .
$$
For $s\le2/3$ take the first table column with $s\le t$. Put $X=1/2$ for the first column and take the preceding $B(t)$ for $X$ in each subsequent column. Then $x\ge X$ and the six rational logarithm checks give
$$
 X-\log(1+t)>1/4,\qquad X-1-\log t>1/4,\qquad
                   X-\tfrac54\log(1+t)>.09+1/16 .
$$
These suffice by (5), also at the second exponent for $j=-1$.

For $s>2/3$ we have $M_1(x,0)\ge 13/14-\log2+u/2>u/(1+u)\ge2J$. At $j=-1$ the same conclusion follows from
$$
   -\log(1-u)-\frac{u}{1+u}\ge
                (1/2+1/(1+u))u^2\ge5u^2/4>\eta .
$$
At the second exponent, $M_{4/5}(x,0)-\delta\ge1-\tfrac54\log2-\eta+u/8>.09$, using (4) with $k=3$ and $u\ge1/4$, or $k\ge4$. At $j=-1$ we have
$$
      M_{4/5}(x,-1)-\delta\ge .75u+u^2-\eta
                        \ge .75\lambda(x)+\lambda(x)^2/2 .
$$
The last inequality follows from $\eta\le8u^2/7$. If $u\ge1/12$, the middle expression is at least $.75u-u^2/7>.75\cdot.07+.9\cdot.07^2$. Otherwise (4) gives $\eta\le.1u^2$. This proves (1).

## 3. Charging a moving translate only once

Apply LatticeJump with $c=1$ or $4/5$, $m=\min(1/2,m(c))$. This cap preserves (1) by (5). In the proof there take
$$
                    \mu=m-(1.8\ell+4)/D .
$$
Indeed $m\ge\lambda-.03$, since the minimum of $y-1-c^{-1}\log y$ on $y>0$ is $(1+\log c)/c-1>-.03$. Thus $\mu>0$ by [BinaryWidth, (2)](BinaryWidth.md) in the stated radix range.

Use a whole period with positive total reward in (3) of LatticeJump. On any edge $R_i+|y_i-1|\le1.8$, by the same maximization as there with $c\ge.8$. In detail for $y_i\le1$ use $R_i\le y_i$, for $1<y_i\le1.5$ use $R_i\le.6$ as there, and above $1.5$ maximize $2y-1-e^{.8(y-1.5)}$. Hence $V=\sum|\epsilon_i|<1.8\ell/D$.

On this range of exponents the function $L(z)=\max_j(j-e^{c(z+j)})$ has both slopes between $-2$ and $-1/2$. Compare a maximizing index with its two neighbors to bound the magnitude between $c/(e^c-1)$ and $c/(1-e^{-c})$. Consequently
$$
                 -h+L(z-h)\le L(z)+|h|\qquad(h\in\mathbb R).
$$
Apply this with $h=\epsilon_i$ inside the reward before freezing the translate. For $Z=\max Z_i$, $Z-Z_i\le V$ gives $Z_i-\mu\ge Z-m+4/D$. The remaining loss is at most $V$ in the whole sum. By the frozen inequality (4) of LatticeJump the reward is at most $V-2\ell/D<0$, a contradiction. Thus its potential and passage argument holds with this $\mu$.

Here $A\le.6\ell+30$ in that argument. With $a=.6/P+30/b$ the relative loss satisfies
$$
  E/c\le a+6a/b+6/b^2,\qquad
      E/(c(1-E))<.61/P+32/b .
$$
For the second bound use $b\ge2^{16}$, $P\ge448$ to bound the ratio to $a$. These estimates together with the new value of $\mu$ give (2). $\square$
