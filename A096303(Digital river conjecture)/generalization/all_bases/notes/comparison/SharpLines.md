# The exact unrestricted coefficient for each positive power speed

**Status.** Hand proof candidate with a short rational certificate for inequalities at small parameters. No restriction on the growth of the radix. The result concerns the comparison without any prescribed residue, and gives a lower bound when phases are prescribed.

Let $b\ge2$, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$. For integers $v\ge1$ set $B=b^v$ and
$$
                               a_B=B-vD .
$$

**Theorem.** In the unrestricted comparison on increasing unit clocks the least integer coefficient for the limiting line $Bt$ is exactly
$$
                          \boxed{b^v-v(b-1)} .                       \tag{1}
$$
This holds separately for equality and the upper inequality. In fact at $a_B$ the infinite exact path $x(t)=Bt+B-1$ works. At $a\le a_B-1$ no nonnegative portion of
$$
                   x(t+1)\le F(x(t))+a-s(t)
$$
can reach $BP-o(P)$ in $P$ consecutive steps from $o(P)$, on unbounded powers $P=b^h$ at fixed $b,v$. The nonnegative initial clock can be arbitrary.

The example has **zero phase** since $x(t)-t+a_B-1\equiv0\bmod D$. The negative assertion uses no constraints at all on the phases, even after a strict inequality step. It strengthens [FastLines, (4)](FastLines.md) and addresses the scale where a loss of one unit matters. The main estimate puts the cost of a spatial row at its **rightmost integer**, with a correction at rows adjacent to large carries.

## 1. A nondecreasing cost

Use $r=e^{-1/B}$, $L=\sum_{j=0}^D r^j$ unless specified otherwise. Starting with $C(0)=0$, set
$$
              C(y)=\min_{0\le x<y}\{C(x)+r^{s(x)+a_B-(y-x)}\}.
$$
Then $C$ is nondecreasing, since every old candidate costs more at the next argument and the new candidate is at least the previous minimum. Every allowed step at $a\le a_B-1$ has
$$
                        C(x')-C(x)\le r\,r^{s(t)} .
$$
For a positive step this follows by the displayed minimum. The other steps use monotonicity. The sum of $r^{s(t)}$ on any $P$ consecutive clocks is at most $L^h$, by reducing to the low $h$ places. Also $C(y+1)-C(y)\le r^{s(y)+a_B-1}$. On intervals of length $o(P)$ the resulting cost is $o(L^h)$ by covering with at most two intervals of a power length. It therefore suffices to prove
$$
                    C(BP-1)\ge(1-\epsilon)L^h,
                        \qquad \epsilon<1-r                         \tag{2}
$$
with a positive margin independent of $h$.

## 2. A potential on each row

Put $p_q=r^{s(q)}$ for row index $q\ge0$ and $K=29/20$. Use
$$
 \begin{split}
  \beta_q&=\tfrac12\big(\min(K,p_{q+1}/p_q)-1\big)_+^2,\\
  w_q&=\min\left((1-\beta_q)p_q,\
                     \min_{1\le i\le q}K e^{i-1}p_{q-i}\right).
 \end{split}                                                       \tag{3}
$$
The empty minimum is infinite. In the row $x=(q+1)B-1-u$, $0\le u<B$, set
$$
                V(x)=\sum_{i<q}w_i-p_q\phi(u),\qquad
                           \phi(u)=u/(rB).
$$
We claim $V\le C$. It is enough that $V(0)\le0$ and every positive jump $x\to y=(q+d+1)B-1-z$ satisfies
$$
   \frac{V(y)-V(x)}{p_q}
               \le \exp\big(d-1+(u-z+s(u))/B\big).                  \tag{4}
$$
Indeed $s(x)=s(q)+vD-s(u)$, so the right side times $p_q$ is exactly the jump cost. Induct in $y$. No monotonicity of $V$ itself is needed.

For $d=0$ take $l=(u-z)/B>0$. The left side is $l/r$, and $l\le e^{l-1}$, $s(u)\ge1$ suffice. For all other cases use
$$
       \phi(u)\le (u+s(u))/B,
       \qquad
       p_{q+d}\phi(z)\ge w_{q+d-1}z/B .
$$
The first follows from $(B-1)(e^{1/B}-1)<1$ and the second from $p_{j+1}\ge r p_j$. At $d=1$ the left side is at most $1+(u+s(u)-z)/B$, proving (4).

For $d\ge2$ it suffices to set $u=0$ in (4), since the right side at zero is at least one and its increase pays $\phi(u)$. Put $t=1-z/B\in(0,1]$. If $d=2$, the left side at zero is at most
$$
        1-\beta_q+\min(K,p_{q+1}/p_q)t
                  \le 1+t+t^2/2\le e^t .
$$
This is the reason for the quadratic correction in (3). At $d\ge3$ set $j=d-2\ge1$. The caps on $w_{q+i}$ give at most
$$
                 1+K\frac{e^j-1}{e-1}+K e^j t .
$$
Divide by $e^j$. The constant part is at most
$$
      \frac K{e-1}+\frac1e\left(1-\frac K{e-1}\right)
         <0.902<0.911<K(1-\log K)=\min_{t\ge0}(e^t-Kt).
$$
For example $2.71828<e<2.71829$ and $\log(1.45)<0.3716$ suffice, from the exponential series. This proves (4).

## 3. Losses at carries

At the last point of the $P$th row we have $V(BP-1)=\sum_{q<P}w_q$. For $k\ge1$ put
$$
 \begin{split}
    \beta(k)&=\tfrac12\big(\min(K,r^{1-Dk})-1\big)_+^2,\\
    E_k&=r^{Dk}\beta(k)+
                 \sum_{u=0}^{k-1}\big(r^{s(u)}-K e^u r^{Dk-1}\big)_+ .
 \end{split}
$$
Then
$$
     \frac1{L^h}\sum_{q<P}(p_q-w_q)
               \le \epsilon=\sum_{k\ge1}\frac{E_k}{L^k}.            \tag{5}
$$

For the first correction, $k=\nu_b(q+1)$ gives $p_{q+1}/p_q=r^{1-Dk}$. Only $k\ge1$ contributes. The low $k$ places are all maximal, giving total weight fraction at most $r^{Dk}/L^k$. This includes the very last row.

For the other correction take an earlier row $q-i$ and the highest differing place $k$ from $q$. Write $u=q\bmod b^k$, $j=\lfloor q/b^k\rfloor$. Then $i\ge u+1$ and $s(q-i)\le s(j)+Dk-1$, since the digit at $k$ drops and higher digits agree. Hence
$$
       p_q-K e^{i-1}p_{q-i}\le
                   r^{s(j)}\big(r^{s(u)}-K e^u r^{Dk-1}\big).
$$
This is nonpositive for $k=0$ and also for $u\ge k$ since $D/B<1$. Taking a maximum over $i$ does not multiply this bound by the number of earlier rows. Sum the positive parts over the possible $k,u$ and all prefixes to get (5).

## 4. Strict margins

Here are unbounded parameter ranges for which $B\epsilon<B(1-r)$ follows by direct inequalities.

**First power, $b\ge64$.** We have $L=(1-e^{-1})/(1-r)>0.63 b$. In the first term of $E_k$, $\beta(k)<0.102$ and $r^D/L\le1/b$. In the second part the $k=1$ summand is at most $1-K/e$ and each remaining $k$ costs at most $k$. Consequently
$$
       b\epsilon\le 0.102\,\frac b{b-1}
          +\frac bL\big(1-K/e+(1-1/L)^{-2}-1\big)
                  <0.94<1-\frac1{2b}\le b(1-r).
$$
For the strict bound one can substitute $b/L<1/0.63$, $1/L<1/(64\cdot0.63)$ and $e<2.72$.

**Higher powers, $b\ge6$.** Put $B\ge b^2$. Since $x\mapsto\min(K,e^x)$ has Lipschitz constant $K$ and $r^D/L\le1/b$, the first part of $B\epsilon$ is at most
$$
             \frac{K^2D^2}{2B}\sum_{k\ge1}\frac{k^2}{b^k} .
$$
The second part has no term unless $Dk/B>\log K$. In particular $k\ge3$, since $2D/B\le10/36$. Each positive part is at most $1-r^{Dk-1}\le Dk/B$. Thus, using $L>b-1/2$ as in FastLines,
$$
    B\epsilon\le 1.06\sum_{k\ge1}\frac{k^2}{6^k}
             + \sum_{k\ge3} k^2(2/11)^{k-1}<0.8\le B(1-r).
$$

**Higher powers, $2\le b\le5$, $B\ge256$.** Now $k\ge22$ is necessary in the second part since $\log K>1/3$. We have $1/L<0.51$ by $L\ge1+r$. The same two bounds give
$$
          B\epsilon\le 1.06\cdot16\cdot6/256
                          +4\sum_{k\ge22}k^2 (0.51)^k<1/2 .
$$

**Remaining inequalities in (5).** For $v=1$, $4\le b<64$ and for $2\le b\le5$, $v\ge2$, $B<256$, the [rational certificate](verify_sharp_lines.py) uses the first 43 terms in (5) and the bound $E_k\le1+k$ thereafter. It encloses $r$ using the exponential series through degree 15 with outward rounding, and bounds the base of $e^u$ from below by $2.718281$. The smallest certified value of $B(1-r-\epsilon)$ among the 74 tests is greater than $0.0156$. This establishes (2) in all these cases.

## 5. The two smallest first powers

For $b=2,3$, $v=1$ we use the same cost argument of Section 1 at $r=1/2$ and $a_B=1$. Write $\widehat C=2C$, so the jump cost is $2^{y-x-s(x)}$ and it suffices that $\widehat C(b^{h+1}-1)/L^h$ stay strictly above one. Write $B_k=\widehat C(b^k-1)$. We give the precise tail bound used by the certificate.

For $N=j b^k$, $1\le j<b$, and $0\le t<b^k$, one has
$$
            \widehat C(N+t)\ge\widehat C(N-1)
                             +r^j(\widehat C(t)-2Dk).
$$
Induct in $t$. A jump from $N+u$ uses the induction hypothesis and digit addition. For a jump from $x<N$, its cost less the cost to $N-1$ is at least
$$
                      r^{j+Dk-2}(r^{-t}-r),
$$
using $s(x)\le j-1+Dk$ and $N-x\ge1$. If $x=N-1$ use zero for the cost to that same point, which only strengthens the inequality. The bound after division by $r^j$ is at least $\widehat C(t)-2Dk$, since $\widehat C(t)\le2t$ by unit jumps and $4\cdot2^{-Dk}(2^t-1/2)\ge2(t-Dk)$ for $t\ge Dk$. This proves the claim.

Joining the rows gives $B_{k+1}\ge L B_k-(L-1)2Dk$. Thus for every $h\ge10$,
$$
       B_{h+1}/L^h\ge
          \big(B_{11}-2D(11+1/(L-1))\big)/L^{10}.
$$
The same certificate computes this last lower bound by the defining minimum at order eleven. It exceeds $1.201$ and $1.075$ respectively. This finishes the proof of the integer exclusion. The equality example follows from $s(Bt+B-1)=s(t)+vD$. $\square$

## 6. Phase-restricted consequences

For $b\ge4$ and $v\ge2$ the least line coefficient on any minimal stable orbit satisfies
$$
       B-vD\le g_v\le B-(v-2)D-\lceil b/2\rceil .
$$
The upper construction is [FastLines, Section 4](FastLines.md), using the invariant interval of [StationaryCycles](../rivers/StationaryCycles.md). The uncertainty is at most $2D-\lceil b/2\rceil$ **independent of $v$**. For $b\ge11$ the main usefulness at speed $b$ is the enlarged interval of supporting parameters in [BernoulliLines](BernoulliLines.md). One can now take the upper endpoint of that interval to be $b^2-2D-g_1$ for the first line of slope $b$, since $b^w-wD-g_1\ge(w-1)(b^2-2D-g_1)$ for every $w\ge2$ by increments. The integer calculation does not determine $g_1$ on a nonzero label.
