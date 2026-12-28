# The first line of speed b in all bases from eleven onwards

**Status.** Hand proof candidate. Fix $b\ge11$ and $D=b-1$. The base range in the main result uses only inequalities. A separate lower bound for nonzero phases invokes the finite part of [UniformSpeedGap](UniformSpeedGap.md).

Use the notation of [BernoulliLines](BernoulliLines.md). The assertion works for the exact comparison, or separately for the upper comparison. One may take all phases or any minimal orbit of the stable lifts under multiplication by $2^{b^n}$ at large $n$. The coefficient is always included in the phase:
$$
              x(t)-t+a-1\equiv2^t p\pmod D.
$$
The all-phase version requires no congruence. Write
$$
     s=s_b,\qquad A_1=\lceil b/2\rceil+8,\qquad
     A_-=\lceil D/2\rceil+3 .
$$

**Theorem.** There is a least integer $g$ such that $(g,1)\in\mathcal L$, i.e. the line $bt$ is a scaled record limit from zero. We have
$$
                          1-A_-\le g\le A_1 .                      \tag{1}
$$
The line has strict support, simultaneously for **every** parameter
$$
                         2b\le p\le b^2/3 .                        \tag{2}
$$
In particular for the weight solving $\log L_\lambda/\lambda=p$ in (2), every record limit $f$ at any integer coefficient $a$ satisfies
$$
      V_\lambda(f(t_2))-V_\lambda(f(t_1))
       \le e^{\lambda(a-g)} L_\lambda
           \big(V_\lambda(t_2)-V_\lambda(t_1)\big).                \tag{3}
$$
At $a=g$ any record limit starting at zero has $f(t)\le bt$, with equality at a positive $t$ only if the whole segment through that time is the line. At $a<g$ the inequality is strict at every positive time. Thus $g$ is also the least coefficient admitting even a near hit of $bP$ by clock $P$ from $o(P)$ on unbounded powers $P$.

Both conclusions of [TwoWeights, Section 1](TwoWeights.md) apply with $U=b$. In particular there are $\eta_b,\delta_b>0$ such that at $g$, from any sufficiently large entry clock $t_0$ and height at most $\delta_b b t_0$, the entire peak through every power $S\ge t_0$ is at most $(1-\eta_b)bS$. These constants may depend on the comparison. The result has no claim that $\eta_b$ tends to one with $b$.

## 1. Excluding much faster lines

We need the following bound without phase restrictions:
$$
        (a,v)\in\mathcal L,\quad v\ge2
                    \quad\Longrightarrow\quad a>\tfrac12 b^v .      \tag{4}
$$
Here is a finite-constant version of the good-level estimate of [LinearComparison](LinearComparison.md).

Put $B=b^v$, $r=e^{-1/B}$ and $L=\sum_{d=0}^D r^d$. Call a positive integer $y$ good if
$$
          s(x)\le s(y)+vD+(y-x)/b\qquad(0\le x<y).
$$
If this fails, take a violating $x$ and the highest differing place $k$, with units numbered zero. We have $s(x)-s(y)\le Dk-1$ and $y\bmod b^k<y-x$. Hence $k>v$ and
$$
                         y\bmod b^k<bD(k-v).
$$
In the integer interval $[0,BP)$ with $P=b^h$, use the weights $r^{s(y)}$. The exceptional fraction of this mass is at most
$$
 \epsilon=\sum_{k>v}bD(k-v)L^{-k}
          =\frac{bD}{L^{v+1}(1-1/L)^2}
          \le\frac{bD}{(b-1/2)(b-3/2)^2}<\frac18 .                 \tag{5}
$$
Indeed every fixed suffix has mass fraction at most $L^{-k}$, and only $k<v+h$ can occur. Jensen's inequality gives $L\ge b e^{-D/(2B)}>b-1/2$. The final rational inequality holds at eleven and thereafter, by expanding in $b-11$.

On a positive jump of length $l$ at clock $t$, all newly passed good levels satisfy
$$
  r^{s(y)}\le r^{s(t)}
          \exp\big((a+vD-(1-1/b)l)/B\big).
$$
Multiply by $l$ and use $\max_{u\ge0}u e^{-u}=1/e$. The charge is at most
$$
               r^{s(t)}\,\frac{B}{1-1/b}\,e^{(a+vD)/B-1}.
$$
A line of slope $B$ gives a height $BP-o(P)$ by clock $P$ from an $o(P)$ entry. The initial and final intervals omitted have mass $o(L^h)$ by (2) of BernoulliLines or by covering them with two intervals of a power length. The available clocks have total mass at most $L^h$. Consequently
$$
              (1-\epsilon)L^v
                \le\frac{B}{1-1/b}\,e^{(a+vD)/B-1}.
$$
Taking logarithms and using the Jensen estimate for $L$ gives
$$
 \frac aB\ge1+\log(1-1/b)+\log(1-\epsilon)-\frac{3vD}{2B}
         >1-\frac1{10}-\frac17-\frac{30}{121}>\frac12 .
$$
Here $vD/b^v$ is largest at $v=2$ and then at $b=11$. This proves (4).

## 2. Supporting the line

Every line coefficient is at least $1-A_-$ by the unrestricted ceiling in [SpeedB, Section 1](SpeedB.md). At $A_1$, take a bounded nonnegative height at clock zero with any prescribed phase. SpeedB, part 1, gives a hit of $bP$ by $P+1$ with no previous loss. In case the hit uses the final step, the last gain is $O_b(h)$, so the peak through $P$ is at least $bP-o(P)$. This uses the lower bound in SpeedB on an **exact** trajectory and therefore gives the required path for either version of the rule.

Fix any $p$ as in (2). By (11) of BernoulliLines there must be a pair $(a,v)\in\mathcal L$ with
$$
                             a+(1-v)p\le A_1 .                     \tag{6}
$$
For $v\le0$ the left side is at least $1-A_-+2b>A_1$, since $A_-+A_1=b+11$ and $b\ge11$. For $v\ge2$ it is strictly greater than
$$
                      b^v/2-(v-1)b^2/3\ \ge\ b^2/6>A_1
$$
by (4), as is seen first for $v=2$ and then by increments. This leaves exactly $v=1$ and proves (1). The exclusion is strict throughout (2), proving support there and (3) by BernoulliLines.

At $a=g$ the difference $V_\lambda(bt)-V_\lambda(f(t))$ is nondecreasing, so if it starts at zero it cannot return to zero after any strictly positive value. At $a<g$ use the factor $e^{\lambda(a-g)}<1$ in (3). This proves the claims at a near hit and the applicability of TwoWeights. On a nonzero label one also has $g\ge2$ by UniformSpeedGap. $\square$

## 3. A bound just below the first line

For each $p$ in (2) write $r=e^{-\lambda}$, $L=L_\lambda$, so $r=L^{-1/p}$. At $a=g-k$ with $k>0$, from zero we get
$$
             V_\lambda(f(t)/b)\le r^k V_\lambda(t).
$$
In particular if $r^k<(1-r^q)/(1-r^b)$ for $1\le q<b$, then $f(1)<q$. More generally, for a displacement up to a target use the masses of the two intervals directly in (3). If a smaller supporting parameter $p$ is available it can be used here as well. Only the lower bounds for $v\le0$ in Section 2 have to be improved. For example, using [UpperDigit](UpperDigit.md) it suffices that $p>g+\lceil3b/8\rceil-1$ with $p\le b^2/3$.

## 4. Every higher power of the base

For completeness every positive integer $v\ge2$ also has a least line coefficient $g_v$, with
$$
            b^v/2<g_v\le b^v-(v-2)D-\lceil b/2\rceil .
$$
For the construction put $M=b^v$, $A=\lceil b/2\rceil$, and let $z(t+1)=F(z(t))-A$ on the invariant interval $[b+1-A,b+D-A]$ of [StationaryCycles, Section 1](../rivers/StationaryCycles.md). This interval contains every residue modulo $D$. Then
$$
       x(t)=Mt+(M-b^2)+z(t)
$$
is an exact trajectory at the displayed upper coefficient. Indeed $0\le M-b^2+z<M$ and $s(M-b^2+z)=(v-2)D+s(z)$. Its normalized phase at zero is $z(0)-A\bmod D$. This realizes the line on every prescribed orbit. The lower estimate is (4).

The whole interval $2M\le p\le3M$ supports $(g_v,v)$. Lower slopes have coefficients at least $1-A_-$ and $1-A_-+2M>M$. For $w>v$, (4) gives
$$
                g_w-(w-v)p>M(b^{w-v}/2-3(w-v))>M .
$$
Thus the conclusions of Sections 2–3 apply also to these slopes with the corresponding support interval, coefficient and ratio $L_\lambda^v$.

The theorem concerns passage from a vanishing normalized height. The next step to finite entries and infinite paths is [SupportedRecords](SupportedRecords.md). The [integer checks](verify_fast_lines.py) test (5), the support margins, digit masses and the signed transfers.
