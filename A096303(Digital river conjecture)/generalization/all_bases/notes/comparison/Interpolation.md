# Interpolating between speed one and speed $b$

Let $D=b-1$, $s=s_b$, and use one nonzero stable doubling cycle modulo $D$ in its given order, starting at any rotation. Let $\Lambda$ be the sign threshold of [RotationIteration](RotationIteration.md) and $\Xi$ the speed threshold of [UnitFront](UnitFront.md), evaluated on its normalized distribution. Set
$$
               \beta=\Xi+\Lambda .
$$
We take $\beta\ge\beta_0$ for a fixed $\beta_0>0$. By the bounds in [BroadRows](../rivers/BroadRows.md) and UnitFront we have $-1/8\le\Lambda\le1/6$, $0\le\Xi\le1/2$, hence $\beta\le2/3$.

Fix $0<\epsilon,\eta<1/100$ and put
$$
 A=\lceil b(-\Lambda+\epsilon)\rceil,\qquad
 B=\lceil b(\Xi+\epsilon)\rceil,\qquad W=B-A,\quad
 L=\log b,\qquad \kappa=\epsilon/20.
$$
On $0\le d\le W$ define the decreasing function
$$
 f(d)=\kappa b\exp\!\left(-L\left[(1-4\eta)\frac dW+
                                      \eta\frac{d^2}{W^2}\right]\right).
                                                                    \tag{1}
$$
In particular $f(W)=\kappa b^{3\eta}$. Write $P=b^h$, $Q=P/b$, $R=Q/b$ and $\sigma_h(x)=s(x\bmod P)+\lfloor x/P\rfloor$ for $-P\le x<P$. Use the signed lower rule
$$
 x'=x+\sigma_h(x)+a-s(t)+D m_t,\qquad m_t\in\mathbb Z_{\ge0},
       \qquad x-t+a-1\equiv d_t\pmod D,                              \tag{2}
$$
where the $d_t$ double along the chosen cycle. Stop at a first output at least $P$.

**Theorem.** For all sufficiently large $b$ depending only on $\beta_0,\epsilon,\eta$, and every $h\ge h_0$ with $h_0$ depending only on the same data, take
$$
                  a=A+p,\qquad 0\le p\le W .
$$
From any nonnegative input at a clock from zero through 30 the lower rule reaches $P$ by clock
$$
                              \boxed{\lceil f(p)\rceil Q}            \tag{3}
$$
without leaving the signed chart through its lower edge. Here $a$ is an integer. A starting height already at least $P$ needs no step. For sufficiently large nonnegative entries, for instance $x\ge 3b$, there is no prior negative step on the ordinary comparison.

The assertion on ordinary inputs follows also from [AllDepthThreshold](AllDepthThreshold.md) since the initial count is nonnegative at this height. The consequence for the ordinary comparison in the open interval between the two thresholds is a passage time in units of $Q$ of at most
$$
                b^{(\Xi-a/b)/\beta+o(1)}
$$
in the sense of arbitrarily small fixed losses in the exponent. We give the matching exclusion separately.

The proof runs by induction on the power. During a clock interval of length $Q$, whole spatial intervals of length $Q$ can be completed using the lower bound at the preceding power. The **remaining time** in that clock interval is essential. It allows travel at speed one through part of the next spatial interval. At the change of clock prefix the rest of that interval can be finished within $R$ clocks. This extra completion pays for the increase of the leading clock digit by one.

## 1. How many complete intervals fit

Here $d$ is any integer in $[0,W)$. Begin at $v=0$ or $1$, with $v\le d$. Repeat the step
$$
                       v\longmapsto v+\lceil f(d-v)\rceil             \tag{4}
$$
until $v>d$, and denote the number of steps by $N$. We have
$$
       v_{\rm end}\le d+\kappa b+1,\qquad
       N\le1+W/f(W),\qquad f(d)-f(d+N)\ge1 .                         \tag{5}
$$
For the last statement extend (1) by the same formula for $d>W$. The first two bounds follow directly from (4).

Here is a proof of the last bound including the loss from rounding. Put
$$
    \lambda(x)=-(\log f)'(x)=\frac L W(1-4\eta+2\eta x/W),
       \quad \lambda=\lambda(d),\quad q=\lambda f(d),\quad M=f(W).
$$
Throughout these estimates constants may depend on the fixed parameters. It suffices to show
$$
                           qN\ge1+c_0/L                             \tag{6}
$$
for a constant $c_0>0$. In fact $\lambda(x)\ge\lambda$ and $f(x)\ge f(d)(1-O(L/M))$ on $[d,d+N]$, where $L/M=o(1/L)$. If $q\ge2$, (6) is immediate.

Suppose $q<2$. We have
$$
       e^{-\lambda(d-1)}\le e^\lambda\frac{f(d)}{f(0)}
                          \ll q/L .
$$
In particular $\lambda(d-1)\to\infty$ uniformly in this case. On replacing $v$ by $u=d-v$ the steps run downwards, starting at $d$ or $d-1$. On each step the integral of $1/f$ over the part of that step above zero is at most $1+1/M$ since $f$ is decreasing. **The first step saves at least $c_1q$** in this bound for a constant $c_1>0$. In fact its upper end is $u=d$ or $d-1$, its length $m=\lceil f(u)\rceil$ satisfies $q\le\lambda m\le3$, and $m\le u$. On $[u-m,u]$ we have $1/f(u-y)\le e^{-\lambda y/2}/f(u)$ since $\lambda(x)\ge\lambda/2$ there. The integral is at most $(m/f(u))(1-c_1q)$ by integrating this bound, reducing $c_1$ if needed. Therefore
$$
       (1+1/M)qN\ \ge\ q\int_1^d\frac{dx}{f(x)}+c_1 q^2 .
$$
For the integral use $w=\lambda(d-x)$. Then
$$
 q\int_1^d\frac{dx}{f(x)}
  =\int_0^{\lambda(d-1)}
        \exp\!\left(-w+\frac{\eta L}{\lambda^2 W^2}w^2\right)dw
  \ \ge\ 1-O(q/L)+c_2/L .
$$
The last positive term follows on $1\le w\le2$, since $\lambda W\le L$. The loss $Cq/L$ less the saving $c_1 q^2$ is at most $C^2/(4c_1L^2)$. As $M^{-1}=o(1/L)$ this proves (6). The curvature of the exponent and the saving on the first step have different roles here.

## 2. Uniform starting comparisons

We give the height requirements explicitly in terms of the preceding arguments. All of them allow a common fixed lower cutoff $h_0\ge200$. Increase it whenever needed in this section, then keep it fixed. The elementary variable-height estimates in Sections 3–4 below apply for every $h>h_0$.

**Speed one.** At coefficients $a'$ with
$$
             -\Lambda+\epsilon/2\le a'/b\le 3/2
$$
the rule from a nonnegative start at a clock from zero through 30 attains any simple target $k b^l$, $1\le k\le b$, $l\ge h_0-2$, by its own clock. We use this assertion up to that target with signed order at least $l$ and with ordinary digits at nonnegative inputs. Indeed apply AllDepthThreshold with parameter $(1-a')/b$ and margin $\epsilon/3$, allowing a power as a single-digit target with the next exponent. If the starting count is negative, a phase at most $D/2$ occurs within $1+\lceil\log_2 D\rceil$ steps as in [RaisedCoefficient, Section 2](../rivers/RaisedCoefficient.md). At such a nonnegative input the count in $x=t+1-a'+d_t+D n_t$ is nonnegative since $t+1-a'+d_t<D$. Any preceding negative exit has depth at most $b/4$ at those clocks. In the applications the signed order is at least $h_0-2$, so the next input is positive of nonnegative count, unless already beyond target. The clock is still below $\sqrt b$. We use the signed statement only with these large orders and targets, before the possible first lower exit. All applications allow extra nonnegative multiples of $D$.

At any sufficiently large **fixed** order $h_0$, the same argument reaches $b^{h_0}$ within $O_{\epsilon,h_0}(b^{h_0-1})$ clocks. This is the finite comparison in Section 2 of AllDepthThreshold. To recall the cutoff, the limiting cost is at most $\Lambda-\epsilon/3$, below every positive sign endpoint $p_j$ there, and the cost plus one is below $q_{h_0-2}$ if $h_0$ is sufficiently large. The geometric bound there permits any larger fixed order as well. The single-strip gain is positive over the first period unless the target is reached, and over each further fixed number of periods since the extra prefix digit is bounded. Compactness gives a uniform bound on the number required. Thus the induction (3) starts at $h_0$, as $M\to\infty$ with $b$.

**Speed $b$.** We also use a lower comparison from a nonnegative input at clock zero with coefficient $a'/b\ge\Xi+\epsilon/2$, $a'\le2b$, signed order at least $h-1$, ordinary digits on positive inputs. Let $p_0$ bound the finite pivot exponents in [SpeedFront, Sections 1–2](SpeedFront.md) at this margin and take $h_0\ge2p_0+6$. The comparison attains a simple target $kQ$, $1\le k\le b$, by clock $kR+b^{p_0}$. Indeed use the signed start of [SignedFront, Section 2](SignedFront.md). At the first finite pivot the negative rule only gains nonnegative multiples of $D$ from the larger order. At higher pivots the waiting argument uses only the lower comparison. A miss at $kR$ leaves a deficit at most $b^{p_0}$. While this deficit is $1\le r\le b^{p_0}$, at clock $kR+i$, $0\le i<b^{p_0}$, we have $s(kQ-r)-s(kR+i)\ge D(h-1)-1-s(r-1)-s(i)\ge D(h-1-2p_0)-1$. Thus every step gains at least one until the hit. For fixed $b$ and sufficiently large $h$ the first gain already covers the whole deficit, giving $kR+1$. Only the longer bound is needed throughout the induction in $h$. This use of the lower argument does not require the upper coefficient cutoff of the signed table.

We will use [SpeedB, part 1](SpeedB.md) also for targets $kR$, $1\le k<b$, at coefficient at least $\lceil b/2\rceil+8$ from clock zero. There is no rotation restriction for this use. Its estimates apply uniformly here. The possible deficit at the deadline is $O(b)$ with the absolute constant of its Section 2, and the final digit gain $D(h-2)-O(b)$ recovers it at the next step, since $h_0\ge200$.

## 3. Waiting at a full level

We work below $P$ at order $h>h_0$. A period begins at $uQ$ and its clock grid has spacing $R$. Write $Y=iQ$ for a full level, $1\le i<b$. Suppose the level has been reached between $uQ$ and $uQ+vR$, where $0\le u<b$, $1\le v<b$, and
$$
                       a+i-u-v\ge -b/5.                              \tag{7}
$$
Then, unless the final target is reached, $x\ge Y$ at $uQ+vR$ or within 30 clocks thereafter. The assertion concerns the first such restart at or after the prescribed clock.

At any fall back below $Y$ the deficit $r=Y-1-x$ enters below $K=D(h-1)+3b$ by the clock cost. Until a return or the prescribed clock it obeys
$$
 r'\le F(r)-D-(a+i-u-v)-s(uQ+vR-1-t) .
$$
Indeed $s(Y-1-r)=i-1+D(h-1)-s(r)$ for $r<Q$, and the remaining clock prefix in the complement on the $Q$-cell is $b-v$. In particular the reverse coefficient is at most $-0.79b$ for large bases.

Here is a uniform bound $r\le9K$. Put $l=\lceil\log_b K\rceil$. Round $K$ up to a multiple of $b^{l-1}$ if its multiplier can be at most $\lceil b/8\rceil$, and otherwise use $b^l$. The pivot is at most $8K$ with digit sum at most $\lceil b/8\rceil$. Above it the excess has coefficient at most $-0.65 b$ by subadditivity. Its crossing floor may be taken as $Dl$ by the digit bound below the pivot. For $l\le6$ the ceiling $7b+\lfloor b/2\rfloor$ is invariant, by bounding the digit sum below $7b$ by $D+6$ and from there to the ceiling by $7+\lfloor b/2\rfloor$. For $l\ge7$ use [SpeedB, Section 1](SpeedB.md), giving a peak at most $3bDl<K$. Both bounds are below $K$ since $h>h_0$. This proves the claimed bound and justifies $r<Q$.

At the prescribed clock and up to 29 further clocks the continued deficit has
$$
 r'\le F(r)+1-D(h-1)-(a+i-u-v)+s(j)
$$
with $j$ the number of further clocks. Each step until recovery decreases it by at least $D(h-1)/2$, since $s(r)\le D(1+\log_b(1+9K))\le D(h-1)/4$. This proves the assertion including its uniformity. Extra boosts in (2) only improve the deficit estimates.

## 4. Completing one more interval at the clock carry

Let $iQ$ be available at $uQ+vR$ or by 30 clocks later, with $1\le i<b$, $1\le v<0.8b$ and
$$
            A-\kappa b-1\le a'=a+i-u-v\le A+o(b).                  \tag{8}
$$
The $o(b)$ here will be bounded by $1+W/f(W)$. On the excess over $iQ$, with clock beginning at $uQ+vR$, we can use the lower rule with coefficient $a'$. Indeed the position adds its prefix $i$ exactly up to $(i+1)Q$, including the signed order $h-1$ if the excess becomes negative. The clock cost increases by at most $u+v$, with any saving a multiple of $D$. The normalized phase at the new coefficient is unchanged apart from the rotation of the time origin.

Apply the speed-one assertion of Section 2 to reach
$$
                          Y=iQ+(b-v)R
$$
by $(u+1)Q$. We show that at that clock $x\ge Y-R$ unless already stopped. On any fall the deficit $r=Y-1-x$ enters below $K=D(h-1)+3b$. At subsequent inputs $t$ before $(u+1)Q$, while still below $Y$,
$$
                   r'\le F(r)-a'-s((u+1)Q-1-t).                    \tag{9}
$$
Indeed $s(Y-1-r)=i+b-v-1+D(h-2)-s(r)$ for $r<R$, while $s(t)=u+D(h-1)-s((u+1)Q-1-t)$. The phase in (9), namely $r-((u+1)Q-1-t)-a'+1$, is the negative of the original one. So [AllDepthThreshold, Section 3, (6)](AllDepthThreshold.md) with $\delta=1-a'$ and fixed margin $\epsilon/3$ gives peak below $b^{l+2}$ for
$$
                  l=\max(h_*,\lceil\log_b K\rceil),
$$
where $h_*$ is the fixed order required there. We took $h_0$ sufficiently large that $b^{l+2}<R$ for every $h>h_0$. This proves the bound by first crossing, including repeated returns to $Y$.

Now at $(u+1)Q$ use the spatial pivot $Y-R$. Until $(i+1)Q$ its excess has coefficient
$$
                         a+i+b-v-1-(u+1)=a'+b-2
$$
on the local clock. This is above $\lceil b/2\rceil+8$, since $A/b\ge-1/6+\epsilon$. The remaining distance is $(v+1)R$. By SpeedB, part 1, from nonnegative excess the target is attained by local time $(v+1)R/b+1<R$. If already at the target at the start, just use that attainment instead. Thus **one additional level** is available by $(u+1)Q+R$. If it is below $P$, Section 3 at $u+1,v=1,i+1$ gives the next restart, provided (7) holds there. All charts above apply up to a first hit of $P$.

## 5. The induction

Assume the theorem holds at height $h-1$, for every allowed coefficient. At a new period with index $u$ keep the number $i$ of complete spatial intervals and put
$$
                              d=p+i-u.
$$
The start has $x\ge iQ$ at clock $uQ+v_0 R$ or by 30 clocks later, with $v_0=0$ in the initial period $u=i=0$ and $v_0=1$ thereafter. We start with $d=p$. Stop immediately when $P$ has been reached.

If $d\ge W$, take the excess over $iQ$ at the actual starting clock. Removing that clock costs at most $u+v_0+30$ in digit sum. Thus the coefficient for this excess is at least $A+d-v_0-30\ge B-31$ and at most $a+i\le 2b$ for large $b$. Here take the actual coefficient after subtracting the digit sum of the starting clock, so the phase rule holds. The negative rule has signed order $h-1$ or larger and the spatial prefix adds exactly up to $P$, since $i$ is a single digit. Apply the speed-$b$ assertion of Section 2 to reach $(b-i)Q$ in the translated coordinates within $(b-i)R+b^{p_0}$ further clocks. The finish is before $(u+3)Q$ since $R+30+b^{p_0}<Q$.

If $d<W$, schedule (4) with this $d$ **kept fixed throughout this period**. Suppose $j$ complete steps of (4) have been used and $v\le d$. The next position target is $(i+j+1)Q$. From the restart at $(i+j)Q$ the comparison at order $h-1$ has coefficient
$$
                 a+i+j-u-v=A+d+j-v .
$$
As always, remove the scheduled clock $uQ+vR$, keeping a possible starting delay of up to 30. Both the phase and the signed lower rule are preserved. For zero spatial prefix the actual negative digit has one extra $D$ over the local one. We have $0\le d+j-v\le d<W$ since each earlier step costs at least one. By induction and monotonicity of $f$ the target is reached within $\lceil f(d-v)\rceil R$ clocks from the scheduled origin. If already above the target the same scheduling works. At the new grid clock $v'$ we have
$$
                   a+i+j+1-u-v'\ge A-\kappa b-1
$$
by (5). Use Section 3 to restart. The grid remains strictly within the period since $v'\le W+\kappa b+1<0.8b$.

After the $N$ steps, unless finished, the spatial index is $i+N$ and $d<v_{\rm end}\le d+\kappa b+1$. Hence (8) holds for $i+N$ since
$$
                a+i+N-u-v_{\rm end}=A+d+N-v_{\rm end}.
$$
Section 4 gives the extra level. With the new period and spatial index the new parameter is exactly
$$
                 p+(i+N+1)-(u+1)=d+N .
$$
It is at least one, so $v_0=1$ is allowed at the next start and the required (7) there holds. This explains the importance of the extra level. Without it, periods with $N=1$ need not improve the parameter at all.

By (5) each complete period in this procedure decreases $f$ by at least one. At the beginning of a period with $d<W$ we have $u\le f(p)-f(W)$. Thus if $d$ first reaches $W$ or higher, its period index is at most $f(p)-f(W)+1$, except for the immediate finish starting at $p=W$. The comparisons use only $u+1<b$ and all this time fits in (3) since $f(W)\to\infty$. If the target is attained during a period, including in the extra completion, the same bound suffices. The lower edge is protected on the subintervals by induction or the starting comparisons of Section 2, and in the waits by Sections 3–4. This completes the induction. $\square$

The [integer checks](verify_interpolation.py) test the two different waiting coefficients and phases against ordinary digit sums and the scheduling inequalities, including the extra interval. They are independent of the asymptotic proof of (5).
