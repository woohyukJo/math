# Excluding the central part of a physical hold window

Use a sufficiently large base $b$, $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$ and $F(x)=x+s(x)$. Take one nonzero label $\mathcal R$ of the map $T_e=F+e$ on $x\ge0$, $e\ge0$, $x+e>0$. This is a doubling cycle of $x+e\bmod m$ of period $\ell\ge b^{3/4}$. On the negative stable lift of the label modulo $D$ write
$$
           \ell=G u,\qquad G\mid b^\infty,\qquad (u,b)=1 .
$$
The primes of $G$ divide $b$. Use $\sigma$ for doubling and $\mathcal P_i$ for the $G$ orbits under $\sigma^G$, each of size $u$, with $\sigma\mathcal P_i=\mathcal P_{i+1}$. Write $c_i$ for the first exact unit coefficient of $\mathcal P_i$, $g_i$ for its first exact speed-$b$ coefficient and $a_0,C,\Delta=C-a_0$ for the full-cycle data of [TwoSlopes](TwoSlopes.md).

Take an outer height $r$, with
$$
         P=b^r,\qquad Q=P/b,\qquad R=P/b^2,\qquad
                K=\beta b/\log b,\quad\beta=\Xi+\Lambda .
$$
Use the actual physical blocks of width $P^2$ of TwoSlopes, reading coefficients $C+j$ from $j_*=\lfloor0.88K\rfloor$ down to zero. Suppose an entrance as there fails to visit the early table in block zero. For the blocks in
$$
            I_1=[0.73K,0.77K],\qquad I_2=[0.43K,0.47K]
$$
the input clock $t_j$ of the unique hold and the terminal depth $w_j$ satisfy
$$
  (q-2)Q<t_j<qQ,\qquad q=j+C-c_i,\qquad w_j\asymp KQ,                \tag{1}
$$
where $i$ is the orbit index **after** that hold. This index advances by one as $j$ decreases. Until the hold the depth is nonnegative and below $P$. A hold uses one physical update but retains the clock, subtracting $P$ from the tentative new depth. These assertions are [TwoSlopes, Section 1](TwoSlopes.md).

**Theorem (hand proof candidate).** There are arbitrarily large intervals of consecutive outer heights $r$, of length at least a fixed positive fraction of their starting point at this base, on which every such failure must satisfy, at all but $O(1)$ of the indicated indices,
$$
\boxed{\quad
 \begin{array}{ll}
       (q-2)Q<t_j<(q-2)Q+(c_i-a_0+3)R, &\text{or}\\
       (q-1)Q-R<t_j<(q-1)Q+R/b+(r-1)^4 .&
 \end{array}\quad}                                                  \tag{2}
$$
The implicit constant in the count is absolute. If $G=o(b)$ along a family, no indices need be excepted in that family for sufficiently large bases. Both windows require a fast passage just below the target, on the orbit before the hold. In particular, a width close to one whole period $Q$ in (1) can be eliminated even when the first unit coefficients are many integers below $C$.

The intervals can contain programmable heights for a full merger of the table at zero. The requirement of reaching that table at such a height is still open. [FastReduction](FastReduction.md) states the resulting condition on just the fast comparisons.

## 1. Choosing the two inner heights

Write $M=b^h$. For each of the orbits we need both of the following properties.

1. $h$ is regular in [PositiveWraps](PositiveWraps.md), for the smaller range of leading digits there.
2. $h+1$ belongs to one of the intervals (6) of PositiveWraps at some regular height $h'$ for the same orbit.

There are arbitrarily large $h$ satisfying these two requirements on all but $O(G/b)$ orbits, with an absolute constant. In fact the sum over orbits of the counts of irregular heights up to $X$ is $O(GX/b)$ for all sufficiently large $X$ at this base. Choose arbitrarily large $h'$ at which at most $O(G/b)$ orbits are irregular. Put $N=b^{h'}$. The union of candidates for $h+1$ in (6) there is independent of the orbit and has at least $10^{-5}N$ integers below $N$. Averaging the irregularity count up to $N$ over these candidates shifted down by one gives the required $h$. This uses the absolute width proved there. Positive density on two unrelated scales by itself would not justify the intersection.

At such an $h$ fix, for example, $k=\lceil0.30b\rceil$, and take **all** $r$ with
$$
          0.008M\le L=Dh+k+kM-Dr\le0.009M .                        \tag{3}
$$
These are the intervals in the theorem, since $M\asymp_b r$. Exclude also the cyclic successors of the orbits irregular at $h$, as needed in Section 3. At a fixed $b$ all finitely many height cutoffs can be imposed simultaneously. Among the $O(K)$ block indices in (1), the excluded orbits account for at most
$$
                      O\big((G/b)(1+K/G)\big)=O(1)
$$
occurrences by the cyclic advance. Work at a remaining index, abbreviating $c=c_i$. In particular $c+1\le C$ by the necessary condition $C-c>0$ in TwoSlopes.

## 2. An interval with a simultaneous power lift

With $B=bM=b^{h+1}$ consider every ordinary start at clock zero of coefficient $c+1$ with the given normalized phase on $\mathcal P_i$ in
$$
                          3M\le v\le 2b^{1-1/50}M .                \tag{4}
$$
The following two properties hold for all such $v$:

* the ordinary trajectory stays nonnegative forever,
* the ordinary launch at $c$ from $Q+v$ is successful, meaning that it stays nonnegative forever and has speed one.

First, all these $c+1$ trajectories agree by clock $B$ within each phase, with no previous negative output. We detail the use of [MiddleLaunches](../comparison/MiddleLaunches.md), since that note states its result at $c$ itself. Remove $2M$ in position until the first attainment of $B$. The lower test at $c+3$ forces this attainment by $(b-2)M+1$, with the required nonnegativity of the translated trajectory. Indeed $c+3\le C+2$. Up to $C$ use [FiniteTracking, Section 5](../comparison/FiniteTracking.md) and its signed deadline test, since the finite lower endpoint is at most $c$. Above $C$ use [RaisedCoefficient, Section 2](RaisedCoefficient.md). The initial translated height is at least $M$.

The upper endpoint in (4) is $o_b(K)M$. Thus the lower time estimate of [UniformHarmonic](../comparison/UniformHarmonic.md) rules out attainment before $(c-a_0+3)M$. The nonnegative excess after attainment has coefficient at most $a_0-1$ on removing this time prefix. Its entry is $O_b(h)$ and its peak is $O_b(h)$. A negative deficit is also $O_b(h)$ by complementation at $B$, as in MiddleLaunches, Section 2. In the final $M$ clocks remove $B$ in position and $B-M$ in time. Use signed order $h+1$ at coefficient $a=c+2-D$, with $a<a_0$ and $a+D=c+2<1.24b$. Property 2 of Section 1 and [PositiveWraps, Section 4](PositiveWraps.md) give agreement at $B$, with size $B+O_b(h)$ in original coordinates. All phase rotations are by multiples of $M$ and preserve $\mathcal P_i$.

By [PowerLift, (2)–(3)](../comparison/PowerLift.md) at least one input on each such progression in (4) has both required properties, with prefix $Q$ since $Q/B\to\infty$. Through the common observation every unprefixed trajectory stays below $2B$ by the preceding proof. Thus the one-digit prefix $Q$ adds exactly for the launches at $c$ through this observation. They too agree at this time, so both properties follow for every input in (4).

## 3. The one-clock correction on the physical path

Suppose the hold is in the closed interval
$$
           (q-2)Q+(c-a_0+3)R\ \le\ t_j\ \le\ (q-1)Q-R .            \tag{5}
$$
Use clock origin $(q-2)Q$. At $t=t_j-(q-2)Q$ the post-hold position $z$ is nonnegative of size $O_b(r)$. For the remaining inputs through local time $Q-1$ the exact rule with $a=c+2$ is
$$
  \begin{array}{ll}
    z'=F(z)+a-s(t),&z\ge0,\\
    z'=z+Dr+a-s(-1-z)-s(t+1),&z<0 .
  \end{array}                                                       \tag{6}
$$
Indeed this is [RaisedCoefficient, (3)](RaisedCoefficient.md) with the time prefix removed, also at $t=Q-1$ since $q<b$. No other hold occurs. The phase is $z-t+a-1$ on the stable cycle, with the orbit for the parameter after the hold.

Up to clock $Q$ the positive part is $O_b(r)$, since removing the extra prefix $(c-a_0+3)R$ on each nonnegative run gives coefficient $a_0-1$. Use [GrowthEquivalence](../comparison/GrowthEquivalence.md) from any fresh entry. Every negative deficit $-1-z$ through time $Q-1$ is at most $Dr+o_r(r)$. It enters at most at $D(r-1)+O_b(1)$ and its reverse coefficient is $-a-D$ with clock $Q-1-(t+1)$ on steps through $Q-2$. Use [AnyStride, (2)](../comparison/AnyStride.md).

Put $Y=kM$. We apply the smaller-width case of PositiveWraps to
$$
                     w=Y+z(t),\qquad \text{clock }t+1 .
$$
For $v=\lfloor0.01b\rfloor,\ldots,0$ use the $M$ inputs with
$$
     t+1=UM+i',\quad U=b^{r-1-h}-1-v,\quad 0\le i'<M .
$$
These blocks fit because (5) leaves at least $R$ steps. The initial $w$ is at least $L-Dh-k-o_r(r)>0.006M$ by (3). It is at most $Y+2Dh$: in the last $r$ clocks before this origin both costs $s(t),s(t+1)$ are $Dr-O_b(\log r)$, so a nonnegative string from size $O_b(r)$ ends within boundedly many steps. Each new nonnegative input is $O_b(\log r)$ and immediately falls. The costs on the last fixed number of inputs before the origin are $Dr-O_b(1)$ by complementation below $Q$. This proves the upper bound.

Since $s(U)=D(r-1-h)-v$, put
$$
         A=Dr-Dh-k+1+a-s(U)=b+c+2-k+v .                            \tag{7}
$$
For $0\le w<Y$, complementation gives $s(-1-z)=k-1+Dh-s(w)$ and hence the ordinary line of PositiveWraps at clock $i'$. For $w\ge Y$ the time cost in (6) is $s(UM+i'-1)$. If $i'>0$ this gives the wrap $F(w-Y)+A-1+L-s(i'-1)$. If $i'=0$ we have $b\nmid U$, so $s(UM-1)=s(U)-1+Dh$ and the wrap is $F(w-Y)+A+L-Dh$. The phase $w-i'+A-1$ agrees with $z-t+a-1$. Its initial shift is by $UM-1$ in the original clock, so **one orbit correction** is needed as detailed below.

The range in (7) lies inside $[0.52b,0.72b]$ for all sufficiently large bases. Indeed $c/b=-\Lambda+o_b(1)$, with $0<\Lambda\le1/6$ bounded away from zero on long labels by [HalfCell, Section 1](HalfCell.md). PositiveWraps, (2), now supplies the bound
$$
                        4M\le Y+z(Q-1)\le b^{1-1/50}M .
$$
In particular $z(Q-1)<0$, since $Y=kM$. The last step in (6) uses the negative formula, with $s(Q)=1$, and gives exactly
$$
                  z(Q)=F(Y+z(Q-1))-L+c+2 .                         \tag{8}
$$
This is in (4) for sufficiently large $b$ and then sufficiently large $h$.

**Orbit bookkeeping.** The signed trajectory in (6) has normalized parameter in $\mathcal P_i$. Its value at the first $t=UM-1$ has phase in $\mathcal P_{i-1}$, because $G\mid M$. All origins of the blocks in (7) use this preceding orbit, while (8) is back in $\mathcal P_i$ since $G\mid Q$. Thus property 1 of Section 1 is needed on $\mathcal P_{i-1}$, and property 2 on $\mathcal P_i$. This accounts for the extra cyclic successors excluded in Section 1. All orbit statements concern stable phases, so the inverse rotation is well defined.

## 4. Exclusion on the remaining ordinary segment

From $z(Q)$ the clock origin is $(q-1)Q$ in the physical block. The remaining rule while nonnegative is ordinary at $c+1$, with horizon $dQ$, $d=b-q+1$. It remains nonnegative by Section 2 and there is no further hold. Moreover the values stay below $(b-1)Q$. Otherwise the final depth would be at least $(b-1)Q-o_r(P)$ by the complement below $P$ and AnyStride, contradicting $w_j\asymp KQ$ since $K=o_b(b)$.

Consequently the ordinary launch from $Q+z(Q)$ at $c$ is the same path with the prefix $Q$ added throughout these remaining steps. Section 2 supplies success, so [PowerLift, (5)](../comparison/PowerLift.md) gives
$$
                   w_j\ge(d-1)Q-O_b(r^3).
$$
Here $d/b\to1$ and $w_j/P\to0$ in the large-base estimates. This is impossible, excluding (5).

For $t_j\ge(q-1)Q$ the bound of [SuccessiveTests, (6)](../comparison/SuccessiveTests.md) gives the upper edge of the second window in (2) at **all** large heights. Together with (1) this proves the theorem. $\square$

[The integer checks](verify_positive_wraps.py) cover the shifted negative update, the special carry at $i'=0$, the one-orbit correction and the last step (8). The theorem is a restriction on physical failures. It leaves the two short windows displayed in (2).
