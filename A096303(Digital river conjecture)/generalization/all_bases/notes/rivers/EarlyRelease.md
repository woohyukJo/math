# Earlier holds when the common coefficient is up to three units higher

**Status.** Conditional hand proof at $b\ge128$. This gives a range in which the residual event of [BothSpeeds](BothSpeeds.md) need not be tested. It uses a higher reset than [NestedHolds](NestedHolds.md). The state at the last small clock is forced to a spatial power. After the physical correction the next input is a prescribed fraction of that power. This avoids needing an asymptotic interpolation between the two speeds.

Let $D=b-1=2^\alpha m_0$, with $m_0$ odd. Take $F(x)=x+s_b(x)$, $s=s_b$, and the physical map $T_e(x)=F(x)+e$ on nonnegative inputs with $x+e>0$. On the negative stable lift of a nonzero doubling label of $x+e\bmod m_0$ use $\sigma$ for doubling. Write $\mathcal P_i$ for the minimal rotation orbits of the lift, indexed in doubling order. Use the exact finite-peak thresholds $c_i$ and first fast coefficients $g_i$ as in [LaunchRectangles](LaunchRectangles.md), and $c=\min c_i$.

## 1. A meeting criterion

Take the following assumptions.
$$
 \begin{gathered}
         b\ge128,\qquad 0.32b\le g_i-c\le0.38b\quad\text{for all }i,\\
       \max_i c_i\le C\le\min(c+3,\lceil b/3\rceil),\qquad
       \text{the common early condition holds at } C .                \tag{1}
 \end{gathered}
$$
This is the common launch test of [WeightedBridge, Section 1](WeightedBridge.md). Put $\Delta=C-c$. Take any $N$ allowed by LaunchRectangles with width five. For example $N=3$ always works, with weight $0.93$ since
$$
    \frac{0.93^{41}}{1-0.93}<1,\qquad
                           0.93^{-7}+0.93^{128}<1+0.93^5 .
$$
The remaining margin $c+D-1\ge\lceil b/2\rceil+8$ follows from UpperDigit. By [UnitWeights](../comparison/UnitWeights.md) there is a first coefficient $a_i\in[c_i,C]$ admitting a unit line on each orbit, with the supported table there.

In every $N$ successive indices in cyclic order require at least one $i$ with $a_i=C$, or with the following two phase conditions:
$$
 \begin{split}
   \mathcal P_{i-2}&\cap[g_{i-1}+1,(D+g_{i-1}-1)/2)\ne\varnothing ,\\
   \mathcal P_{i-1}&\cap[g_i+4,(D+g_i-1)/2)\ne\varnothing .           \tag{2}
 \end{split}
$$
When there are at most $N$ orbits just one such index anywhere suffices. In the first line any other proof that all sufficiently large clock-zero launches succeed at $g_{i-1}$ can be substituted.

**Theorem.** Under these hypotheses the entire label coalesces at every fixed drift $e$, allowing different iteration counts. The assertion covers $\Delta=2,3$ even when all of the first unit lines occur below $C-1$. It makes no claim that the hypotheses hold at every base.

## 2. Placing two smaller scales

Write
$$
  P=b^r,\quad Q=P/b,\quad R=Q/b,\qquad M=b^h,\quad B=M/b,
  \qquad k=\lfloor0.60b\rfloor,\quad Y=kM .
$$
Take arbitrarily large $h$ from (4) of [IntervalLift](../comparison/IntervalLift.md), the same for all the required post-hold orbits. Choose $r$ so that
$$
             L=Dh+k+kM-Dr,\qquad
                M-5.75B\le L\le M-5.25B .                          \tag{3}
$$
We require $r$ also to be a height merging the common finite early list by [PhaseBridge](PhaseBridge.md) at coefficient $C$.

Here is the simultaneous choice. In (7) of PhaseBridge write its formula for the large height as $Dr=U b^\Lambda-C_*$, with $C_*=nW+R_*$ fixed in its notation. Its inner drift $d$ is available arbitrarily large, while its auxiliary $d_0$ is fixed. The positive integer $U$ needs units digit nonzero and digit sum $d-d_0$. In (3) the allowed interval for $Dr/M$ has a fixed interior subinterval of
$$
                   (k-1+5.25/b,\ k-1+5.75/b).
$$
Choose a finite terminating number $z$ in this subinterval, then fix $d$ sufficiently large to leave at least one unit of $d-d_0$ after the digits of $z$. Complete the construction of PhaseBridge for that $d$ including $\Lambda,C_*$. For all large $h$ start $U$ with $z b^{h-\Lambda}$ and place the remaining prescribed digit sum at fixed low positions including a units digit one. These digits are disjoint from the leading ones. This gives $U b^\Lambda=zM+O_b(1)$ and the required congruence for $r$ automatically. The only size conditions with the new $U$ require $U b^\Lambda=O_b(r)$ and $U b^\Lambda+b^\Lambda<P$, which hold. This uses no distribution assumption on good heights of the physical problem.

## 3. A hold away from both ends of its cell

Suppose a path at such a height misses the early list. Read the physical blocks of LaunchRectangles. The proof in [UnitWeights, Section 4](../comparison/UnitWeights.md) forces a last hold in each block $j=N+2,\ldots,3$ at an input clock $t_*$ satisfying
$$
                         jQ<t_*<(j+C-a_i)Q                          \tag{4}
$$
where $i$ is the orbit after that hold. Indeed the right allowance of five covers every local loss $a_i-c_i+1$ plus one more cell. The indices $i$ advance by one, so take a required one from Section 1. If $a_i=C$ the interval is empty. Otherwise write
$$
       t_*=s_0 Q+\tau,\quad 0\le\tau<Q,\qquad
       A=C+j-s_0=a_i+m+1,\qquad 0\le m\le 2-(a_i-c_i).
$$
The phase before the hold belongs to $\mathcal P_{i-1}$. By [FixedBaseWindows](FixedBaseWindows.md) and (2) all sufficiently large ordinary launches at its first fast coefficient $g=g_{i-1}$ succeed. We claim
$$
                              5R<\tau<Q-R .                         \tag{5}
$$

At clock $s_0Q$, before our hold if it is there, the depth must be at most $(g-A-1+3+0.30b)Q$. To see this, remove time $(s_0-1)Q$ and position $(g-A-1)Q$ from the last nonnegative excess through this observation, after any earlier reset if needed. The exact coefficient is $g$ by prefix addition. The removed spatial index lies between $0.32 b-4$ and $0.38 b$. An excess present from the translated clock zero of height greater than $Q/20$ must succeed. It would already have forced attainment of $P$ strictly before the observation, since a successful trajectory is within $O_b(r^4)$ from below at the matched clocks of FastDelay. Use one further cell of length $R$ past the translated target's fast deadline, which still fits. A fresh crossing, reset, or smaller initial height gives the low or continuing alternatives of WideFast for $b$ cells. The continuing height $bQ+O_b(r)$ in the translated coordinates is impossible. An absent excess gives the claimed upper bound directly.

Exactly the same argument at $(s_0+1)Q-R$, if the hold has not yet occurred, uses time $s_0Q$, position $(g-A)Q$, and $b-1$ fast cells. Thus at either observation the depth is at most $0.71P$. From this or a fresh crossing, attainment of $P$ in the next $5R+1$ steps is impossible by the weak mass test of FastDelay. In units of $P,Q$ the time fraction is at most $5/b+o(1)$, the remaining position fraction at least $0.29$, the coefficient is at most $g$ after removing the time prefix, and the weak weight has $r_0^b>0.959$. More explicitly the required mass in first-digit units is at least $\lfloor0.29 b\rfloor\,0.959$, while $5R+1$ clocks supply at most $7+o(1)$ units. Use the last nonnegative portion after the last intervening reset if there is one. This proves (5).

On the clock with origin $s_0Q$ the depth $z$ after the hold has rules
$$
 \begin{array}{ll}
              z'=F(z)+A-s(t)&(z\ge0),\\
              z'=z+Dr+A-s(-1-z)-s(t+1)&(z<0).
 \end{array}                                                       \tag{6}
$$
The reset has size $O_b(r)$. Every positive portion through $Q$ has peak $O_b(r)$ since after removing the time prefix $5R$ its coefficient is $A-5<c_i$. Before the last input every negative deficit is at most $Dr+o_b(r)$ by complementation at $Q-1$ as in [NestedHolds, Section 3](NestedHolds.md). Thus the signed rule is valid throughout and the last $r^2$ inputs are available.

## 4. An inner comparison with a high reset

Use the last four words of length $M$ in the shifted clock $t+1$ before the last input $t=Q-1$. More precisely the input times $t+1$ run over
$$
           U M+i',\qquad U=b^{r-1-h}-1-j',\qquad
                      0\le i'<M,\qquad j'=3,2,1,0
$$
in this order. These words end with $t=Q-2$, leaving the update at $t=Q-1$ separate. Set $w=Y+z$ and
$$
           q=b-k+A-g,\qquad 4\le q\le0.08 b+4 .
$$
The ordinary coefficient in the four words is $g+q+j'$, since $Dr-Dh-k+1+A-s(U)=b-k+A+j'$. Denote $q+j'$ by $q'$. The exact rule now is
$$
 w'=\begin{cases}
 F(w)+g+q'-s(i') & 0\le w<Y,\\
 F(w-Y)+g+q'-1+L-s(i'-1)&w\ge Y,\ i'>0,\\
 F(w-Y)+g+q'+L-Dh&w\ge Y,\ i'=0.
 \end{cases}                                                       \tag{7}
$$
Indeed for $w<Y$ use $s(Y-1-w)=k-1+Dh-s(w)$. For $w\ge Y$ the old clock cost uses $UM+i'-1$, and $b\nmid U$. This is the shifted reset in PositiveWraps. The phase $w-i'+g+q'-1$ equals the phase of (6). At the first of these clocks $UM-1$ it belongs to $\mathcal P_{i-1}$, since $M$ preserves each orbit in the clock translation. This is why the fast coefficient in (7) is the one **before** the physical hold.

At the first clock $L/2\le w\le Y+2Dh$. For the lower bound use (3) and the negative estimate after (6), with $r\asymp_b M$. For the upper bound the calculation before (4) in IntervalLift applies. On the preceding $r$ clocks both costs $s(t)$ and $s(t+1)$ are $Dr-O_b(h)$, and on the last fixed number of these clocks a positive value from a negative input is at most $Dh+O_b(1)$. An inherited positive run from size $O_b(r)$ ends in bounded time. Every subsequent reset from $w\ge Y$ starts at $L+O_b(h)$, and the retention argument of WrapWindows keeps all the states positive. A hit is attainment of $Y$, including a starting state at or above $Y$.

### A uniform bound for four words

In each word a first hit occurs by clock $kB+1$. This uses the ordinary lower test from Section 1 of IntervalLift, whose higher coefficient version is available throughout $q'\ge4$ here. Explicitly if the finite test for $g$ succeeds at $f$, apply FractionalTracking at $f+4$ and all higher coefficients. In the fallback case $g\ge\lfloor b/2\rfloor+2$, use ZeroLeadRows and the higher-coefficient argument of NextFastTable. Only large positive entries at clock zero or one are needed. The post-orbit representative condition in IntervalLift is not used in this lower estimate.

We give the estimates from [WrapWindows](WrapWindows.md) at the new digits. From height at most $\alpha bM+o_r(M)$ on an ordinary portion, the duration to a hit, divided by $M$, is strictly greater than
$$
                0.959(0.60-\alpha-2/b)-2/b                           \tag{8}
$$
for the nonnegative fractions used below. Indeed the required mass is at least $(k-\lceil\alpha b\rceil)r_0^{k-1}$ in first-digit units and a duration $\nu$ supplies at most $r_0^{-q'}(b\nu+2)$. Here $k+q'\le b$ and $r_0^b>0.959$. A hit after a reset therefore uses more than $0.54M$ clocks, taking $\alpha=1/b$. This excludes three hits. After any hit at or after $0.50M$, a reset that fits gives output below or at $M+O_b(h)$. Remove $M$ in space and $\lfloor0.50b\rfloor B$ in time on positive excesses. The coefficient is at most $b-k+A+j'+1-\lfloor0.50b\rfloor<c_{i-1}$ by $A\le c+3$, so ExactFloor applies. No further hit is then possible.

In the **first** word the output is at most $0.332bM$ or is itself a hit. If there were two hits the preceding bounds suffice. Otherwise remove $(q'+1)B$ in time and $M$ in space from the last nonnegative excess following the reset. If none reaches the endpoint the estimate is immediate. An already present post-reset input at that origin with excess greater than $M/20$ would be successful at $g$. Within $kB$ further clocks it would force the target $(k-1)M$ in these coordinates, since $k+q'+1<b$. The same exclusion holds in the continuing case of WideFast. All other entries are small, including a reset after the origin or a crossing of $M$. The small case gives at most $(4+0.30b)M<0.332bM$.

For the second and third words take $z_0=e^{-7/b}$ in FastDelay. This weight is admissible since
$$
              L_{z_0}\ge b(1-e^{-7})/7>e^{7\cdot0.38}.
$$
Use the successive rows
$$
 \begin{array}{c|cccc}
    j'&\alpha&\text{lower duration }\nu&q'/b\text{ at most}
                  &\text{upper output fraction }\beta\\ \hline
       2&0.332&0.226&0.127&0.14\\
       1&0.14 &0.409&0.12 &0.042
 \end{array}
$$
of fractions in units of $bM$ for positions. The duration bounds are (8). For each row the post-reset peak satisfies the strict test
$$
   \frac1{L_{z_0}}+
       \frac{\exp(-7(\nu-1/b-q'/b))}{1-e^{-7}}
                          <1-\exp(-7(\beta-1/b))\le V_{z_0}(\beta).
$$
The reset costs just one initial position digit in this estimate. Thus the output bounds hold. A hit on entry to word two after a hit at the previous final output gives an immediate reset and another hit by $kB+1$ from clock one. Its duration exceeds $0.54M$, so its reset gives the stated bound as well.

In the **last** word $\alpha=0.042$ now gives first attainment after $0.50M$ by (8), and by $kB+1$ as before. Hence after the reset the state is at most $M+O_b(h)$. To see that $M$ is reached from this reset, use the later of $kB$ and the reset output clock, at most $kB+2$. Unless already reached, the height is at least $M-5.75B-o_r(M)$ by (3). Remove $M-6B$ in position and $kB$ in time, giving coefficient $g+q+b-6-k\ge g+4$. The fast lower test reaches the remaining $6B$ by local clock $6B/b+1$, with positivity by retention. A subsequent deficit below $M$ is $O_b(h)$ by the complement at $M$. Consequently
$$
                              Y+z(Q-1)=M+O_b(h).                    \tag{9}
$$

## 5. The physical correction and the last segment

Since $k>1$, (9) gives $z(Q-1)<0$. Put $W=Y+z(Q-1)$. Use (6) on the last input, with $s(Q)=1$, to obtain **exactly**
$$
                        z(Q)=F(W)-L+A .
$$
By (3) and (9) this is in $[5B,6B]$ for all sufficiently large $h$. At this point the physical clock is $(s_0+1)Q$. Its phase is back on $\mathcal P_i$ and the ordinary coefficient until any sign change is $A-1=a_i+m$.

The hypotheses of IntervalLift hold on this orbit since $g_i-a_i\ge\lceil0.32b\rceil-2\ge39$, and the required representative is the second one in (2). Thus the path stays nonnegative and its terminal height, with $d=b-s_0-1$, is at least
$$
                 (d-m)Q-O_b(r^4)
                    =(b-j-C+a_i)Q-O_b(r^4).
$$
No later hold is allowed on this path, so the physical rule agrees with the comparison through the observation. The resulting offset into block $j-1$ is at most $(j+\Delta)Q+O_b(r^4)$, strictly inside the left entrance of LaunchRectangles. This contradicts the failure to visit the table. The chosen placement merges the entire table by PhaseBridge, proving the assertion at all drifts. $\square$

The [checks](verify_early_release.py) cover the weights and timing, the correction on input clock zero of a word, the shift of the rotation orbit and the terminal identity. This argument removes the earlier residual test on the coefficient range (1) with (2). It leaves the common early condition, the coefficient restrictions and the availability of the indicated pair of orbits.
