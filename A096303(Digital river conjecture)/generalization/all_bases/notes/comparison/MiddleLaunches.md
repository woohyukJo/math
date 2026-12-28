# A whole interval of successful launches at the first unit coefficient

Fix a sufficiently large base $b$, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$. Use one minimal rotation orbit $\mathcal P_0$ on a nonzero stable doubling cycle, and the first exact coefficient $c$ on that orbit in [FirstUnitCoefficient](FirstUnitCoefficient.md). As there, let $a_0,C$ be the ordered and raised coefficients on the full cycle. Write $\ell$ for the cycle length, $K=\beta b/\log b$, $\beta=\Xi+\Lambda$ as in [TwoSlopes](../rivers/TwoSlopes.md).

For a sufficiently large regular $h$ in [WideWraps](../rivers/WideWraps.md) on this orbit, take **any** exponent $r$ in [ExponentBands, (1)](../rivers/ExponentBands.md):
$$
     M=b^h,\quad r=(M-1)/D+h+l,\quad
       0\le l\le\delta_b M,\qquad P=b^r,\quad Q=P/b .
$$
The constants in the lower bounds on $h,r$ are allowed to depend on the base and the chosen orbit. The set of exponents supplied here has positive lower logarithmic density. Use the ordinary comparison
$$
       x'=F(x)+c-s(t),\qquad x(t)-t+c-1\equiv 2^t p\bmod D,
                              \quad p\in\mathcal P_0 .               \tag{1}
$$
Success means that no negative output occurs and $x(t)/t\to1$.

**Theorem (hand proof candidate).** Fix any constant $A_*>0$ independent of the base and take $b$ sufficiently large in terms of it. There is a fixed $B_0$ such that from clock zero **every** input of the indicated phases in
$$
              \boxed{\quad
                    2Q+B_0\le x(0)\le \lfloor A_*K\rfloor Q
                       \quad}                                      \tag{2}
$$
is successful. At clock $P$ these paths all agree within each phase, and $x(P)=P+O_b(r)$. At the cut $2P$ they have the stabilized record at $c$ with their deadline tag. In particular they then agree with the fixed continuing path of that phase from any previously chosen successful start, for sufficiently large $r$.

When $\ell\ge b^{3/4}$ we have the following interval, for each fixed $\epsilon>0$ and sufficiently large bases depending on it,
$$
       2Q+B_0\le x(0)\le
           (\beta-\epsilon)\big(1-\log_b(c-a_0+2)\big) P .           \tag{3}
$$
Use (3) when $\epsilon<\beta$. The upper endpoint there is at least a fixed positive multiple of $P(\log\log b/\log b)^{1/3}$ if, for example, $\epsilon=1/4$.

[LocalLaunches](LocalLaunches.md) gave density one, allowing sparse failures inside these intervals. We use that result only after forcing the physical positions of the comparison to be identical. The statement still does not assert that all sufficiently large launches at $c$ are successful.

## 1. A signed observation of shorter duration

We first record a variant of the signed theorem in ExponentBands. Keep signed **order $r$**, shorten the clock to $S=P/b^j$ for any fixed integer $j\ge1$, and take coefficient
$$
                 a=c+1-Dj.
$$
We claim that all signed inputs at clock zero of the same permitted phase in
$$
                -\rho S\le z\le
                   S b^{-K_0\sqrt{r\log\log(10+r)}}                 \tag{4}
$$
have the same endpoint at $S$, of size $O_b(r)$, for some constants $\rho>0$ and $K_0$. In particular any fixed multiple of $r$ is allowed on either side. We use the signed rule $z'=z+\sigma_r(z)+a-s(t)$ of ExponentBands.

Indeed $a<a_0$ since $C-a_0=o_b(b)$. With displacement $y=-1-z$, the quantities of Section 3 of ExponentBands are $A=a-1=c-Dj$ and $\xi=1$. On the positive side the constant $Dr+A=D(r-j)+c$ makes this the ordinary return over length $S$ with cost $c$ in the positive formula. Its reverse coefficient is $-c$. The negative side uses the subcritical coefficient $a$. The initial return and the bounds $O_b(r)$ after the switch follow by [InnerRows, Section 1](../rivers/InnerRows.md) with row length $S$, using $c$ on the positive side and $a$ on the negative side. In detail that proof chooses its small complement so that the increasing coefficient dominates a fixed constant. It requires subcriticality only for the negative runs. The slightly different initial ends in (4) are covered by decreasing $\rho$ and increasing $K_0$.

For the final blocks take the same $j_*$ as in WideWraps, and use
$$
          V=b^{r-j-h}-1-v_*,\quad
             s(v_*)=C+j_*-c,\quad v_*\bmod b=j_* .
$$
This fixed integer $v_*$ exists even if $c=C$. Its clock origin $VM=S-(1+v_*)M$ leaves all the required blocks. In the block at prefix $U=V+j_*-i$, $j_*\ge i\ge2$, we have
$$
                 Dr+A-Dh-s(U)=C+i .
$$
The bound on the positive displacement above $M$ in (5) of ExponentBands still uses $Dr=M-1+Dh+Dl$ up to an additive constant at the fixed base and $j$. Indeed all clock digit sums are at most $D(r-j)$, and the negative-to-positive switch has size at most $Dr+O_b(1)$. On the last $r$ clocks before $VM$ the high digit sums are $D(r-j)-O_b(\log r)$, which gives its lower bound as well. In $w=M+z$ the wrap at $w\ge M$ uses $M+F(w-M)+a-s(t)$. This is precisely the convention $\xi=1$ of WideWraps after removing the time prefix. The phase at the chosen origin belongs to $\mathcal P_0$ by divisibility of $M$ by the supported part of $\ell$. Therefore the positions agree by the final listed visit and stay identical through $S$. This proves (4) with the claimed endpoint bound. The larger signed order, in particular its extra $Dj$ in the negative digit sum, is essential.

## 2. Hitting in the middle of a period

Take a launch $2Q+B_0\le x(0)<P$. It attains $P$ without a negative output by clock $(b-2)Q+1$. Indeed subtract $2Q$ in position. Until attainment, on nonnegative translated inputs this is the ordinary comparison at $c+2$ with unchanged phase. For $c+2\le C$ use [FiniteUnitBracket](FiniteUnitBracket.md) and [FiniteTracking, Section 5](FiniteTracking.md) with $B_0$ sufficiently large. They give ordinary nonnegativity at $c+2$, since the finite lower endpoint is at most $c$. The signed deadline test of the same theorem thus applies with no negative steps at target $(b-2)Q$. A bounded miss is repaired at the next step by complementation just below the target, since the clock cost is bounded. For $c+2>C$, use the simple-target bound of [RaisedCoefficient, Section 2](../rivers/RaisedCoefficient.md) with $B_0\ge 2b$. These arguments verify the translation until the hit.

Put $j_0=c-a_0+2$. We prove the following stronger sufficient condition:
$$
        \text{the first attainment of }P\text{ occurs no earlier
                                         than } j_0 Q .             \tag{5}
$$
On the remaining inputs below clock $P$, every nonnegative excess $z=x-P$ has upper coefficient at most $c+1-j_0=a_0-1$ after removing $j_0Q$ in time and $P$ in space. Its entry at the first hit or a later crossing has height $O_b(r)$. The phase rotates within the full cycle, so [GrowthEquivalence](GrowthEquivalence.md) gives peak $O_b(r)$. This verifies the spatial digit chart by first crossing. Any fall back below $P$ also has deficit $O_b(r)$ and the decreasing rule on the deficit has coefficient $-c$ and clock $P-1-t$. By [AnyStride, (2)](AnyStride.md) it stays $O_b(r)$. The two estimates also give ordinary nonnegativity after the first attainment. Hence
$$
                         x(P-Q)=P+O_b(r).                          \tag{6}
$$
The first attainment is earlier than this clock by the previous paragraph.

On the last $Q$ clocks remove $P$ from the position and $P-Q$ from time. Precisely
$$
              s(P+z)=1+\sigma_r(z),\qquad
                 s(P-Q+t)=D+s(t)\quad(0\le t<Q),
$$
as long as $|z|<P$. Thus the signed rule in Section 1 at $j=1$ applies. Its normalized phase at clock zero is the phase of (1) at $P-Q$, and this rotation stays on the prescribed orbit. All inputs satisfying (5) therefore have the same position at $P$ in each phase.

For (2) the first hit cannot occur before $j_0Q$. In fact the normalized parameter in the lower time bound of [UniformHarmonic](UniformHarmonic.md) is at most $A_*+o_b(1)$ since $c-a_0\le C-a_0=o_b(K)$. That bound gives at least $(\Phi(A_*+1)-o_b(1))KQ$ clocks to reach $P$, with $\Phi(A_*+1)>0$ independent of the base. The required exclusion is only through $o_b(K)Q$ clocks. This is also the separate-entry argument of TwoSlopes, Section 1. The interval (2) contains a fixed positive fraction of the positions through $P$ at this base. By LocalLaunches at least one input in each prescribed progression there is successful. Equality at $P$ now proves success for every input in (2) and for every other launch satisfying the hypotheses and (5).

## 3. A wider interval and the next record

For (3), on a long cycle use the last paragraph of [RelativeFront, Section 2](../rivers/RelativeFront.md) with $q=j_0$ and coefficient $c$. We recall the applicable side of the estimate. Write $R_b=1-\log_b q$ and $\theta=x(0)/P$. By [FasterMargin](FasterMargin.md), $q\le b^{1-\sigma/40}$ for $\sigma=(\log\log b/\log b)^{1/3}$, so $R_b\ge\sigma/40$. The cycle moment is bounded below and $\beta>1/2$. If $\theta\le(\beta-\epsilon)R_b$, the upper bound on total gain through $qQ$ clocks, as a fraction of $P$ up to the first gain $(\log b)^{-5/12}P$, is at most
$$
        O\left((\log b)^{150} b^{-\epsilon R_b/2}
                           +(\log b)^{60} b^{-R_b}\right)+o_r(1).
$$
Here one can reduce $\epsilon$ to a smaller fixed constant if needed. The proof only uses $(c-a_0)/b=o(R_b)$ in the coefficient calculation and no lower bound on the actual hitting time. The displayed quantity is below $(\log b)^{-5/12}$ for large bases and then large orders. Since $\theta<0.8$, this excludes a hit by $qQ$, proving (5).

Finally at $P$ all the paths under consideration have $x(P)=P+O_b(r)$. On any successful launch, [PowerLift, (5)](PowerLift.md) gives $x(2P)\ge2P-O_b(r^3)$ uniformly in the initial data. Take the last nonnegative portion of the excess above $P$ up to first attainment of $2P$ in this cell, or through its deadline. Its entry is $O_b(r)$ and the first hit or miss supplies a record by FirstUnitCoefficient since $O_b(r^3)<r^5$. An earlier hit of $2P$ before this cell is excluded by the bounds in Section 2. The record at $2P$ is the unique one at its tag, proving the remaining assertion. $\square$

## 4. Additional clocks and a necessary condition for failure

There is another useful set of inputs with the **same** endpoint per normalized phase at $P$. For every $j_0\le i\le b-3$ take
$$
                t=iQ,\qquad (i+2)Q+B_0\le x(t)<P .                 \tag{7}
$$
Indeed subtract $iQ$ from time and $(i+2)Q$ from position. The coefficient is $c+2$ up to attainment of the target $(b-i-2)Q$, with starting phase $2^{iQ}p$ in the orbit. The bound in Section 2 gives the hit of $P$ between $j_0 Q$ and $(b-2)Q+1$. Exactly the same signed endpoint argument applies. This time there is no need for an additional density argument at the later clock.

For a launch with $2Q+B_0\le x(0)<P$, failure implies more than a first hit strictly before $j_0Q$. At $P-Q$ its surplus must exceed the positive allowance in (4) with $S=Q$, and the ordinary path is defined through that clock. Indeed after the first hit the negative deficit is always $O_b(r)$ through this clock by the same complement calculation, even for an earlier hit. If the surplus fits, Section 1 gives the very same endpoint as for the middle launches, proving success. Thus a small positive residual at the entrance to the last cell cannot explain a failure at these exponents.

For a direct application take a portion at $c+1$ as in [TerminalLaunches, Section 1](TerminalLaunches.md) with cell length $P$ and endpoint at $dP$ at most $(d-2)P$. At every intervening cut $iP$ let $v=x(iP)-(i-1)P$. If $2Q+B_0\le v<P$, then $v$ exceeds the upper bound in (2), and also the one in (3) when applicable. Moreover the original path satisfies
$$
                  x((i+1)P-Q)>iP+Q b^{-K_0\sqrt{r\log\log(10+r)}} .
$$
Indeed the ordinary $c$ launch is followed until this time by exact prefix addition. If it were successful the same calculation would hold through the terminal time and contradict the endpoint by PowerLift, (5).

The [checks](verify_middle_launches.py) include the unequal signed order and clock length, the matched phases at both translated pivots and the first-order arithmetic. The theorem is about the auxiliary comparison. It does not imply that every earlier physical orbit reaches a common mark.
