# Excluding hits and linear deficits before a failed terminal test

Keep the setting of [PowerLift](PowerLift.md). Let $a=c+1\le C$ where $C$ is the raised coefficient, and $Q=b^n$. Consider an ordinary portion
$$
              x(t+1)=F(x(t))+a-s(t),\qquad
                      x(t)-t+c\equiv2^t p\pmod D,\quad p\in\mathcal P.
$$
Use a horizon $dQ$ with $d\le b$, and a matched cut $iQ$ with $1\le i<d$. Suppose the portion is present from the cut to the horizon, with nonnegative positions strictly below $dQ$ there. Use the usual terminal records at $iQ$:

* a first hit at clock $iQ-\tau$ with position $iQ+w$, or
* a miss of deficit $e=iQ-1-x(iQ)$.

We require the record to be in the one-cell list from polynomial entries of [ProjectedRecords](ProjectedRecords.md), after removing the preceding matched prefixes. In particular the possible hit pairs are in a fixed finite set, with strictly positive lead. The requirement holds for the high cuts used in the first alternative of [TwoSlopes](../rivers/TwoSlopes.md), from cut three on. The small number of steps from a hit to its cut are taken by the same ordinary rule.

**Theorem (hand proof).** Fix $M>0$. Consider orders $n$ in any interval of $L$ consecutive integers inside $[N,2N]$ with $\log N=o(L)$ as $N\to\infty$. Outside $o(L)$ orders, simultaneously on all the above portions,
$$
   \boxed{\quad
      x(dQ)\le(d-2)Q\quad\Longrightarrow\quad
            \text{the cut is a miss and } e>Mn .
   \quad}                                                         \tag{1}
$$
This covers all phases and all admissible choices of $i,d$ at once. In particular this is a restriction on the **whole chain** of high records before an intermediate endpoint. It applies on the squared-logarithm intervals of [NestedPlacements](../rivers/NestedPlacements.md). We do not assume a tracked comparison at $a$.

There is a separate excluded interval which needs no averaging. For some $\epsilon_b>0$, at every sufficiently large order,
$$
       x(dQ)\le(d-2)Q
        \quad\Longrightarrow\quad
            |e-Q/b|>\epsilon_b Q
                      \quad\text{at each such miss}.              \tag{2}
$$
In particular no shifted record $\mathcal C_n$ of [OneGapRecursion](OneGapRecursion.md) can occur there. Neither exclusion controls all intermediate sizes.

## 1. A successful ordinary launch rules out the endpoint

At the cut set
$$
                        y(0)=x(iQ)-(i-1)Q .
$$
For all the prospective exclusions this is positive. Its normalized phase at $c$ is the deadline tag of the cut, since
$$
                y(0)+c-1\equiv x(iQ)-iQ+c\pmod D .
$$
If this launch is successful at $c$, we have
$$
                     x(iQ+t)=(i-1)Q+y(t)
                            \quad(0\le t\le(d-i)Q).               \tag{3}
$$
Indeed the prefixes in $x$ and in the clock are $i-1$ and $i$ in units of $Q$. They add without carry on the respective inputs by nonnegativity, $x<dQ$ and $d\le b$. The adjusted coefficient is $a-1=c$. By [PowerLift, (5)](PowerLift.md) we then have $x(dQ)\ge(d-1)Q-O_b(n^3)$, contrary to either premise.

We will also use that conclusion if $y$ has the form $Q+v$ at some bounded clock $t_0$ and from then on is a successful ordinary trajectory at $c$. The bounded initial steps are part of the same launch, so success then holds from the cut as long as those positions are nonnegative.

## 2. A hit

Take a possible fixed hit pair. Write $H=Dn$, and after the hit use the signed position $z=x-iQ$ at relative clock $t$. At $t=1-\tau$ put $V_0=-1-z$. Directly from the two digit prefixes,
$$
 \begin{split}
            V_0&=H-2-a-F(w)-s(\tau-1),\\
            V_{j+1}&=F(V_j)-a-s(\tau-2-j)
                                      \quad(0\le j<\tau-1).
 \end{split}                                                       \tag{4}
$$
All these values are $H+O_b(\log n)$ and positive. In particular $y(0)=Q-1-V_{\tau-1}$ is positive. The next signed position relative to $Q$ in the ordinary launch $y$ at coefficient $c$ is $H+a-2-F(V_{\tau-1})$. Write
$$
        R=F(V_{\tau-1})-H+1-a,\qquad v=H+a-3-F(R).                  \tag{5}
$$
We use (5) only when $R\ge0$. In that case $y(2)=Q+v$, with $v=H+O_b(\log n)>0$. In this calculation the first two clocks are relative to the cut, even if the original trajectory began at some other time.

As $H$ varies over the given progression, $R<0$ occurs only $o(L)$ times by [LocalLaunches, Section 1](LocalLaunches.md). The expression for $v$ is the second change of variable there, using one final $F$ with zero shift. By (3) of PowerLift with $k=1$ at clock two, outside a negligible set of offsets $v$ every launch at $Q+v$ of the required phase is successful at $c$ provided $Q\ge C_{2,1}(1+v)$. This inequality holds here. LocalLaunches gives the same negligibility for the preimage, so only $o(L)$ orders are lost. We can take the union over all allowed phases and the finite list of hit pairs.

## 3. A moving deficit of order at most $n$

For $N\le n\le2N$ the **union** of possible missed deficits $e\le Mn$ in (1) has bounded size independent of $N$, by [LinearDeficits, Section 4](LinearDeficits.md) with allowance $2M$. Thus fix a single integer $e\le2MN$ for this interval. It can change with $N$.

Start $y(0)=Q-1-e$. While below $Q$ write $w_i=Q-1-y(i)$, with the subscript here denoting the local clock. The exact update is
$$
           w_0=e,\qquad
             w_{i+1}=F(w_i)-Dn-c+s(i).                            \tag{6}
$$
In particular $w_i=e-iDn+O_{b,M}(\log N)$ up to and including the first negative value, reached within $2+\lceil 2M/D\rceil$ steps. All positions stay positive in this calculation. We may omit $O_{b,M}(\log N)$ orders near the finitely many equalities $e=iDn$ with $i\ge1$. On the remaining subintervals we may fix the first negative index $q$, and then
$$
         y(q)=Q+v(n),\qquad
          v(n)=-1-w_q=qDn-e+O_{b,M}(\log N).                       \tag{7}
$$
These offsets are $O_{b,M}(N)$ and nonnegative. For the fixed $q$ they all lie in an interval of length $O_{b,M}(L)$, whose nonnegative part can be enlarged to an interval of length at least $L$. Therefore only $o(L)$ possible values of $v$ are excluded by PowerLift, (3), at this clock, taking the union over phases. We verify the needed multiplicity estimate, uniformly in $e$.

Put $r_*=\lceil2\log_b(C'_{b,M}\log N)\rceil$ for a large fixed $C'_{b,M}$. For $r_0\le r\le r_*$ mark $n$ if any $w_i(n)$ for $1\le i<q$ is within $C_{b,M} b^{r/2}$ of a multiple of $b^r$. The constant is large and $r_0$ is sufficiently large after fixing it.

In a block of $L'\le b^{2r}$ successive orders there are boundedly many possible histories of the quotients $\lfloor w_i/b^{2r}\rfloor$. Indeed $w_0$ is fixed. Once the preceding quotients are fixed, (6) expresses $w_i$ as a constant minus $iDn$ plus an error of magnitude at most $2iDr$ from the low digits. Its variation thus permits only boundedly many next quotients. In each history only $O_{b,M}(1+L'/b^r)$ multiples of $b^r$ can be relevant. For each such multiple only $O_{b,M}(b^{r/2})$ arguments qualify by the same formula with $i>0$. Use blocks of length $b^{2r}$ and at most two incomplete ones per $q$ piece. The total number of marked orders is
$$
           O_{b,M}\left(\sum_{r=r_0}^{r_*}
                         (L b^{-r/2}+b^{r/2})\right)
                    =O_{b,M}(L b^{-r_0/2}+\log N).                 \tag{8}
$$

For two unmarked orders with the same output (7), their distance $d'$ is at most $C'_{b,M}\log N$ by that formula. Choose $r=\max(r_0,\lceil2\log_b(1+d')\rceil)$, enlarging $C'_{b,M}$ if needed. All the corresponding $w_i$ stay in the same respective $b^r$-blocks at the two arguments. Indeed use induction in (6), with $w_0$ fixed and variation at most $iDd'+iDr$ at the $i$th step, absorbed by the chosen proximity allowance. Hence the differences of the digit sums in (6) are bounded by $Dr$, and equality of the final outputs gives $qDd'\le qDr$. Thus $d'$ is bounded in terms of $r_0$ and the fixed data. For fixed $r_0$ the $o(L)$ excluded offsets cost $o(L)$ unmarked orders. Letting $r_0\to\infty$ proves the assertion for every moving deficit, hence (1).

## 4. Excluding a neighborhood of the canonical deficit

At $y(0)=Q-1-e$ shift the position down by $Q-Q/b$ until first reaching $Q$. Write $B=Q/b$, $z=y-(Q-B)$. Then the rule is exactly
$$
               z'=z+S_{n-1}(z)+c+D-s(t),\quad
                   S_{n-1}(z)=s(z\bmod B)+\lfloor z/B\rfloor
$$
for $-B\le z<B$. The phase agrees with that of $y$ since $Q-B\equiv D\bmod D$. At $c+D=b+(c-1)$ the displaced interval of [TypicalLaunches, Section 4](TypicalLaunches.md) has one stabilized early first hit of $B$ by $B/b$ per phase, simultaneously for every $|z(0)|\le\delta_b B$ with some $\delta_b>0$. We use only the uniform first hit there, before its condition of typicality on the order. The signed extension near zero and the one here coincide. Thus all these ordinary $y$ launches of a single phase meet at the common hit of $Q$. At least one is successful by LocalLaunches applied to this interval of length comparable with $Q$. Hence all are successful. Take $\epsilon_b=\delta_b/(2b)$ and use Section 1 to obtain (2). $\square$

The [checks](verify_power_lift.py) include all coordinate changes and the release multiplicity. These results do not exclude a physical trajectory whose entire required chain consists of large, noncanonical misses. The other alternative in TwoSlopes concerns a separate fast comparison.
