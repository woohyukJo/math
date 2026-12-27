# Counting critical survivors by a second, much smaller comparison

Fix $b\ge4$, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$ and use an admissible set of normalized phases as in [ExactLiftSurvival](ExactLiftSurvival.md). Write $a$ for its **ordered upper threshold** of [GrowthEquivalence](GrowthEquivalence.md). Consider only exact ordinary paths
$$
       x(t+1)=F(x(t))+a-s(t),\qquad
               x(t)-t+a-1\equiv2^t p\pmod M                          \tag{1}
$$
with $p$ in that set and $M$ as in ExactLiftSurvival. The coefficients and normalized phases are fixed before increasing any height. Stop at a negative output. A survivor through time $T$ stays nonnegative up to and including that clock.

For integers $r\ge1$ let $N(r)$ count the **distinct states** at $b^{5r}$ of survivors from all starting heights and clocks in $[0,b^r]$. Include arbitrary starting phases allowed by (1). Put
$$
       E(z)=\sqrt{z\log\log(10+z)},\qquad L_h=E(\log(h+2)).
$$
Constants below may depend on the fixed comparison. The following estimate includes the possibility that there are no survivors.

**Theorem.**
$$
             \boxed{\quad
                    N(r)\le(\log r)^{1/2+o(1)} .
                    \quad}                                         \tag{2}
$$
Thus the bound from starts of height and clock at most $H$, using $r=\lceil\log_b H\rceil$, is $(\log\log H)^{1/2+o(1)}$. The earlier estimate in ExactLiftSurvival was $(\log H)^{2+o(1)}$. The new argument uses a single spatial pivot. There are few possible orders of the clock where a substantial excess above it first survives. At each order we count the continuations by applying the same problem at logarithmic size.

## 1. Two time estimates at one pivot

Put $Q=b^h$. We use the following consequences of the upper threshold.

* An entry of height $O(h)$ at clock at least $h^2$ has peak $O(h)$ on its entire remaining nonnegative portion. This follows from (3) of GrowthEquivalence, whose required delay is $h^{1+o(1)}$.
* At a power clock $S=b^n$ with $n\ge h+C L_h$, if $x(S)\le Q-h^3$, then the remaining peak is at most $Q+O(h)$.

The second statement is (2) of GrowthEquivalence with [AdaptivePrefixes](AdaptivePrefixes.md) in the return estimate. We detail its proof, and need also the following version for a short final interval. For sufficiently large $C$ and $n\ge h+C L_h$,
$$
 x(t)\le Q+h^3\quad(S-h^{10}\le t\le S)
                       \quad\Longrightarrow\quad x(S)\le Q-h^3 .    \tag{3}
$$
The whole interval in the hypothesis is on the path.

To verify (3) take $l=\lceil\log_b(3h^3)\rceil$. Use the reverse length exponent $n_l=l+O(E(l))$ and coefficient $A_l=O(E(l))$ of AdaptivePrefixes at stride one. The final $b^{n_l}$ steps fit in $h^5$ steps. Let $y=Q-1-x$, $u=S-1-t$, $B=D(n-h)-a$. For $y\ge0$ the exact update on this suffix is
$$
                           y'=F(y)+B-s(u).
$$
For $y<0$ it is
$$
                   y'=y+Dh-1-s(-1-y)+B-s(u) .
$$
The second identity uses $x=Q+(-1-y)$ with $-1-y\le h^3$. Before this suffix any negative $y$ disappears within $O_b(h^2)$ steps in the given final interval, since its gain there is at least $Dh/2$ for large $h$. In fact a fresh negative value cannot arise there when $B$ is sufficiently large compared with $\log h$, but we also need the case of a smaller $B$.

Choose $C$ so large that
$$
  B\ge A_l,\qquad B\ge D(n_l-l)+D\lceil\log_b(Dn_l+1)\rceil+2 .
$$
A fresh negative $y$ in the given interval has magnitude $O_b(\log h)$, since $B\ge0$. Therefore throughout the final $b^{n_l}$ steps the clipped value $\max(0,y)$ obeys the reverse lower inequality with coefficient $B$. It reaches $b^l$. To see that this gain persists, put $R=(Dn_l-B)_+$. From above $b^l$ the loss in any one step is at most $R$. At $y=b^l-v$, $1\le v\le R$, we have
$$
             s(y)=Dl-s(v-1)\ge Dl-D\lceil\log_b(D n_l+1)\rceil
                                    \ge R
$$
when $R>0$. Hence $y$ remains at least $b^l-R>h^3$. This proves (3).

Finally, if $x(S)\le Q-h^3$, translate by $S$ in time and $Q$ in space on nonnegative excesses in $[S,bS]$. The clock prefix costs one, the spatial prefix adds at most one, and both are congruent to one modulo $M$. The shifted comparison is at $a$. Every entry is $O(h)$ and delayed by $\gg h^2$ on the new clock because each gain below $Q$ is $O(h)$. The first estimate above gives peak at most $Q+O(h)$. Apply (3) at $bS$ to reinstate the gap and iterate. This argument applies to a path stopped partway through the last interval. The late estimate is for the upper rule, so the spatial inequality suffices.

## 2. A record before a crossing

Take any family with initial clocks at most $Q$ and initial heights at most $Q-G$, where $1\le G\le Q$. Follow each member until it reaches $3Q/2$. We count only those reaching this level. Put
$$
       r'=\lceil4\log_b h\rceil,\quad V=b^{5r'},\qquad
       n_+=h+\lceil C L_h\rceil .
$$
Assume first $G\ge b^{h/2}$. All these paths can be distinguished for their subsequent continuations by at most
$$
          O\big((1+L_h+\log_b(Q/G))\,N(r')\big)                    \tag{4}
$$
records, taken at absolute clocks at most $b^{n_+}$ and no later than the indicated first hit. A record includes its clock. Identical records give identical trajectories from that clock until either path is stopped.

Indeed let $t_*$ be the first hit of $3Q/2$. Choose the least $n\le n_+-1$ with a clock $t$ on the path satisfying
$$
     b^n+V\le t\le\min(b^{n+1},t_*),\qquad x(t)\ge Q+h^3 .          \tag{5}
$$
For clarity, test all nonnegative integers $n$ here. No such qualifying clock can occur before
$$
              n\ge h-O(1+\log_b(Q/G)).                             \tag{6}
$$
In fact a gain of $G$ requires at least $c\,G^2/Q$ steps by [LinearComparison, (3)](LinearComparison.md), using $u(1+\log(2+1/u))\ll\sqrt u$ for $0<u\le1$ with $u$ the step count divided by $Q$. For $G\ge b^{h/2}$ we also have the elementary lower bound $\gg G/h$ by digit lengths, so $b^n\gg G/h$ at a qualifying index. In particular the local power is exponentially larger than $V$.

To see existence, if $t_*\le b^{n_+}$ use the period containing the hit, taking a right endpoint in the preceding period. If the hit comes in its first $V$ clocks, the state at the left endpoint must already exceed $Q+h^3$ by the $O(h)$ step bound up to the hit. The path cannot have started inside those first clocks. Hence (5) holds on the previous period. All involved periods are long enough by the elementary lower bound on the time to the hit. If $t_*>b^{n_+}$, failure of (5) through $n_+-1$ gives $x(t)<Q+h^3$ on the final $h^{10}$ clocks before $b^{n_+}$ and at that endpoint. By (3) the gap is then permanent, which excludes $t_*$. This proves existence in both cases.

At this first $n$ the input at $b^n$ is below $Q+h^3$ if present. Otherwise the preceding interval would have qualified. Use $z=x-Q$ on the last nonnegative excess portion through the chosen $t$, removing $b^n$ from the clock. The path is exact at $a$, since all inputs are below $2Q$ and the time shift adds exactly. The phase shift preserves the admissible set for these large orders. The portion starts at the nominal origin with height at most $h^3$ or at a crossing with height $O(h)$. A crossing must occur before local clock $h^2$ by the first late estimate, since the endpoint in (5) exceeds the pivot by at least $h^3$. An original start later than $b^n$ is below the pivot and causes no additional case.

Thus in the translated coordinates $z$ is a survivor through local clock $V$ with its initial time and height at most $b^{r'}$. The pair
$$
                          (n,x(b^n+V))
$$
has at most $N(r')$ values at a given $n$. The number of choices of $n$ is bounded by (6) and $n_+$, proving (4). If all starting clocks are at most $Q$ and the level $3Q/2$ has not yet been reached, the argument still counts any extensions which do reach it. The count is not a claim about paths which merely spend a long time below that level.

## 3. Closing the recursion

For $N(r)$ take $h=r+1$, $G=Q-b^r$. Every survivor through $b^{5r}$ must reach $3Q/2$ before then. Otherwise recomplementing the last $b^{r+2}$ clocks shows a strictly negative gain on each of them. Indeed their digit sums are at least $D(4r-2)$, while the height costs are at most $D(r+2)$. There are more steps than the available initial height on that final segment. All records of Section 2 are taken by the common terminal clock. Hence
$$
              N(r)\ll L_{r+1} N(\lceil4\log_b(r+1)\rceil).
$$
Insert the earlier estimate $N(s)\le s^{2+o(1)}$ of ExactLiftSurvival once to obtain $N(r)\le (\log r)^{5/2+o(1)}$. Inserting this last bound once more gives (2). $\square$

For instance on a minimal phase set where $a$ admits an infinite survivor, those computed from inputs through $H$ give at most $(\log\log H)^{1/2+o(1)}$ different tails at common clocks. No existence or positive speed of such a survivor was used to prove the count.

The [finite checks](verify_survivor_recursion.py) test the clip at the spatial pivot, the gain estimates at the clock end, and the recovery of a common record from distinct starting clocks. The [application to intermediate exits](../rivers/DeepBands.md) uses the crossing version (4).
