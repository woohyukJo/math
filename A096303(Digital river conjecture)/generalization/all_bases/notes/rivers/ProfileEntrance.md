# From a moving average to common passage at any digit depth

**Status.** Conditional hand proof. This is the transfer step in the general argument. Its constants allow the number of retained digits to grow. The same two path inequalities control passage and the first fast coefficient. The number of higher carries is unrestricted.

## 1. Data and conclusions

Fix a nonzero doubling label modulo the odd part of $D=b-1$. Let $D\alpha_i$ run through the stable lift of its negative in doubling order. Take
$$
 b\ge 2^{18},\qquad L=1+\log_2 b,\quad
 3\le J\le L,\quad k=J+1,\quad B=b^k,\quad M=b^J,\quad R=b^{J-1}.
$$
Here $J$ is integral. Assume the two continuous bounds [PrimitiveAverage, (1)](../comparison/PrimitiveAverage.md) with parameters $H,s,r,U$, where
$$
 1.4\le H\le J+2,\qquad s,r,U\ge0,\qquad \omega=s+2r+U\le .022 .
$$
They are required at every starting phase. The field $f$ is nonincreasing and right-continuous, $f(z+1)=f(z)-1$, $-z\le f(z)\le1-z$. Write $\lambda_f=1-\sup_z(f(z)+z)$ and assume $\lambda_f\le1/2$.

Use the unwrapped equation of [DigitProfile](../comparison/DigitProfile.md) at depth $J$. Require a return $Y$ of cost $a$ with rounded width $w=\lceil b\max Y\rceil/b$ and a launch $Z$ of cost $a-\tau$, with
$$
 \begin{gathered}
 Y(0)=Y(1)=Z(0)=0,\quad 0\le Y(t),Z(t)\le t,\qquad
                  Z(t)>1/b+.05/R\quad(.96\le t\le1),\\
 \tau\ge0,\quad -.11<a-w-\tau\le a\le1/6,\quad
                  w+20/b<.03,\qquad f_-(a-\tau)\ge0,\\
 \gamma |1-Y'|,\ \gamma |1-Z'|\le H\quad\text{a.e.},\qquad
                 \gamma=\sum_{j=0}^{J-1}b^{-j}.
 \end{gathered}                                                       \tag{1}
$$
Define
$$
 \begin{aligned}
 V&=J+5,\quad \rho=r+2V/b,\quad g=U+\rho+(2V+1)/b,\quad
                   \eta=\omega+9V/b,\\
 d_-&=\lfloor b(a-w-\tau-\eta)-32\rfloor,\quad
 d_+=\lceil b(a+\eta)+8\rceil,\quad C=1-d_- .
 \end{aligned}                                                       \tag{2}
$$
Assume $g+V\rho<.05$.

**Transfer theorem.** At $C$ there is common early exit in the sense of [WeightedBridge, Section 1](WeightedBridge.md). On every minimal rotation orbit the exact finite-peak threshold $c_i$ satisfies
$$
                         2-d_+\le c_i\le C.                          \tag{3}
$$
For the first coefficient $g_i$ of speed $b$ on that orbit, put
$$
 E=U+(L+10)/b,\qquad
 \beta=s+H/b+r+bU/D+E/(1-E).
$$
If $\lambda_f>\beta$, then
$$
                          g_i/b>\lambda_f-\beta .                   \tag{4}
$$

To prove (4), use the discrete version of the upper path bound with shift $s+H/b$, which follows by interpolation at cell centers as in PrimitiveAverage. The shortest-path proof of [PathBounds, Section 2](../comparison/PathBounds.md) applies verbatim through the reward bound with $X=bU$ and $\mu=\lambda_f-s-H/b-r-X/D$. It only uses $f(-y)\le1+y-\lambda_f$, $0<\mu\le1/2$ and $1.39/D<H/b$. In the potential estimate of [RewardShift, Section 1](../comparison/RewardShift.md) the bound on $A$ is $bU+6+\log(b+4)$, so $A/b+4(A+1)/b^2\le E<1$. This gives (4). In particular for $U\le .003$ one may use $\beta\le2.02\omega+(3L+30)/b$.

## 2. Uniform control of the integer rule

Write $s_b$ for digit sum and use a cost $d$ in the rule $x'=x+s_b(x)+1-d-s_b(i)$ with $x-i-d\equiv D\alpha_i\bmod D$. On signed inputs use the extension
$$
        \mathcal D_k(x)=s_b(x\bmod B)+\lfloor x/B\rfloor .
$$
Use the ordered envelopes of [EffectiveTail, Section 1](EffectiveTail.md). A lower step minimizes $u+\mathcal D_k(u)$ over $x\le u<B$ on the progression, an upper step maximizes over $0\le u\le x$ on the progression. We only need $-B\le x<B$. The adjusted input differs from $x$ by at most $(J+2)b$ since $-1\le\mathcal D_k(u)\le kD$. With the local clock below $M$ and the local cost of magnitude at most $2b$, the increment is at most $Vb$ in absolute value. This uses the available choice $u=x$ on the optimizing side. The reduction of the local costs is specified below.

Temporarily use time units $b$ and height units $b^2$, so a period of $M$ clocks has duration $R$. Write $X$ for the interpolated height. Use $N(t)=\sum_{j=0}^{J-1}\lfloor t/b^j\rfloor$ and the two spatial staircases $M_s$ of [ProfileTransfer, Section 1](../comparison/ProfileTransfer.md). These are $N$ in the periodic case and $N(t)-\lfloor t/R\rfloor$ in the unwrapped case. The count identity there holds for every $J$ by the floor formula for $\mathcal D_k$. In particular the moving cost $H_{\rm in}$ differs from $d/b$ by at most $4/D$ at each input with its local cost $d$.

Use a reference $Y_*$ in these units at constant cost $A$, $|A|\le1.2$. For lower comparisons take shifted time $t'=t-\rho$, for upper comparisons $t'=t+\rho$, and put $\xi=A+\gamma(t'-Y_*(t'))$. The lower hypotheses are
$$
 Y_*'\le f_-(\xi-N(t')+M_{s,-}(Y_*)),\qquad H_{\rm in}\le A-\eta.
$$
The upper ones reverse the inequalities, using $f$ and $M_s$. Assume $\xi$ is $H$-Lipschitz. For repeated periods unwrap time with $N(t+R)=N(t)+\gamma R$ and continue the phase in its actual order. In the unwrapped spatial chart use only a lower comparison and $0\le Y_*\le 2R$.

An initial adverse difference at most $2V/b$ stays below $g$. Indeed on any interval with $2V/b\le Y_*-X\le g$, the spatial floors from the count identity are bounded above by $M_{s,-}(Y_*)$. The interpolation and adjustment cost at most $(V+J+2)/b<2V/b$. The omitted top floor in the unwrapped case is nonpositive. At the input time $t_i$ of a step containing $t$,
$$
 \gamma(t_i-X(t_i))+H_{\rm in}\le \xi-s,
 \qquad \eta\ge s+\gamma(g+\rho+(V+1)/b).
$$
The last inequality follows from (2) and $\gamma\le b/D$. The restored residue increment as in [SlidingAverage, Section 2](../comparison/SlidingAverage.md) gives
$$
 X'\ge 1/b+(D/b)\big(F_{i+l}(\xi-s)+N(t)-M_{s,-}(Y_*)\big)
$$
for the starting rotation $l$. Replacing $N(t)$ by $N(t')$ leaves a gain of at least $\mathbf1_{\{\{t\}<\rho\}}$. After that replacement the expression in parentheses has magnitude at most $J+4$ by the clock and spatial sums and $s\le.022$. Replacing $D/b$ by one on it and on the single indicator costs at most $2V/b$ per unit time including the constant term. By the path estimate and integer translation the adverse increase in duration $T$ is at most
$$
        (r+2V/b)T+U-\int_I\mathbf1_{\{\{t\}<\rho\}}\,dt
                     \le U+\rho .
$$
Thus the gap cannot reach $g$. On the upper side use $2V/b\le X-Y_*\le g$, reverse the floor and argument comparisons, and use the indicator of $\{t\}\ge1-\rho$. Both arguments include partial steps at the endpoints. This is the proof of [PathBounds, Section 3](../comparison/PathBounds.md) with bounds depending on $J$.

## 3. Three uses of the same comparison

Return to units $M$ for time and $B$ for height. The adverse tolerance is now $g/R$ and the shift is $\rho/R$.

* **Upper cap.** At cost at least $d_+$ delete each clock prefix and lower the resulting cost by multiples of $D$ into $[d_+,d_++D)$. Compare to $1/b+Y(t+\rho/R)$ repeated periodically, with cost $a+1/b$. From a fresh height at most $M/4$ at any clock the state stays below $B$.
* **Decreasing clock.** Use $u$ decreasing by one, $w_0'\le w_0+s_b(w_0)+c-s_b(u)$ with $c\le d_-+1$ and $u-w_0-1-c$ in the prescribed continuing phase. Remove the prefix and raise the coefficient by multiples of $D$ into $(d_-+1-D,d_-+1]$, obtaining $c''$. Complement $w_0$ to $B-1-w_0$ at clock $M-1-(u\bmod M)$ as in [PeriodicBarrier, Section 4](PeriodicBarrier.md). This is a lower rule at cost $b+c''$. Use $1-w-1/b+Y(t-\rho/R)$ periodically at cost $a+1-w-1/b$. From a fresh $w_0\le M/4$ the reverse state stays below $B$ and at every aligned end
$$
                       w_0+1\le(w+1/b+g/R)B .                       \tag{5}
$$
The translations by multiples of $1/b$ preserve every finer fractional part. In both comparisons the phase continues across boundaries since $M\equiv1\bmod D$ and prefix digit sum agrees with prefix value modulo $D$, as detailed in SlidingAverage. Cost separation follows from (2) and the $4/D$ allowance. In particular (5) holds on an uninterrupted portion through any number of periods.
* **Signed passage.** Put $K=bw+20$. With $s'=t-\rho/R$ use the reference
$$
 \begin{cases}
 s'-K/b&0\le s'\le K/b,\\
 Z(s'-K/b)&K/b\le s'\le1
 \end{cases}
 \qquad\text{at cost } a-\tau-K/b .
$$
Use the periodic spatial chart for this period. On the line the argument is $a-\tau-1$ away from seams, so the reference has the required inequality by (1). On the positive part it has the launch argument. The cost separation at $d_-$ follows from $32-20=12$ and the $4/D$ allowance. A deficit allowed by (5) leaves room for the loss $V\rho/R$ before the shifted start. An entry already nonnegative after omitting at most $K/b$ of this period starts at the later of its time and $\rho/R$, still on the line. The comparison stays in the signed chart above $-1$ and ends at least at $1/b+(.05-g)/R$ unless successful earlier, since $K/b+\rho/R<.04$.

On periods $i=1,\ldots,b-1$ take $i/b+Z(s')$ at cost $a-\tau+i/b$ in the unwrapped spatial chart, stopping at the actual hit. The clock prefix adds $i$ to $d_-$, retaining the cost separation. The preceding reserve covers $V\rho/R$ at each new start. The state remains positive and on the final period hits $B$ strictly before clock $B$ by (1).

At ordinary starts from clock zero or one, stop on the first negative output through clock $M$, if any. Otherwise use the signed passage. For any starting height at least $B$ through clock $M+1$ the strict lead in distinct $B$-blocks already holds, unless the target is attained. This is the observation of [SignedEntrance, Section 2](SignedEntrance.md).

## 4. Covering all higher orders

We give the size details for the induction because $J$ can grow. The pivot for the reverse bound is the entry power itself as in [ThreeLevels, Section 4](ThreeLevels.md).

With $c\le d_--1$, a decreasing-clock portion entering below $b^v$, $v\ge k$, stays below $2b^v$. On a first crossing the excess at pivot $b^v$ starts at most at $(v+5)b$ and its coefficient increases by one. For $v\le100k$ this fits $M/4$ and the reverse cap suffices. Otherwise take
$$
 l=\lfloor v/2\rfloor,\qquad v'=\max(k,\lceil\log_b((v+5)b+1)\rceil).
$$
Then $v'<v$, $l\ge2(v'+2)+6$ and $2b^{v'}+b^l(v+5)b<b^v$, since $\log_{10}(2(v+5))<v/100$ for $v\ge400$. In each descending $b^l$-block with positive prefix that prefix pays for the extra spatial unit. Each fresh excess stays below $2b^{v'}$ by induction. An inherited excess starts below this bound and decreases below $b^{v'}$ or ends within the first $b^{v'+2}$ steps since the clock digit sum there is at least $D(l-v'-2)$. The same bound thus persists to the last block, where the displayed size inequality suffices. This proves the induction by stopping at a first proposed failure.

For a target power above $B$, wait at a strict block lead as in [EffectiveTail, Section 3](EffectiveTail.md). More explicitly, let $v\ge k$ be the highest differing place of the state and clock, and $A$ the next multiple of $b^v$ above the clock. Until clock $A$ or exit from the common parent of size $b^{v+1}$, nonnegative portions of the deficit $w_0=A-1-x$ at $u=A-1-i$ have $c=d_--1$ and entry at most $H_0=Dv+d_-$. The complement is valid through a first possible excess of $b^v-1$.

When $H_0\le M/4$, use (5). Otherwise $v>b^{J-1}/5$. Take the first power $b^z>H_0$. For $z\ge k$ the induction gives $w_0+1\le2bH_0$. For $z=J$ use pivot $M$, whose fresh excess is at most $(J+5)b<M/4$ with coefficient at most $d_-$. This gives $w_0+1\le M+B\le 5bH_0$. Both bounds are below $b^v$. At clock $A$ a positive deficit $y=A-x$ satisfies, with new local clock $i$,
$$
                y'\le y+s_b(y-1)+d_- -Dv+s_b(i).
$$
Up to $8b$ steps the digit sums cost at most $D(8+\log_2 v)$ by $y\le5bH_0$, so the decrease is at least $3H_0/4$ as $|d_-|<b/3$. Recovery takes at most $8b<KM/b$ steps. After either entry the extra digit contribution $D(v-k)$ for a longer borrow is nonnegative. The signed passage now restores the strict block lead. An earlier exit above the common parent already restores that lead or reaches the target. Iteration gives both clauses of common early exit with initial bound $M+1$. It follows that $c_i\le C$ by fixing a sufficiently large height on the required progression and letting the target grow.

Finally apply the upper induction of [EffectiveTail, Section 4](EffectiveTail.md) using the cap from a fresh entry, which persists across all subsequent clock boundaries. Here are its parameters. For floors $b^z$ with $z\ge k$, use pivot $b^v$ with $v=3z-1$. If $v\le100k$, then $b^z+(v+4)b^k<b^v$ excludes a crossing through the first $M$ inputs, and later fresh excesses fit $M/4$. A nonzero clock prefix pays for the added spatial unit. If $v>100k$ use
$$
 m'=\max(k,\lceil\log_b((v+4)b)\rceil),\qquad
 j'=v-\lceil\log_b(2(v+4)b)\rceil.
$$
Here $m'<z$, $j'\ge6m'+4$ and $b^z+(v+4)b^{j'+1}<b^v$ by the same logarithmic bound. Thus the first $b^{j'}$ clocks cannot cross the pivot. In later such blocks the excess has the smaller entry bound $b^{m'}$, peak below $b^{3m'}$ and end height at most $b^{m'}$ by induction. In both cases the whole peak is below $b^{3z}$. At the end of a block of order $n\ge6z+4$, the last $b^{3z}$ clocks have digit sum at least $D(n-3z)$, forcing descent to the entry bound or termination. The final pivot above a general floor $F+(1+\log F)^{16}$ in EffectiveTail therefore gives a linear peak bound at coefficient $1-d_+$. This proves (3). $\square$
