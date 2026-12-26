# One asymptotic comparison threshold for all depths

Let $b\ge2$, $D=b-1$, $s=s_b$ and $F(x)=x+s(x)$. Let $(d_i)$ be any doubling cycle modulo $D$, including the zero cycle, and put $\mu_b$ equal to the uniform measure on its fractions $d_i/D$ on the circle. Write
$$
 \Lambda_b=\Lambda(\mu_b)
$$
for the continuous threshold defined by the nested intervals in [RotationIteration](RotationIteration.md). The cycle may change with $b$ and so may its initial rotation.

We consider integral paths
$$
 x_{i+1}=F(x_i)+1-\delta-s(i)+D\lambda_i,\qquad
 x_i-i-\delta\equiv d_i\pmod D . \tag{1}
$$
Use $\lambda_i\ge0$ for the lower comparison and $\lambda_i\le0$ for the upper one, with integral $\delta$ and nonnegative integer clocks. Equality in the unperturbed recurrence corresponds to $\lambda_i=0$. A negative output ends a nonnegative portion.

## 1. The theorem

For every $\epsilon>0$ there exist integers $h\ge6$ and $b_0$ such that, for **every** $b\ge b_0$, every cycle and every integer $|\delta|\le2b$, the following hold.

* If $\delta/b\le\Lambda_b-\epsilon$, take any target $E=d b^n$ with $n\ge0$, $1\le d\le D$. Start the lower comparison at any $0\le i_0\le\lfloor\sqrt b\rfloor$ with
$$
 0\le x_{i_0}<E,\qquad
 x_{i_0}=i_0+\delta+d_{i_0}+Dn_0,\qquad n_0\ge0 .
$$
For $E<b$ also assume $x_{i_0}\ge i_0$. It reaches at least $E$ by clock $E$ without an earlier negative output. In particular an exact path from the indicated origin at clock zero remains nonnegative and passes **every** such target on time.
* If $\delta/b\ge\Lambda_b+\epsilon$, the upper comparison from arbitrary entries at most $200b$ stays below $b^h$ for as long as it remains nonnegative. From entries at most $b^r$ with $r\ge h$ its peak is below $b^{3r}$ and its value at clock $b^n$ is at most $b^r$ whenever $n\ge6r+4$, if present. Fresh starts under the same bounds are allowed. The upper statements also hold for larger costs with their corresponding phase conditions.

This is an asymptotic decision outside a fixed margin in the **normalized** cost. [ShrinkingMargin](ShrinkingMargin.md) gives a separate quantitative version with a margin depending on $b$. The conclusion is uniform in the height after choosing $b_0$ and does not deduce an unbounded comparison by interchanging two limits. It concerns the comparison, not the final identification of river classes.

We use [DigitScales](DigitScales.md) for a fixed finite number of scales. For definiteness choose $h\ge6$ so $2^{-(h-2)}<\epsilon/8$. Write
$$
 B=b^h,\qquad M=b^{h-1}.
$$
Any argument by contradiction with unbounded bases may pass to a subsequence with $\mu_b\to\mu$ and $\delta/b\to a$. Hereafter $p_j,q_j,f_j$ refer to this limiting measure. By continuity and the [geometric bound](GeometricThreshold.md), on the lower side we have
$$
 a\le\Lambda(\mu)-\epsilon,\qquad
 a<p_j\quad(j\ge0),\qquad
 a+1<q_{h-2}. \tag{2}
$$
On the upper side we have $a\ge\Lambda(\mu)+\epsilon>p_{h-1}$. All these comparisons have slack uniform in the measure. Constants in the proof may depend on $\epsilon,h$.

## 2. Starting the climb

We first show that the lower comparison hits $B$ in $O_\epsilon(M)$ clocks without going negative. Until this target use the ordered lower envelope of [DigitScales, Section 5](DigitScales.md). In particular its increments are $O_\epsilon(b)$ on the finite time ranges used below. For $x<b^2$ the envelope is the ordinary $F(x)$: $F$ is nondecreasing on a progression of spacing $D$ below $b^3$, and higher inputs cannot lower the minimum. We use only the nonnegative part of the envelope here.

For every $2\le j<h$ and every fixed $0<\eta<1/4$, the path reaches $(1-\eta)b^j$ in $O_{\epsilon,\eta}(b^{j-1})$ clocks unless it has already reached that level. At $j=h$ we use $B$ itself. In all cases, if the level has not yet been hit by the end of the first period of $b^{j-1}$ clocks, the path has gained at least a fixed positive fraction of $b^j$ at that time.

Here is the proof by induction on $j$. On a period of $b^{j-1}$ clocks use coordinates in space units $b^j$. Before the indicated hit the single-strip transfer at this scale applies to the envelope. Indeed its chosen argument differs by $O_\epsilon(b)$ and the intermediate target leaves a fixed relative gap below the top. At $j=h$ the argument is truncated at the target. In a bounded number of periods the clock prefix adds only $O(1)$ to the cost, so the limiting cost stays $a$. On a nonnegative segment starting at the beginning of a period, [DigitScales, (6)](DigitScales.md) gives gain at least $c t$ in the limit at local time $t$, since $a<p_{j-1}$. The first start $i_0\le\sqrt b$ also has limiting time zero. The only possible failure would be a negative exit in a vanishing initial fraction of the first period. A later period starts with a positive height in the limit unless the target was already hit.

At $j=2$ use the count argument of [CubeThreshold, Section 6](CubeThreshold.md). To recall it, write $i=qb+t$, $A=\delta+q$ and $x=t+A+d_i+Dn$. While below $b^2$,
$$
 n'=n+\lfloor2\alpha_i\rfloor-\left\lfloor(t+A-n+d_i)/b\right\rfloor,\qquad
 \alpha_i=d_i/D.
$$
The count increases by one at a seam in changing to the next starting coordinates. For the first units block compare from count zero with reference cost $\lceil a'b\rceil$ for $\max(0,a)<a'<p_1$ if $\mu\ne\delta_0$. For $\mu=\delta_0$ take $\max(-1,a)<a'<0$. In either case the reference is an upper cost. Its endpoint count is positive by a fixed fraction of $b$ by the one-period calculation there, and its minimum is at an endpoint. Omitting at most $\sqrt b$ initial inputs does not change that limit, since the scaled starting time and starting scalar tend to $0,a'$ respectively. Thus the count cannot go negative. At $t+A<0$ the actual update strictly increases the state, and at $t+A\ge0$ the count suffices. This excludes the early failure.

For $j>2$ suppose a negative exit occurs at $i=o(b^{j-1})$ before the target. Put $V=b^{j-1}$ and choose a sufficiently small $0<\gamma<1/4$ with $a+2\gamma<p_{j-3}$. The induction at the preceding height forces prior attainment of $(1-\gamma/2)V$, including the case where the initial value already exceeds it. Before a negative exit there must be a subsequent downward passage across
$$
 [(1-\gamma)V,(1-\gamma/2)V] . \tag{3}
$$
Each step is $O_\epsilon(b)$, so the passage from the last upper crossing to the first lower crossing takes at least a fixed positive multiple of $b^{j-2}$ steps.

Take a final subinterval of this passage of a sufficiently small fixed positive length in units of $b^{j-2}$ clocks. Translate its start back to the nearest earlier multiple of $b^{j-2}$ for the clock coordinates, leaving the spatial coordinate unchanged. The original clock indices are $o(b^{j-1})$, so the removed prefix in those units is $o(b)$, of weight $o(b)$. Equivalently $S_{j-2}$ on the translated clock differs from the original digit sum by that constant prefix throughout the subinterval, even if the next seam is crossed, because the prefix and its successor are single digits. The normalized cost thus still tends to $a$. At height $j-1$ the lower velocity throughout the limiting strip (3) is at least $f_{j-3}(a+\gamma)>0$ by (4) of DigitScales. This contradicts a final value at the lower end of (3) with the initial value no lower. This argument works at $j=3$ with time units $b$ as well.

This excludes early failure. More explicitly, a failure of a uniform positive gain or a uniform bound on the number of periods would give a convergent subsequence as above. On it the first period has positive gain in the absence of a hit. The same fixed limiting gain applies to every fixed number of subsequent complete periods, contradicting confinement below the target. Thus the first hit of $B$ takes $O_\epsilon(M)$ steps.

For smaller targets $d b^n$ with $1\le n<h$ apply the same proof truncated at $b^{n+1}$, using the full level in its last induction step. If $d$ is bounded, the first-period gain gives the desired hit by clock $b^n$. If $d$ tends to infinity, the full hit in $O_\epsilon(b^n)$ clocks suffices. These alternatives give the claim uniformly by taking subsequences. For targets below $b$, use the first-block nonnegative count if $\delta\ge0$, which gives $x_i\ge i$. If $\delta<0$, the one-digit rule at $i\le x_i<b$ preserves $x_{i+1}\ge i+1$.

There is no change in the induction if the initial state already exceeds some intermediate levels. For small targets or a new truncation one uses the envelope for that target separately.

## 3. Reverse control on the growing side

Keep the lower hypothesis. Write $u$ for a clock decreasing by one. Use nonnegative portions of
$$
 w'\le F(w)+c-s(u),\qquad w-u+c+1\equiv-d_i\pmod D,\qquad c\le\delta+1 . \tag{4}
$$
Here $i$ increases by one, so it is the **negative** cycle in forward order that is required in this reverse estimate. Restarts are allowed.

Choose a fixed $\rho>0$ so small that $\rho<1/8$ and throughout the lower hypothesis
$$
 a+2\rho<p_{h-2},\qquad a+1+2\rho<q_{h-2}.
$$
Put $R=\lfloor \rho b\rfloor$.

**Small entries.** From inputs at most $\rho B/4$ all heights remain below $RM$. Divide the decreasing clock into blocks of $M$ consecutive integers aligned at multiples of $M$. In each subtract the prefix weight from $c$, then increase the result by a multiple of $D$ to $c'\in(\delta+1-D,\delta+1]$. This weakens the upper inequality and preserves its congruence on the low clock. Use $j=M-1-(u\bmod M)$ and
$$
 Y=RM-1-w .
$$
For $0\le w<RM$ we have $s(Y)+s(w)=R-1+D(h-1)$, so that
$$
 Y'\ge F(Y)+1-(R+c')-s(j),\qquad Y-j-(R+c')\equiv d_i\pmod D . \tag{5}
$$
The limiting normalized cost is at most $a+\rho$ on every subsequence. The sign test in [DigitScales, Section 4](DigitScales.md) gives nonnegative limiting velocity throughout and a positive lower velocity on an initial part of the period, using an ordered lower envelope up to $RM$ to control increments. If it reaches $RM$, the reverse portion ends.

Consequently a full block begun at $w\le \rho B/2$ cannot reach $RM$ in the $w$ coordinate, and ends at $w\le\rho B/2$ if it survives. In fact the starting normalized $Y$ is at least $\rho/2-o(1)$, and over a full period it gains a positive fraction unless the reverse portion ends. A partial block from a fresh entry at most $\rho B/4$ likewise stays below $RM$ and returns to at most $\rho B/2$, by nonnegative limiting velocity. Each claim follows by taking a violating subsequence, stopping at a putative first failure. Starting such a portion at any later restart is covered by the partial-block claim. Induction over the blocks proves the small-entry bound.

**Larger entries.** For $c\le\delta$ and $v\ge h$ the bound from entries at most $b^v$ is
$$
 w<b^{v+2}. \tag{6}
$$
We prove this by strong induction on $v$. Use the pivot $P=b^{v+1}$. A nonnegative excess above it has coefficient $c+1$ by subadditivity, and the same phase condition with this coefficient. A fresh crossing has excess at most $(v+5)b$, using the largest possible image from below. For $v\le100h$ this is below $\rho B/4$ for large $b$, so the small-entry proof suffices.

Otherwise put
$$
 l=\lfloor v/2\rfloor,\qquad v'=\max(h,\lceil\log_b((v+5)b)\rceil).
$$
Then $v'<v$ and $l\ge2(v'+2)+6$ for large $b$. Split into aligned blocks of $b^l$ descending clocks. On any block other than the last block $[0,b^l)$ the positive prefix weight reduces the coefficient $c+1$ to at most $\delta$. The induction bound for the excess from $b^{v'}$ is $b^{v'+2}$. An inherited excess below this peak at a new full block first decreases until below $b^{v'}$ or until it ends, within the initial $b^{v'+2}$ clocks. Indeed their low costs are at least $D(l-v'-2)$, exceeding $D(v'+2)+\delta$ by more than one. This justifies the transfer of the bound to every block, including a truncated descent. On the final block, the at most $b^l$ steps add at most $(v+5)b$ each up to any first failure of (6). Since
$$
 P+b^{v'+2}+b^l(v+5)b<b^{v+2},
$$
there is no such failure. This proves (6).

## 4. Passing an arbitrary higher carry

Suppose the current state is in a strictly higher $B$-block than its clock and is still below a target $E=d b^n$ with $n\ge h$. If it starts at least at $B$, this condition holds initially. Otherwise Section 2 reaches it by clock $O_\epsilon(M)<B$. Let $k\ge h$ be the highest differing digit of the state and clock. Take $C$ the next multiple of $b^k$ strictly above the clock. Then $C$ has exact height $k$, and $C+b^k\le E$ by the single-digit form of $E$. We have $x\ge C$ at this time. Advance to clock $C$ unless the state first reaches the end of the common parent block of length $b^{k+1}$. Such an early hit either reaches the target or again leaves the state in a strictly higher $B$-block than the clock.

Before clock $C$ use
$$
 w=C-1-x,\qquad u=C-1-i .
$$
When $w\ge0$ and $w<b^k$ the two complements give exactly (4) with $c=\delta-1$. A fresh entry from $x\ge C$ has height at most $H=Dk+\delta$, since $s(x)\ge s(C)$ up to the end of the common parent block. For $H\le\rho B/4$ the small-entry bound gives $w<RM<b^k$ throughout. For $H>\rho B/4$ apply (6) with $v=\max(h,\lceil\log_b H\rceil)$. We have
$$
 w+1\le b^{v+2}\ll_\rho b^3 H<b^k .
$$
The last bound holds uniformly since $H>\rho B/4$ implies $k\gg_\rho b^{h-1}$. This justifies the complements by first crossing, and the state remains nonnegative until the new clock origin.

In the large-$H$ case recover a possible deficit at that origin. For $r=C-x>0$, $j=i-C\ge0$, while $r\le b^k$, $j<b^k$, we have
$$
 r'\le r+s(r-1)+\delta-Dk+s(j).
$$
Until recovery in the first $O_\rho(b^3)$ steps the two digit sums are $o(H)$, uniformly in this range of $k$, by $r\ll_\rho b^3H$ and $k\gg_\rho b^{h-1}$. Also $\delta=o(H)$. Thus the deficit decreases by at least $H/2$ per step, proving recovery within $O_\rho(b^3)=o(M)$ clocks. We may stop earlier on reaching $C+B$.

It remains to pass from a start at local clock $j=o(M)$ with $X=x-C\ge-\rho B$ to $X\ge B$. This covers both sizes of $H$. Until then use $-B\le X<B$. For $j<B$,
$$
 X'\ge X+S_h(X)+1-\delta-s(j),\qquad
 X-j-\delta\equiv d_i\pmod D. \tag{7}
$$
In fact the high prefix cancels for $X\ge0$. For $X<0$, $s(C+X)-s(C)=S_h(X)+D(k-h)$ and the extra term is nonnegative. It is important to retain the signed convention below zero.

Use the ordered lower envelope for (7) on $[-B,B)$. For any fixed number of $M$-clock periods, the clock prefix contributes only $O(1)$ to the cost. By (2) and the sign test of DigitScales the normalized lower path has nonnegative limiting velocity everywhere, with a fixed positive gain over each period unless it reaches the target. This includes an initial omission of $o(M)$ clocks. Thus it cannot descend to $-B$ and must hit $B$ in a bounded number of periods, strictly before clock $j=B$. The proof is again by subsequences, now allowing signed heights. A large positive boost on the original path can only give an earlier hit by envelope order.

We have reached at least $C+B$ while the clock is below $C+B$. This either reaches $E$ or restores the strictly higher block condition at a later clock. Each such passage takes a positive number of steps and ends before clock $E$ unless that target has already been reached. Repeating therefore proves the first assertion of the theorem at every height. The argument for arbitrary $k$ used the same $b_0$ and the same finite number of scales.

## 5. The bounded side at arbitrary entry heights

Suppose $\delta/b\ge\Lambda_b+\epsilon$. The return test in [DigitScales, Section 3](DigitScales.md) applies at height $h$, since $a>p_{h-1}$. On a block of $M$ clocks subtract its prefix and incorporate the prefix weight into the cost. For any effective cost at least $\delta$, reduce it by a multiple of $D$ to the interval $[\delta,\delta+D)$ and use the ordered upper envelope. Its limiting cost is still above $p_{h-1}$, so the same compactness argument supplies a uniform $\eta>0$. A full block begun at height at most $\eta B$ cannot reach $B$ or survive without a negative output. A partial block from any fresh entry $O_h(b)$ stays below $B$ and returns to at most $\eta B$ if present. This proves the first boundedness claim, allowing new entries at any point.

For the larger floors use strong induction on $r\ge h$, with the pivot $P=b^v$, $v=3r-1$. A fresh crossing from below injects at most $(v+4)b$ above the pivot. In any aligned block $i=Q b^j+t$ with $Q\ge1$ a nonnegative excess has upper cost $\delta+s(Q)-1\ge\delta$, by subadditivity. The phase condition translates with this cost.

For $v\le100h$ take $j=h-1$. No input reaches the pivot in the first block since
$$
 b^r+(v+4)b^h<P
$$
for large $b$. Each later block uses the preceding $M$-clock bound on the excess, since its fresh entries are $O_h(b)$. The total peak is below $P+B<b^{3r}$. For $v>100h$ take
$$
 u=\max(h,\lceil\log_b((v+4)b)\rceil),\qquad
 j=v-\lceil\log_b(2(v+4)b)\rceil .
$$
For sufficiently large $b$, $u<r$, $j\ge6u+4$ and $b^r+(v+4)b^{j+1}<P$. For the middle inequality it suffices to use $u\le h+2+\log_{10}(v+4)$ and $\lceil\log_b(2(v+4)b)\rceil\le2+\log_{10}(2(v+4))$ for $b\ge10$. The linear left side dominates these bounds at $v=100h$ and increases faster thereafter. Induction on each later block bounds the excess by $b^{3u}$ and returns it to $b^u$ if present at the endpoint. Again the peak is below $b^{3r}$.

Over the last $b^{3r}$ clocks before $b^n$, $n\ge6r+4$, the clock weight is at least $D(n-3r)$ and the state weight is at most $3Dr$. Since $\delta\ge-2b$, every continuing step decreases by at least one. Thus at the endpoint the state is at most $b^r$ if present, also with fresh starts. This closes the induction and the proof. $\square$

## 6. Application and limits

At drift $d=P-Ds-1+\delta$ with $P=b^s$, the physical state $(i+1)P-1-x_i$ in a row has the depth update (1) until leaving that row chart. The phase $x_i-i-\delta$ is the negative of the physical shifted residue, so the threshold uses the **negative cycle**. For large $b$ and fixed normalized margin, the theorem decides whether this comparison from the specified initial state forces passage through $P$, or is bounded from entries of size $O_b(s)$ at arbitrary clocks for all sufficiently large $s$. In the second case take $r=\max(h,\lceil\log_b(C_b(1+s))\rceil)$ so $3r<s$.

The result does not assign different thresholds to different rotations of one cycle. It does not tell us the integer clock of the last repetition near the transition, and it gives no identification of phases by itself. These distinctions matter for the general digital river conjecture. In particular the numerical bounds for the **third** digit at uniform phases in [UniformRotation](UniformRotation.md) give an upper estimate for $\Lambda$ there, not a two-sided estimate of that same precision for the all-depth value.

The [integer checks](verify_digit_scales.py) test the signed recoding, residue translation, envelope order and both directions across a high carry. They do not determine $\Lambda$ by finite simulation.
