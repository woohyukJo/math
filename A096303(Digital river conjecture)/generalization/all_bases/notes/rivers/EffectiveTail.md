# The meeting criterion at every integer radix at least $2^{256}$

**Status.** Hand proof candidate, including finite checks of inequalities with rational arithmetic. The bound is sufficient. No assertion about the least possible cutoff is intended, and this argument has not been verified in Lean.

For $s_b$ the base-$b$ digit sum put $T_e(x)=x+s_b(x)+e$, with $e\ge0$ an integer and $x\ge0$, $x+e>0$. Write $D=b-1=2^\alpha m$ with $m$ odd.

**Theorem.** For every integer $b\ge 2^{256}$, every $e$ and every pair of permitted starts,
$$
      \boxed{\quad
       \exists i,j\ge0:\ T_e^i(x)=T_e^j(y)
            \quad\Longleftrightarrow\quad
       \exists k\ge0:\ x+e\equiv2^k(y+e)\pmod m .
            \quad}                                                  \tag{1}
$$
Thus (1) holds simultaneously for all drifts and all starting values in the stated range. It also holds on the zero label in every base by [AlignedZero](../../../zero_cycle/notes/AlignedZero.md).

**Proof strategy.** [SingleCost, Sections 1–2](SingleCost.md) reduces the assertion to two comparisons at normalized costs separated by about $1/\log^2 b$. We establish those comparisons here with absolute constants. The finite number of digit scales needed at each radix comes from [EightRotations](../comparison/EightRotations.md). On the first six scales the comparison is controlled anew every four time periods. Above those scales the period counts decrease. This allocation is verified in [EffectiveScales](../comparison/EffectiveScales.md). No list of doubling labels is required, nor is the asymptotic choice of radix in Section 3 of SingleCost used.

## 1. The integer comparisons to prove

Fix a nonzero label and use the stable lift modulo $D$ of its negative. Let $d_i$ be a sequence of representatives in this cycle in doubling order. Use (1)–(9) of EffectiveScales, in particular its $R,p,h,\varepsilon,\tau,G,G_s$ and the sign threshold $\lambda$ for this cycle. Put
$$
 \delta_-=\lfloor b(\lambda-\varepsilon)\rfloor,\quad
 \delta_+=\lceil b(\lambda+\varepsilon)\rceil,\quad
 B=b^h,\quad M=b^{h-1},\quad \rho=\varepsilon/32 .
$$
Both costs have absolute value at most $2b$. At cost $\delta$ consider
$$
 x_{i+1}=F(x_i)+1-\delta-s(i),\qquad
     x_i-i-\delta\equiv d_i\pmod D,\qquad F(x)=x+s(x),\quad s=s_b.   \tag{2}
$$
Stop at a negative output. It suffices to prove a linear bound on all peaks from arbitrary clocks and floors at $\delta_+$, and the common early exit of [WeightedBridge, Section 1](WeightedBridge.md) at coefficient $1-\delta_-$. The relevant phase is required at the actual cost in each comparison.

We use upper and lower envelopes as in [DigitScales, Section 5](../comparison/DigitScales.md). At current height $x$ the lower envelope minimizes $w+S_h(w)$ over $w\ge x$ in the same progression modulo $D$ below the target. The upper envelope maximizes over $0\le w\le x$ on the progression. Here $S_h$ is the signed digit sum of EffectiveScales, allowing inputs in $[-B,B)$ for the signed lower rule. On this interval $-1\le S_h(w)\le Dh$, so a chosen argument differs by at most $Dh+1$. Monotonicity on the progression follows by inclusion of the choices. The updates preserve the required phase and bound the actual path until its relevant crossing. A negative output for an upper envelope also stops the dominated nonnegative portion. All uses below on a translated period have cost of magnitude at most $5b$ and clock digit sum at most $Dh$. Thus the increment bound $40hb$ of EffectiveScales holds, including a final output.

### Local consequences

At scale $2\le j\le h$ in a period of $b^{j-1}$ clocks use height units $b^j$ and local time $v\in[0,1]$. For a single strip with inputs $0\le x_i,w_i<b^j$, (6)–(7) of EffectiveScales give over any subinterval a lower displacement of at least
$$
             \int f_{j-2}(v+a-X(v)+e_j+\tau)\,dv-E_j ,             \tag{3}
$$
where $a$ is the normalized translated cost. The upper estimate uses the left limit, $-e_j-\tau$ instead of $e_j+\tau$, and $+E_j$. The cell oscillations are below $\tau/5$ and $m_i=0$, justifying the replacements also on a last step leaving the strip.

At $a\le\lambda-7\varepsilon/8$ use the concave reference $Y$ of [LinearMargins, (10)](../comparison/LinearMargins.md) at $r=\varepsilon/4$. On a portion starting at time $v_0\le b^{-1/2}$, $X(v_0)\ge0$, we have
$$
              X(v)\ge X(v_0)+Y(v)-v_0-E_j .                         \tag{4}
$$
Indeed while $0\le X(v_0)+Y-X\le\tau$, the argument in (3) is strictly below $\lambda-\varepsilon/4+v-Y$, by $e_j+2\tau<3\varepsilon/16$. Integrate from the last zero or the initial time. Since $Y(v_0)\le v_0$ and $v_0+E_j<\tau$, a first gap of $\tau$ is impossible.

For $j\ge3$ we have $Y(v)\ge4G$ on $[\varepsilon/16,1]$ as in [PowerMargin, (11)](../comparison/PowerMargin.md). Indeed (10) of LinearMargins gives at least $\varepsilon^2/(32768\cdot2^h)$ at one, and through $\varepsilon/16$ the reference velocity is at least $3\varepsilon/(8192\cdot2^h)$. For $j=2$ use instead $Y(v)\ge\varepsilon v/16$. This follows from $f_0(s+1)=f_0(s)-1$ and the integral argument of [ThirdMargin, Section 4](../comparison/ThirdMargin.md). It needs only $\varepsilon\le1/3$. The latter bound protects the path from time $1/4$ on, and $E_2<2^{-h-12}\varepsilon$ suffices.

For a **signed** lower portion at scale $h$ with $a\le\lambda-7\varepsilon/8$, any part of one period has displacement at least $-E_h$. On the initial $\varepsilon/8$ the lower bound is $G_s$ times the duration minus $E_h$. In fact the argument in (6) of EffectiveScales is at most
$$
              \sup_I v+a+e_h+2\tau
$$
since the signed integer part is bounded above by the height up to argument adjustment and cell variation. This is below $q_{h-2}$ by (3) there. On the initial segment it is below $\lambda-\varepsilon/64$, giving the extra gain. Similarly an **upper** portion at $a\ge\lambda+\varepsilon$ in the nonnegative band $[0,\varepsilon/8]$ has gain at most $E_h$ and in the final $\varepsilon/8$ has decrease at least $G_s$ times the duration minus $E_h$. Indeed its arguments are above $p_{h-2}$ throughout and above $\lambda+1+\varepsilon/64$ at the end. These estimates hold to the first attempted departure by (6), with the single-step oscillation covered by the same slack. In particular an entire signed lower period missing at most $b^{-1/3}$ of its beginning gains at least $G_s\varepsilon/16=4G$, unless the target is reached. Here $b^{-1/3}\le G/8$ and $E_h\le G/8$.

## 2. Initial ascent

For the lower comparison at $\delta_-$, put $I=\lceil\log_2(2b)\rceil+4<\sqrt b$. Start at $0\le i_0\le I$ with nonnegative count
$$
                    x_{i_0}=i_0+\delta_-+d_{i_0}+Dn_0,\qquad n_0\ge0 .
$$
We claim that $B$ is reached before clock $B$ without a negative output, counting a start already there. Use the lower envelope truncated at $B$. At intermediate scales $2\le j<h$ use target $(1-\xi_j)b^j$ with $\xi_j=\varepsilon\,2^{j-h}/32$. At $j=h$ take target $B$ and put $\xi_h=\varepsilon/32$ for the preceding protective strip. The allowance $Dh+1$ for a chosen argument fits at each intermediate scale since $\xi_2\ge\varepsilon 2^{-h-5}$ and $40h/b<\varepsilon 2^{-h-12}$ by EffectiveScales, (5). The actual target truncation applies at $h$. Thus (3) works before each target. Over the first $4/G$ periods at any scale the prefix adds at most $4/G<b\varepsilon/32$ to the cost, also by (5) there.

We prove the claim for each successive target within $4/G$ periods at its scale. If the path survives to the end of a first period it gains at least $G$ unless already successful, by (4). The same holds in every later period until the target. In each such period the starting height already exceeds the possible loss in (4). At level two the stronger first-period gain $\varepsilon/32$ is used. It remains to exclude a first negative output very early in the first period.

At level two, through the first quarter the envelope uses the actual $F$ at the inputs. It is nondecreasing on the required progression up to $b^2$ and larger arguments cannot improve the minimum here. In the coordinates $x_i=i+\delta_-+d_i+Dn_i$ the change of count is
$$
            \lfloor2d_i/D\rfloor-
                  \lfloor(i+\delta_- -n_i+d_i)/b\rfloor .
$$
This cannot be negative when $n_i\ge0$ since $i+\delta_-\le b/4+b/6<b/2$. A negative $i+\delta_-$ gives a positive increment directly. Otherwise the count protects nonnegativity. The remainder of the period is protected by (4).

For $j>2$ the previous target is reached before $\varepsilon b^{j-1}/16$ by the preceding estimate on $4/G$, or the initial height is already above it. To give a negative output before that clock the path must cross downwards through
$$
                [\,1-\xi_j,\,1-\xi_j/2\,]
$$
in units $b^{j-1}$. The time prefix at that scale contributes at most $\varepsilon b/16+1$ and the strip inputs fit below the top. On this strip the argument in (3) is at most
$$
                 \lambda-\varepsilon+\varepsilon/16+1/b
                           +\xi_j+e_{j-1}+2\tau<\lambda-\varepsilon/64 .
$$
Use (3) from the last arrival near the upper edge to the first crossing of the lower edge. Every full period gains positively, by the bound $G_s$ for the speed, using the stronger elementary $f_0(\lambda-\varepsilon/64)\ge\varepsilon/128$ at level two. The two partial ends can lose at most $2E_{j-1}$ in total. These errors and the edge steps of size at most $40h/b$ in the scaled coordinates sum to less than $\xi_j/2$ by (9) of EffectiveScales. This excludes the crossing. From time $\varepsilon/16$ onwards (4) protects the new scale. The induction follows, proving the claim since $4/G<b$.

## 3. Waiting for a higher carry

We supply the bounds at all higher orders to keep the radix condition explicit. Let $u$ decrease by one at each step of the reverse inequality
$$
 w'\le F(w)+c-s(u),\qquad
               w-u+c+1\equiv-d_i\pmod D,\qquad c\le\delta_-+1,      \tag{5}
$$
where $i$ increases. For fresh entries up to $\rho B/4$, all heights remain below $J M$ with $J=\lfloor\rho b\rfloor$. Indeed in each aligned descending block of $M$ clocks subtract the prefix weight from $c$ and increase the result by a multiple of $D$ to $c'\in(\delta_-+1-D,\delta_-+1]$. This only weakens the bound. At $j=M-1-(u\bmod M)$ and $Y=JM-1-w$,
$$
              Y'\ge F(Y)+1-(J+c')-s(j),\qquad
                         Y-j-(J+c')\equiv d_i\pmod D .
$$
The normalized cost is at most $\lambda-7\varepsilon/8$. Until the reverse portion ends use the lower envelope truncated at $JM$. A full block entered below $\rho B/2$ in the $w$ coordinate cannot cross $JM$ and returns below $\rho B/2$ by Section 1. A partial block from a fresh entry obeys the same ceiling and return by its loss bound alone. Here $JM\ge(\rho-1/b)B$ and $E_h<\rho/8$.

For $c\le\delta_-$ and entries up to $b^v$, $v\ge h$, one has $w<b^{v+2}$. Use induction with pivot $b^{v+1}$. Its nonnegative excess has coefficient at most $c+1$ with corresponding phase and fresh crossings up to $(v+5)b$. For $v\le100h$ the small bound suffices since $(100h+5)b<\rho B/4$. For $v>100h$ put $l=\lfloor v/2\rfloor$, $v'=\max(h,\lceil\log_b((v+5)b)\rceil)$. Then $v'<v$ and $l\ge 2(v'+2)+6$, using $\log_{10}(v+5)\le v/100$ for $v\ge1000$. In every aligned descending block of $b^l$ clocks except the last, a positive prefix reduces the excess coefficient to at most $\delta_-$. The induction bound from floor $b^{v'}$ is $b^{v'+2}$. An inherited excess at the next block first decreases below that floor or ends within $b^{v'+2}$ steps, since the initial costs are at least $D(l-v'-2)>D(v'+2)+\delta_-+1$. The last block can gain at most $(v+5)b$ per step before a first failure, and $b^{v+1}+b^{v'+2}+b^l(v+5)b<b^{v+2}$. This proves the bound, as in [AllDepthThreshold, Section 3](../comparison/AllDepthThreshold.md).

Now take any larger power target $P$. With the state ahead of the clock in distinct blocks of width $B$, let $k\ge h$ be the highest differing place and $C$ the next multiple of $b^k$ strictly above the clock. Then $C\le x<P$, $C+b^k\le P$ and $b^{k+1}\nmid C$. Wait until clock $C$ or an earlier exit through the upper boundary of their common parent of width $b^{k+1}$. Such an exit restores the strict block lead unless already successful.

During the wait $w=C-1-x$, $u=C-1-i$ obey (5) on nonnegative portions with $c=\delta_--1$, entering at most at $H=Dk+\delta_-$. This follows by the two complements and $s(x)\ge s(C)$ when still above $C$ in the common parent. For $H\le\rho B/4$ we have $w<JM$. Otherwise use $v=\max(h,\lceil\log_b H\rceil)$ to get
$$
                w+1\le b^{v+2}\le4\rho^{-1} b^3H<b^k .
$$
Indeed $H>\rho B/4$ implies $k>b^{h-2}$ by (2), and $4\rho^{-1}b^3H\le b^7 k<b^k$. This justifies the complements by first crossing.

At clock $C$ in the latter case recover any deficit $r=C-x>0$. At local time $j=i-C$ we have
$$
                 r'\le r+s(r-1)+\delta_--Dk+s(j) .
$$
While $r\le b^7 k$, $j\le 8\rho^{-1}b^3+1<b^5$, the digit costs are at most $D(8+\log_2 k)$ and $5D$. Thus the decrease is at least $H/2$ since $k>b^{h-2}$ and $\log_2 k+20<k/3$. Recovery fits in $8\rho^{-1}b^3+1<b^{-1/3}M$ steps.

We now start at local time at most $b^{-1/3}M$ with $X=x-C\ge-\rho B$. Up to attainment of $B$ in this coordinate we have
$$
 X'\ge X+S_h(X)+1-\delta_--s(j),\qquad X-j-\delta_-\equiv d_i\pmod D .
$$
On negative inputs the extra gain from the longer borrow is $D(k-h)$. Use the signed estimate of Section 1. The first $4/G$ periods have the required cost slack, every complete period including the shortened first one gains at least $4G$ in scaled height unless the target intervenes, and partial losses are at most $E_h$. Hence the lower envelope stays above $-B$ and attains $B$ before local clock $B$. This restores the lead in distinct $B$-blocks. Each new passage advances time and ends before clock $P$ unless it reaches $P$. Repetition proves the desired passage.

For initial clocks zero or one with negative count, the one-digit argument of [SingleCost, Section 3](SingleCost.md) gives a negative output by clock $I-1$. All sufficiently large starts through clock $I$ have nonnegative count. This proves the common early condition.


## 4. Arbitrary floors on the upper side

At $\delta_+$ use blocks of length $M$. On removing a clock prefix incorporate its weight into the cost, then reduce the result by a nonnegative multiple of $D$ into $[\delta_+,\delta_++D)$. This is an upper comparison with preserved phase on the new clock. The upper estimate at the end of Section 1 keeps an initial height at most $\rho B$ below $\varepsilon B/8$ throughout a full block and returns it to at most $\rho B$. A fresh entry anywhere up to $(100h+4)b<\rho B/4$ obeys the same ceiling and endpoint bound using just the partial gain estimate.

For completeness, for every $r\ge h$ the peak from arbitrary entries up to $b^r$ is below $b^{3r}$, with endpoint at most $b^r$ at a clock $b^n$ with $n\ge6r+4$ if present. Include all costs at least $\delta_+$ with the corresponding phase. Use induction with pivot $P_0=b^v$, $v=3r-1$. A crossing injects at most $(v+4)b$ on the excess. Removing a nonzero time prefix pays for the spatial unit, so the new cost is at least $\delta_+$ by subadditivity.

When $v\le100h$ the first $M$ inputs do not reach the pivot since $b^r+(v+4)b^h<P_0$. In every later block of length $M$ apply the preceding bounds on the excess, with the endpoint bound for a portion continuing into a further block. The peak is below $P_0+B$. For $v>100h$ put
$$
 u=\max(h,\lceil\log_b((v+4)b)\rceil),\qquad
               j=v-\lceil\log_b(2(v+4)b)\rceil .
$$
We have $u<r$, $j\ge6u+4$ and $b^r+(v+4)b^{j+1}<P_0$. For example $u\le h+2+v/100$ and $j\ge v-2-v/100$ by $\log_{10}(2(v+5))\le v/100$ for $v\ge1000$. The first block of $b^j$ clocks thus cannot reach the pivot. Each later one has excess below $b^{3u}$ with endpoint at most $b^u$ by induction. In both cases the total peak is below $b^{3r}$. To verify the endpoint assertion, the last $b^{3r}$ clocks before $b^n$ cost at least $D(n-3r)$, while the state digit sum is at most $3Dr$. Each continuing input decreases by at least one, also when restarts are permitted between portions. Hence the endpoint bound holds. This proves the induction.

Finally take a floor $H$ tending to infinity at this fixed radix. Use the first power $P_1=b^n$ above $H+(1+\log H)^{16}$. A first crossing of $P_1$ is delayed by at least $(1+\log H)^{16}/((n+4)b)$ inputs. Take $r=\max(h,\lceil\log_b((n+4)b)\rceil)$ and use blocks of length $b^{6r+4}=O_b(n^6)$, hence shorter than that delay for all sufficiently large $H$. Removing their nonzero clock prefixes pays for the spatial unit in the excess comparison. Each fresh crossing enters at most at $b^r$. The preceding bounds give an excess below $b^{3r}=O_b(n^3)$ and permit continuation at each block end. This gives a linear peak bound, also at bounded floors by monotonicity in $H$. Consequently $c_i\ge2-\delta_+$ for every exact finite-peak threshold on the cycle.

## 5. Conclusion

Equations (1)–(2) of EffectiveScales put the chosen margin in the required range of [SingleCost, Section 1](SingleCost.md). Sections 2–4 above supply both hypotheses there. The fixed-base implication now gives meeting on the arbitrary nonzero label for every external drift. All remaining choices of heights within that implication can depend on this fixed radix. Necessity follows since $T_e(x)+e\equiv2(x+e)\pmod m$ and doubling is invertible modulo $m$. With the zero-label argument this proves (1). $\square$

The [checks](verify_effective_tail.py) test the signs, numerical margins and translations, in addition to the scalar certificates in EightRotations and EffectiveScales. The result leaves the interval below this sufficient bound to other arguments. It gives no new classification of particular radices inside that interval.
