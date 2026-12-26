# A shrinking cost margin and a shrinking exceptional part of a row

Use the normalized comparison threshold $\Lambda(\mu_b)$ of [RotationIteration](RotationIteration.md), with $\mu_b$ uniform on any doubling cycle modulo $D=b-1$, divided by $D$. Set
$$
 \varepsilon_b=\exp(-\sqrt{\log b}/10),\qquad
 h=\lceil10+\sqrt{\log b}/5\rceil ,
$$
with natural logarithms.

**Theorem.** For all sufficiently large $b$ the full conclusion of [AllDepthThreshold, Section 1](AllDepthThreshold.md) holds with this $h$ and margin $\varepsilon_b$. Thus for $|\delta|\le2b$ the lower comparison, from its stated initial count, passes every target $d b^n$, $1\le d<b$, by its own clock if $\delta/b\le\Lambda(\mu_b)-\varepsilon_b$. On the side $\delta/b\ge\Lambda(\mu_b)+\varepsilon_b$, the upper comparison has the small-entry bound $b^h$ and the arbitrary-floor bounds there. Both the cycle and the target may vary with $b$.

The conclusion is asymptotic. The margin is explicit but no effective numerical value for the first sufficiently large base is claimed. In particular the margin in integer costs still grows with the base.

## 1. Quantitative substitutes for the fixed-scale arguments

We detail the transfer to all heights so that no dependence of an earlier compactness threshold on a varying margin is assumed. Throughout use the notation of [ScaleError](ScaleError.md) with $\varepsilon=\varepsilon_b$, $G=b^{-1/20}$ and $\lambda=\Lambda(\mu_b)$. The period error satisfies
$$
 E_j\le b^{-0.11}=o(G\varepsilon),\qquad 2\le j\le h .
$$
The preceding estimates are direct inequalities at the current cycle. The ordered lower and upper envelopes of [DigitScales, Section 5](DigitScales.md) satisfy (2) of ScaleError on the domains used below. Indeed a minimizing or maximizing argument differs by at most $Dh+1$, and each digit cost, including the clock cost on one period, is at most $Dh+O(b)$. A signed input down to $-b^h$ is allowed. We translate each new period back to time zero. All costs used after reduction in these applications have magnitude at most $5b$. The relevant time and position bounds at smaller scales hold on the portions before their indicated targets.

## 2. Passing the first $h$ levels

Suppose $\delta/b\le\lambda-\varepsilon$. For a target $b^k$, $2\le k\le h$, use the ordered lower envelope truncated at $b^k$ and stop at a hit. Put $\eta=\varepsilon/32$. At each intermediate level $2\le j<k$ use target $(1-\eta)b^j$. When an induction step at relative margin $\eta'$ invokes the preceding level, use $\eta'/2$ there. Starting at $\eta$ and halving at most $h$ times gives margins at least $\eta/2^h=b^{-o(1)}$. At the last level use $b^k$ itself.

For a period of $b^{j-1}$ clocks before this target, use the single strip at height $j$. The argument adjustment of at most $Dh+1$ fits at an intermediate level, and the last level has the actual truncation. In the first $\lceil4/G\rceil$ periods the clock prefix adds at most $\lceil4/G\rceil=o(b\varepsilon)$ to the cost. Thus (7) of ScaleError gives positive gain at least $G/2$ in scaled height by the end of a period, unless an earlier crossing or a negative output occurs. The initial clock $i_0\le\sqrt b$ in AllDepthThreshold costs at most $b^{-1/2}$ in scaled time. The bound excludes any first negative output at time $t\ge\varepsilon/16$ of the first period, and any in later periods since their starting heights are already at least $G/2$.

We exclude earlier failure by induction.

* At level two use the count $x=t+\delta+d_t+Dn$ while $t\le b/4$. Below $b^2$ the envelope uses the exact value $F(x)$. If $n\ge0$, then $t+\delta-n\le b/4+b/6<b/2$ by [BroadRows, Section 2](../rivers/BroadRows.md). The unit count equation of [CubeThreshold](CubeThreshold.md) therefore cannot decrease $n$. A negative $t+\delta$ gives positive actual gain, and otherwise the count suffices. This supplies the initial protection.
* At level $j>2$, let $\eta'$ be the current relative margin, taking $\eta'=\eta$ at the last level. By induction the preceding level reaches $(1-\eta'/2)b^{j-1}$ in at most $\lceil4/G\rceil b^{j-2}$ clocks, much earlier than $\varepsilon b^{j-1}/16$, unless it starts higher. To have a negative output before the latter time one must fall through the strip $[1-\eta',1-\eta'/2]$ at that preceding scale. While crossing it the prefix cost at the preceding scale has increased by at most $\varepsilon b/16+1$, since the prefix is still a single digit. The lower argument in (6) of ScaleError is at most
$$
 \lambda-\varepsilon+\varepsilon/16+\eta'+o(\varepsilon)<\lambda-\varepsilon/64 .
$$
Thus the gain is at least $G$ times the scaled length minus $E_{j-1}$ on each part of a unit period. A complete period gains positively. The two incomplete ends can lose at most $2E_{j-1}$ in total. One-step overshoots on the edges of the strip cost at most $40h/b^{j-2}$ in scaled units. These errors are $o(\eta')$, ruling out the fall. Formally one may run this induction from the specified top target downwards for the required margins, halving at most $h-2$ times.

It follows that every such target is reached in at most $\lceil4/G\rceil$ periods. To reach $d b^{k-1}$ by its own clock, use the first-period gain if $d<\lceil4/G\rceil$, since $bG/2>\lceil4/G\rceil$. Otherwise the full hit suffices. Targets below $b$ are handled by the initial count or the one-digit update as in AllDepthThreshold.

## 3. The reverse estimate and higher carries

Set $B=b^h$, $M=b^{h-1}$ and $\rho=\varepsilon/32$. In [AllDepthThreshold, Section 3](AllDepthThreshold.md) take $R=\lfloor\rho b\rfloor$. In the reflected comparison (5) there the upper bound for normalized cost is
$$
 (R+\delta+1)/b\le\lambda-\varepsilon/2 .
$$
While the reflected height is between zero and $RM$, the last part of ScaleError gives loss at most $E_h$ on every partial period and gain at least $G\varepsilon/16$ on a full period, in units of $B$. For this comparison one may truncate the lower envelope at $RM$. This proves the two required reverse bounds. A full period from $w\le\rho B/2$ keeps $w<RM$ and returns it to $\rho B/2$ or below. A fresh entry up to $\rho B/4$ can start anywhere since $E_h=o(\rho)$.

The larger-entry induction in that section uses only
$$
 (100h+5)b<\rho B/4,\qquad
 \lfloor v/2\rfloor\ge
 2\max(h,\lceil\log_b((v+5)b)\rceil)+10\quad(v>100h)
$$
and the elementary last-block bound there. These inequalities hold uniformly for large $b$. Thus (6) there holds at every $v\ge h$.

At a high carry of order $k\ge h$, use $H=Dk+\delta$ as in Section 4 there. For $H>\rho B/4$ the recovered deficit is bounded by $4\rho^{-1}b^3H$ using the larger-entry estimate. This is below $b^k$ uniformly since $k\gg \rho b^{h-1}$. The recovery interval takes $O(\rho^{-1}b^3)$ clocks, since
$$
 b\big(1+\log_b(4\rho^{-1}b^3H)\big)=o(H)
$$
uniformly in this range. This interval is shorter than $b^{-1/3}M$. For smaller $H$ the signed restart is directly at height at least $-\rho B$.

In the signed local ascent (7) of AllDepthThreshold the lower normalized cost is at most $\lambda-\varepsilon/2$ for the first $\lceil64/(G\varepsilon)\rceil$ periods. Indeed only a single prefix digit is added, of size at most $64/(G\varepsilon)+1=o(b\varepsilon)$. The initial omission is within the allowance in ScaleError. Each period gains at least $G\varepsilon/16$ unless the next level has been reached. A partial period can lose at most $E_h$, so the lower envelope cannot leave through $-B$. This gives the next hit well before the end of $B$ clocks. All the subsequent passages to a single-digit target use precisely the same estimates, with no bound on $k$.

## 4. The upper comparison

If $\delta/b\ge\lambda+\varepsilon$, reduce the effective cost of each aligned $M$-clock period into $[\delta,\delta+D)$ as in [AllDepthThreshold, Section 5](AllDepthThreshold.md). Use the upper conclusion of ScaleError. From initial height at most $\varepsilon B/32$ a full period stays below $\varepsilon B/8$ and returns to $\varepsilon B/32$ or below if still present. Indeed the early increase is at most $E_h B$ and the final part loses at least $(G\varepsilon/8-E_h)B$. A fresh entry of size $(100h+4)b$ or smaller at any clock obeys the same ceiling and endpoint bound by the partial-period estimate. These are all the bounds required in the induction in Section 5 there, even though we no longer insist that an uninterrupted full period must terminate. Its floor argument is uniform since $h=O(\sqrt{\log b})$, all small cases have $v\le100h$, and for $v>100h$ its inequalities hold with room to spare. This proves the theorem. $\square$

## 5. Consequences for the physical map

All thresholds for the exponent of a power in the following consequences may depend on the base.

* In [SublinearExponent](../rivers/SublinearExponent.md), use the present margin on each side. With its notation,
$$
 R_b(e;X)\ll_b H_X^{2b\varepsilon_b+5}.
$$
Indeed the marking weight $p$ is at most $2b\varepsilon_b+2$, and recording the possible heights costs three further powers.
* In [BroadRows](../rivers/BroadRows.md) take the width loss parameter there to be $8\varepsilon_b$. This is less than $1/8$ eventually and its comparison margin is exactly $\varepsilon_b$. The rounding in its two costs is covered by $b\varepsilon_b\to\infty$. In particular for a prescribed label the guaranteed fraction on the right of each row is at least $1-8\varepsilon_b$ up to the integer endpoint convention. For all labels it is at least $17/24-8\varepsilon_b$.
* The criteria for the two kinds of groups in [RowRegions](../rivers/RowRegions.md) now leave at most $2b\varepsilon_b+1$ groups between them.

The same-label estimate for a fixed base still permits a gap of positive relative size. No boundedness of $R_b(e;X)$ independent of $X$ or equality of different corrected phases follows.
