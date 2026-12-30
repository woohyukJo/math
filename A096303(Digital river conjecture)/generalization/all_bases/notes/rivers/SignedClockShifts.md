# Aligning the phase with signed whole clocks

**Status.** Hand estimate with integer and rational checks. It uses the same return and entrance as [AllPeriods22](AllPeriods22.md). The new freedom is to match two sequences after moving by several whole clocks in either direction. The cost in the argument depends only on the remaining fraction of a clock. An affine differential equation bounds the loss at the two ends.

## 1. Comparison data

Keep the setting of [OrbitAverages](../comparison/OrbitAverages.md), including $B=2^{22}\le b<2B$, the reduced denominator $m$, the period $\ell$ and $P=b/\ell<56$. Write $G=R(1/2-x)$ for the first rotation of the affine field. Use the discrete rules of [DiscountedMotion, Section 1](../comparison/DiscountedMotion.md) with clock units $b$ and height units $b^2$. The input of each inequality is the actual ordered rule at the start of that note. Put
$$
       p_0=\delta+5.1h+E+25/b ,
$$
using the bound for $\delta$ in (4) of OrbitAverages, or an upper rounding. Assume $p_0\le.062$. The following slightly wider versions of the comparison will be useful.

* On $|A|\le1.31$ the comparison with $G(A)$ holds at price $p_0$ and with displacement allowance $1.16$.
* On $|A|\le3.25$ it holds at price $p'=1.07p_0$, again with allowance $1.16$. In fact on every interval of whole inputs with any starting clock, the lower height increment at cost at most $A-p'$ is at least that of the affine reference at $A$ from the same height minus
$$
             e_*=2p'+h/3+5.4h^2+13/b .                             \tag{1}
$$
The upper increment at cost at least $A+p'$ is bounded above with the opposite error.

To check these assertions, use Sections 2–5 of DiscountedMotion. The restrictions on $\delta,\eta$ there ensure a bound on $|z'|$ and the loss from the step multiplier. On the smaller domain $1.31+1.5+.062+1/2+8/b<5.1$. For the larger domain increase the maximum carrier $|A+1/2|$ from $3.57$ to $3.75$. In the Poisson integral (2) of OrbitAverages, a density shifts by at most $.12$ times its scale. Its ratio to the old density is at most $1+.12+.12^2<1.07^2$ by $2|x|\le1+x^2$ in scale units. The first endpoint estimate in (3) there stays fixed, and the second increases by a factor at most $3.75/3.57<1.07$. Thus $\delta$ increases by a factor at most $1.07$. Now
$$
             3.25+1.5+1.07\cdot.062+1/2+8/b<5.4 .
$$
Using $5.4$ in the time smoothing increases the total price by a factor at most $1.07$. Both uses are within the $8/b$ step allowance since $|A|+p'+1<4.32$. The comparison up to an arbitrary end in Section 5 of DiscountedMotion gives (1) before taking the displacement of a whole number of periods. An initial clock offset merely shifts the clock fraction in (3) there and changes the initial phase. The same weighted estimate holds. Finally $1+e_*<1.16$.

## 2. A bound for unmatched ends

Fix a common center $|A|\le3.181$ and a price $0<\eta_2\le.017$. Take a lower sequence $X$ at cost at most $A-\eta_2$ and an upper sequence $Y$ at cost at least $A+\eta_2$. By monotonicity we may compare at these two constants. Suppose their starting clock fractions are $t_X,t_Y$ and for some $0\le d\le 2\eta_2$ we have $t_X-t_Y\equiv d\bmod1$. Take equal duration $T$ in clock units, allowing either initial phase independently. Then
$$
       (\Delta Y)-(\Delta X)
        \le (.25+4p_0)T+.5-22/b .                                  \tag{2}
$$

Indeed compare to affine paths from the respective initial heights, at costs $A-\eta_2+p'$ and $A+\eta_2-p'$. These are in $[-3.25,3.25]$. Write $w$ for the upper reference minus the lower one. In the affine equations the extra clock difference is at most $d$. The difference between the two spatial staircase values is at least $\lfloor w\rfloor$ off integral $w$. At integral $w$ the derivative is zero almost everywhere on that level. Hence
$$
                   w'\le\{w\}+a,\qquad a=2p'=2.14p_0 .
$$
The time needed to increase by a full unit is at least $\tau=\log(1+1/a)$. More precisely put $\kappa=.25+4p_0$. Then $\kappa\tau\ge1$. To see this, $1/\tau=\int_0^1 a^x(1+a)^{1-x}\,dx$ is concave in $a$ by differentiation. Its tangent at $a=1/14$ has intercept below $.25$ and slope below $4/2.14$.

Integrate with the primitive of $1/(a+\{w\})$. For a positive net increase this gives
$$
 \Delta w-\kappa T
   \le\int_{w(0)}^{w(T)}\left(1-\frac{\kappa}{a+\{v\}}\right)\,dv
   \le 1+a-\kappa-\kappa\log((1+a)/\kappa).
$$
Every complete unit contributes at most zero. The last bound integrates the positive part through a full unit. No monotonicity of $w$ is needed. Adding $2e_*$ from (1) proves (2). Indeed $1+3a-\kappa-\kappa\log((1+a)/\kappa)$ is convex in $p_0$, by convexity of $x\log(x/y)$ in its two positive arguments. At $p_0=0,.062$ it is below $.492$, leaving more than $2(h/3+5.4h^2)+48/b$.

## 3. The common velocity

For any integer $n\ge0$ let $D_n$ be the largest cyclic gap between the points $jb\bmod\ell$ for $-n\le j\le n$. A singleton has gap $\ell$. Suppose
$$
     \eta_2\ge\frac{D_n+40}{2b},\qquad
     C_0\ge \max\left(1.16,\,1.5+(.25+4p_0)(n+1/P)\right).           \tag{3}
$$
At $n=0$ one may use $C_0\ge\max(1.16,1+1/P+22/b)$ instead.

We claim that on equal intervals of $N$ whole clocks starting at clock fraction zero, for any two initial phases,
$$
                         \Delta Y-\Delta X\le C_0 .
$$
Write $l_X,l_Y$ for the initial phase indices in order of doubling. Choose $s=jb+r$ with $|j|\le n$, $0\le r<D_n$ and $s\equiv l_Y-l_X\bmod\ell$. Such a choice follows by starting at the preceding point in the cyclic list, or at the point itself. Compare $X_i$ with $Y_{i-s}$ on their overlap. The phases agree, and
$$
             \{i/b\}-\{(i-s)/b\}\le r/b .
$$
Translate the upper heights by an integer so that at the start they are below or equal to the lower heights with difference less than one. As in [ClockMatching, Section 1](../comparison/ClockMatching.md), the adverse gap cannot increase while it lies in $(0,22/b]$, since $2\eta_2-r/b>22/b$. From a nonpositive gap the step bounds allow at most $22/b$ at the next input or output. Thus the unmatched gain on the overlap is at most $1+22/b$.

For $s\ge0$ compare the first $s$ lower inputs with the last $s$ upper inputs. For $s<0$ compare the last $-s$ lower inputs with the first $-s$ upper inputs. In **both orders** the lower starting clock minus the upper one equals $r/b$ modulo one. Thus (2) applies on the remaining interval of duration $|s|/b\le n+1/P$. For empty overlap use (2) directly on the two full intervals with $d=0$. This proves (3). For $n=0$, $s=r\ge0$ and the elementary endpoint estimate in ClockMatching gives excess at most $r/b$ on the ends.

Apply the unequal-length argument (3)–(4) in ClockMatching with this $C_0$. It compares repetitions of the two increment lists cut at all their boundaries. There is a common nonincreasing right-continuous field $F$ such that over $N$ clocks
$$
       \Delta X\ge NF(A)-C_0,\qquad
                \Delta Y\le N F_-(A)+C_0 .                          \tag{4}
$$
We use (4) for $|A|\le3.18$. Moreover we can arrange that
$$
 \begin{gathered}
          G(x+e)\le F(x)\le G(x-e),\\
    e=e_c=(p_0-\eta_2)_+\ \text{on } |x|\le1.26,\qquad
                         e=e_g=.067\ \text{globally}.              \tag{5}
 \end{gathered}
$$
Indeed the displacement estimates of Section 1 give the lower and upper locations in the interval of permitted velocities in (4) of ClockMatching. On the central interval compare at $x\pm e_c$ and use $e_c\le.046$ as required below. The comparisons extend a little beyond the central endpoints. For $|x|\le3.181$ use $x\pm e_g$ in the wider estimate since $e_g>p'$. Choose the median of $G$ and the two permitted bounds, then take right limits. Outside the latter range extend by $G(x-e_g)$ on the left and $G(x+e_g)$ on the right, cutting strictly beyond $\pm3.18$. This gives (5) by monotonicity and one-sided limits.

## 4. Entry inequalities

Here are the precise sufficient conditions used for $P<56$. In addition to (3) require $e_c\le.046$. Take
$$
       (k,r)=(3,.000322)\quad(e_c\le.018),\qquad
                     (4,.000370)\quad\text{otherwise}.
$$
Use the upper loss $\beta$ of [OrbitAverages, (6)](../comparison/OrbitAverages.md), so $g_*/b>1/2-\beta$, and keep $\beta\le.08$.

**Return profile.** Apply [CoupledRange, Sections 3.1–3.2](CoupledRange.md) with the affine field as the original mean, so the original discrepancy parameter in that proof is zero. The input used for its three higher fractional parts is $F$ from (4). For clarity, with $u=.581$, $v=.582$, $d_0=u-\log(1+u)$, $L=1+1/v$, put
$$
       R_j=\max\left(\frac{1}{L^j-1},
                         \frac{1-d_0}{(1+u)L^{j-1}-1}\right).
$$
The inequalities $R_k<.1$, $R_k+R_{2k}+2e_c<d_0$ and $.5-2e_g>1/k$ give the drop $F(x)-F_-(x+1+\theta)\ge1/k$ for $\theta>0$ by the two signs in that proof. Write $\bar p_2,\bar q_2,\bar d_2$ for the sign endpoints and width of $RF$. By (5) and (7) of CoupledRange,
$$
   \bar p_2\le .031408+e_c<.078,\quad
   \bar q_2-1\ge.0163-e_c,\quad
   \bar d_2\le \frac{(v-\log(1+v)+2e_c)(1+2e_g)}4<.066 .
$$
These comparisons use (5) through the first two sign intervals, contained in the central range. The geometric intercept $.5+\bar p_2+e_g$ is below $.85$. Hence the four-cell descent in CoupledRange applies with the same times and errors. For the initial gains $\min(z,1/2)/(k+2)$ the two-hit tests at $r-2/(b-1)$ are those of [ReducedDenominators](ReducedDenominators.md) at depth 19. They are included in [the entrance checks](verify_all_periods_22.py).

Thus for the final return with cost $a_3$ and width $w_3$, and some $0\le t\le.0036$,
$$
  w_3\le52/B+t,\qquad
     1+a_3-w_3\ge\bar q_2-2r-52/B+(52/3)t.
$$
In particular $-.031<a_3-w_3-r\le a_3<.078$. The straight upper comparison and signed line are valid by (5) and $.078+e_g<.5$. The final launch reaches at least $2/b$ from time $1/10$ onwards.

**Transfer.** Take $h_*>0$ with $bh_*\ge6000$, and put
$$
 D_*=224+15C_0,\quad R_*=(1.862 C_0/h_*+2D_*)/b,\quad
      \rho=kR_*,\qquad g_0=R_*+(3D_*+21)/b .
$$
The same conclusions hold with an increased $R_*$ or $g_0$ computed by upward rounding, keeping $\rho=kR_*$. Require
$$
        \rho\le.016,\quad g_0\le.006,\quad
       \eta=\eta_2+h_*+\frac{b}{b-1}(\rho+g_0)+2/b\le.0205 .        \tag{6}
$$
In the transfer of [ThreeDigits, Sections 2–3](ThreeDigits.md) the clock and height units at the top are $b^4$ and $b^5$. The pre-adjustment arguments have magnitude below $3.078$, except on the signed line with argument $a_3-r-1$. The lowest clock fraction pays the extra unit at a mismatch, leaving at most $\rho$ plus the adjustment $1/b$, so all costs in (4) fit $3.18$. The geometric bounds $-(x-.5+e_g)_+\le F(x)\le(.5+e_g-x)_+$ give $|Y'|,|1-Y'|<3.65$ on the references. Use speed $3.72$ for the continuous part with its geometric multiplier.

On each piece cut at the actual and shifted time seams there are at most two monotone parts and total height variation below $3.65$. Thus at most six staircase changes need consideration, counting both sides of a contact. At most fourteen omitted blocks cost $16/b$ apiece, and at most fifteen runs each cost an additional $C_0/b$. This is $D_*/b$ per piece. In [ReflectedWindows, (3)](../comparison/ReflectedWindows.md) the rate fits $1.862 C_0/(bh_*)$ since $bh_*/3.72>1500$ and $1.86\cdot3000/2997<1.862$. With at most $2T+3$ pieces and the mismatch gain $1/k$, adverse growth in duration $T$ is at most
$$
          R_*T+3D_*/b-(\rho T-\rho)/k<g_0-20/b .
$$
The larger shift and gap in (6) still satisfy the entry and reversal proof. In top units they are divided by $b^2$, with $11\rho+g_0<b$. In particular $K_*=bw_3+20$ has $K_*/b<.01$, the signed line covers the initial omission, and the one-strip reserve on each subsequent launch pays both costs. Use the two costs (4) and the higher-carry argument of ThreeDigits unchanged.

**Weight and conclusion.** Use the same $N\le1392$ and $\sigma=.963$ as in [AllPeriods22](AllPeriods22.md). Put
$$
   G_* = .5163-\beta-e_c-3r-\eta-120/b,\quad
   W_* = \max\{r+2\eta+1500/b,\ 96300/b\}.
$$
The estimates give the normalized speed gap at least $G_*+(52/3)t$ and normalized width at most $W_*+t$. Thus the test is again
$$
        20(W_*+.0036)\le.963,\qquad
                        .963 G_*>W_*\log(1+bW_*/.963).               \tag{7}
$$
As in OrbitAverages, the derivative bound on the interval of $t$ follows at $2B$. This proves the entrance criterion whenever (3), (5)–(7) pass. $\square$

## 5. Reproduction

The [rational checks](../comparison/verify_poisson_bound.py) include the tangent, the correction norms and the two radius tests. In [the integer test](../comparison/poisson_bound.h) $p_0$ and $\beta$ are the upper roundings already computed for the direct comparison. Try $0\le n\le64$ and obtain $D_n$ by sorting $jb\bmod\ell$ for $0\le j\le2n$, a rotation of the same set. Take $\eta_2$ to be the larger of the bound in (3) and $p_0-.046$, rounded up to millionths. The loop can stop at the first success. Larger windows are unnecessary for the asserted count.

For (6) take the larger of $6000/b$ and $\sqrt{1.862(k+1)C_0/b}$ rounded up to millionths. The cost, rate, gap and width are all rounded up. The subtraction in $e_c$ uses the chosen $\eta_2$ and the upper bound on $p_0$. The largest point before reduction is below $128\cdot 2B$, and the largest $C_0$ is below 34 since $1/P\le1$ and $p_0\le.062$. Hence the numerator $1862 C_0\cdot10^{12}$ before rate division is below $2^{56}$, with the smaller products also within 64 bits. The logarithm and the final comparison use the same integer operations as in OrbitAverages. A failure simply retains that denominator for the ordered phase check.
