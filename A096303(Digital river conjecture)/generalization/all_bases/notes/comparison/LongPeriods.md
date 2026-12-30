# Long periods at the common clock of length $b^4$

**Status.** Hand proof candidate with a [fixed integer and rational calculation](verify_long_periods.py). No radix, phase denominator, cycle or starting point is enumerated.

**Theorem.** Let $2^{22}\le b<2^{27}$ and let $\ell>b/40$ be the length of a nonzero doubling cycle modulo the odd part of $b-1$. Let $m$ be the reduced denominator of that cycle and $f=(b-1)/m$. Suppose $bf\ge2^{23}$. At every fixed integer drift $e\ge0$, two nonnegative starts with $x+e,y+e$ on that cycle meet under $n\mapsto n+s_b(n)+e$, allowing unequal iteration counts.

This supplies the denominator-independent estimate for long periods in [MiddleDepth](../rivers/MiddleDepth.md). The height is $b^5$, the clock length is $b^4$ and three fractional parts remain after the first velocity. The main estimate has two primitives. The first removes the high temporal frequencies at the **two ends** of a moving integral. The second removes the error in the mean on arcs with nonzero speed. A single bound on characters of projected doubling cycles then suffices throughout.

## 1. The first velocity

Put $B=2^{23}$, $P=b/\ell$ and $p=\lfloor P\rfloor$. The negative stable lift has phases $\alpha_i=\{2^ia/m\}$ with $(a,m)=1$, $m>1$ odd, $m\mid b-1$ and $\ell=\operatorname{ord}_m(2)$. Put $\nu=1$ for $b\ge B$ and $\nu=2$ below $B$, $B_\nu=B/\nu$, $E=\sqrt{\nu b}$. Then $f\ge\nu$, $m<b/\nu$, $\nu<P<40$ and $E\ge\sqrt B>2896$. This is why the same fixed frequency calculation works at the smaller bases on every proper divisor of $b-1$.

We use the lower and upper inequalities of [ClockMatching, (1)](ClockMatching.md), with arbitrary initial phase and height and with the step bound there. A nonincreasing right-continuous velocity $F$ at price $\eta_2$ will mean that for every $n\ge1$ and $|A|\le3.06$,
$$
 \begin{aligned}
  A_i\le A-\eta_2 &\quad\Longrightarrow\quad X_{nb}-X_0\ge nF(A)-C_0,\\
  A_i\ge A+\eta_2 &\quad\Longrightarrow\quad X_{nb}-X_0\le nF_-(A)+C_0,
           \qquad C_0=1.031.                                       \tag{1}
 \end{aligned}
$$
Here $A_i$ are the moving costs and the subscript minus denotes a left limit. Reducing to constant costs follows by monotonicity.

Let $f_{\rm u}(z)=1/2-z$. Sections 3–5 give a smooth decreasing field $\widetilde f$ with the unit translation law, integral zero on $[0,1]$ and $\|\widetilde f-f_{\rm u}\|_\infty\le d<.018$. With $G=R\widetilde f$ the first rotation velocity, they prove (1) with $F=G$ through $|A|\le3.07$ at price
$$
 \begin{aligned}
 \eta_s&=\alpha+K/E+260/b,\qquad
 \alpha=1/240+7/(24\cdot680),\\
 K&=\begin{cases}
   \min(33.9,34.2-.105p)&p<33,\\
   (35+p)/2&p\ge33.
 \end{cases}                                                       \tag{2}
 \end{aligned}
$$
We explain first how this estimate gives the theorem.

### Choosing the price

Set $x=0$ for $p<33$ and $x=.0026$ otherwise. Use
$$
        \eta_m=1/(2p)+20/b,\qquad
        \eta_2=\max\{\eta_s-x,\min(\eta_s,\eta_m)\}.
                                                                    \tag{3}
$$
There is a velocity as in (1) with $G(A+x)\le F(A)\le G(A-x)$ on the whole line. For $\eta_2=\eta_s$ take $G$. Otherwise $p\ge33$ and $\eta_2\ge\eta_m$. Apply [ClockMatching, (3)–(4)](ClockMatching.md) with this larger matching price, using $1+1/P+22/b<C_0$. The bounds $B_+(A)\le B_-(A)$ there satisfy
$$
            B_+(A)\le G_-(A-\delta),\qquad
            B_-(A)\ge G(A+\delta),\qquad \delta=\eta_s-\eta_2\le x.
$$
Indeed use (2) at the two displayed arguments. This works on a neighborhood of $[-3.06,3.06]$. Take the median of $B_+,G,B_-$, pass to right limits and extend past slightly wider cuts by $G(A-x)$ on the left and $G(A+x)$ on the right. Monotonicity and the two limiting inequalities give the assertion. The selection is simultaneous for all durations in (1).

## 2. Applying the entrance criterion

### A speed bound

Let $f_0(z)=\operatorname{avg}_i(\alpha_i-\lfloor z+\alpha_i\rfloor)$ and $\lambda=\min_z\operatorname{avg}_i\{z-\alpha_i\}$. Put $p'=p+1-\nu\ge1$. By [CosetEnergy, (3)](CosetEnergy.md) with $h=2896/p'$,
$$
      \lambda\ge\tfrac12-\|f_0-f_{\rm u}\|_\infty
        \ge\tfrac12-M,\qquad
      M=\frac{2(p+1)}{B_\nu}+\frac {p'}{2896\pi}\big(\log(2896/p')+1.82\big).
$$
Indeed $(1-\ell/\varphi(m))\sqrt m/\ell\le(P-\nu)/E\le p'/2896$. Use [PrimitiveReward, (2)](PrimitiveReward.md) at $h=1/350$, $u=1/1500$, $t_0=1/6000$. Use $p$ in place of $P$ and bound $b/(b-1)$ by $B_\nu/(B_\nu-1)$. The proof there bounds the time coefficients by $\sqrt m/b\le1/E$ after the period normalization, and the mesh mean square by $m/(12b^2)\le1/(12B)$. Use $1/2896$ and $1/(12B)$ respectively. Then $V<1$. Put
$$
 Z=\left(\frac12+\frac V{3(1-V)}\right)V_2,\qquad
 X_0=2U+Z/p,\qquad e_0=X_0+(10+\log B_\nu)/B_\nu,
 \qquad \beta=M+h+Z+\frac {B_\nu}{B_\nu-1}X_0+\frac{e_0}{1-e_0}.
$$
That proof with $X=bX_0$ gives $g_*/b>1/2-\beta$ for the least first coefficient of speed $b$. Indeed $\beta<.05$ ensures positivity of the trial parameter.

### Rotation and launch

Use [CoupledRange, Section 3.1](../rivers/CoupledRange.md) with $\delta=.018$ in the geometric estimates. For $u=.581-2\delta$, $v=.582+2\delta$, $L=1+(1-2\delta)/v$ and $A(z)=z-\log(1+z)$, the first width $d_1$ of $\widetilde f$ satisfies
$$
 .1034+2x<A(u)\le d_1\le A(v)<.137 .
$$
The expansion radii for drops $1/3$ and $1/6$ are at most $.098,.0054$ respectively. At $(j,s)=(3,.098),(6,.0054)$ we have $(L^j-1)s>1$ and $L^{j-1}(1+u)s>1+s-A(u)$. The zero plateau of $G$ contains $(.082+d,.92)$ since $.081-\delta+1-A(v)>.92$. The two radii and $.5-\delta-2x>1/3$ give
$$
           F(y)-F_-(y+1+\theta)\ge1/3\qquad(\theta>0).
$$
Using the actual $d$ for the translation relative to $f_{\rm u}$, the sign data of $RF$ satisfy
$$
      \bar p_2\le .031408+d+x<.053,\qquad
      \bar q_2-1\ge q_0=.0163-d-x,\qquad
      \bar d_2\le(.137+2x)(1+2\delta+2x)/4<.066 .
$$

Apply [BandEntrance, Sections 3–4](../rivers/BandEntrance.md) with $k=3$. Its two-hit launch (9) and [CircularReturns, (2)](../rivers/CircularReturns.md) give the following simultaneous upper bounds on $b(r_2,r_3,\tau)$ and the forbidden length $N$.
$$
 (u_2,u_3,u_*,N_0)=
 \begin{cases}
   (163,737,1310,543)&B/2\le b<B,\\
   (163,1007,1850,543)&B\le b<16B .
 \end{cases}
$$
The lower cost after all reductions exceeds $-.005$ since $q_0-(u_2+u_3+u_*+52)/b>-.005$. The upper cost is below $.053$. The inverse-time and straight upper estimates apply by $.5+.053+d+x<.85$. The geometric speed bound including the clock multiplier is at most $3.61$ by $(3.553+\delta+x)B_\nu/(B_\nu-1)<3.61$. In (10) of BandEntrance take
$$
           h_*=2.75/\sqrt b,\qquad c_*=1.82,\qquad
                         \eta=\eta_2+5.5/\sqrt b+310/b .                 \tag{4}
$$
Indeed $bh_*/3.61>350$, so [ReflectedWindows, (3)](../comparison/ReflectedWindows.md) gives the rate coefficient $3.61\cdot350/697<1.82$. With $D_*=18+7C_0<26$ the rate is bounded by $1.82C_0/(2.75\sqrt b)+52/b$. The clock and height shifts are below $.003$ and $.001$. Thus $3.053+.003+3/b<3.06$ suffices at a mismatch in (1), and $2.75+4(1.82)C_0B_\nu/(2.75(B_\nu-1))<5.5$ gives (4). The fixed numerator is at most $2+(4\cdot52+99)B_\nu/(B_\nu-1)<310$. We have $\eta<.020$, $\bar p_2+\eta+20/b<.179$. The linear bounds on $G$ from [LayeredProfile, (2)](LayeredProfile.md), displaced by at most $x$, give the same omitted-block charge $2.25-I/3$.

### Width

In (4) of [MiddleDepth](../rivers/MiddleDepth.md) we therefore have, by (11) of BandEntrance,
$$
 W=2\eta+(u_*+N_0+100)/b,\qquad
 G_*=\tfrac12-\beta+q_0-\eta-(u_2+u_3+u_*+120)/b,\qquad
                 \nu=52/3,\qquad t_*=.0036 .                      \tag{5}
$$
The bounds on $C,c,g_i$ follow by the same early exit, finite peak and [FastLines](FastLines.md) estimates. Use [AutomaticWeight](../rivers/AutomaticWeight.md) at $q=278528/\nu$, $j=\lfloor\sqrt q/2+q/160\rfloor$ and $\sigma=.970$. For $\nu=1$ the fraction exceeds $\sigma$ with auxiliary scalar 17 and $N_0$ enlarged to 1700. For $\nu=2$ take the auxiliary scalar 14 and the actual length bound 428 from [CircularReturns](../rivers/CircularReturns.md). The fraction is the third one of BandEntrance at exponent 22. Retaining 543 in (5) weakens only the estimate of the total width. With $n=\max(q,b(W+t)/\sigma)$ we need
$$
                 n/b<1/20,\qquad
                 (n/b)\log(1+n)<G_*+\nu t .                         \tag{6}
$$
The other size bounds hold for $\nu=1$ at $n/b=1/20$ since $b\le16B$. For $\nu=2$ also check $17n\le b$ and $\log(1+n)<12.92$ as in BandEntrance.

In each range $[B_\nu,B']$ of the launch calculation, check $\eta_s-x$ throughout. For $p\ge33$ also set
$$
       r=\left\lceil\frac{K}{1/(2p)-\alpha-240/B_\nu}\right\rceil,\qquad
       b_*=\min(B',\lceil r^2/\nu\rceil).
$$
Bound the minimum in (3) by $\eta_m$ through $b_*$ and by $\eta_s$ from $b_*$ if $b_*<B'$. Each tested price has nonnegative coefficients of $1,1/\sqrt b,1/b$. At $t=0,t_*$ and both endpoints in $b$ of each resulting interval the [rational checks](verify_long_periods.py) give (6) with margin greater than $.001407$ for $\nu=1$ and $.000801$ for $\nu=2$. This suffices by monotonicity for the size tests and convexity in $t$ and $\log b$ as in MiddleDepth, Section 3. For the latter, $b(W+t)>2534$ on these intervals. This proves the theorem from (2) by [EntranceChain, Section 5](../rivers/EntranceChain.md).

## 3. Projecting the frequencies

Refer to [PhaseEnergy](PhaseEnergy.md) for the Fourier notation. Put
$$
 T_v(k)=\frac1\ell\sum_{i=0}^{\ell-1}
       \exp(2\pi\mathrm i(k\alpha_i-vi/\ell)),\quad
 g=(|k|,m),\quad r=\ell/\operatorname{ord}_{m/g}(2).
$$
Use order one at modulus one. The time coefficient at the corresponding frequency of the held list is bounded by $|T_v(k)|$, including aliases. A starting rotation changes only its phase. Summing the repetitions and using the projected cycle modulo $m/g$ as in Section 1 of PhaseEnergy gives
$$
      T_v(k)=0\quad(r\nmid v),\qquad
      E |T_v(k)|\le P\,r/\sqrt g .                                  \tag{7}
$$
In fact the projected sum is at most $\sqrt{m/g}/(\ell/r)$ by additive orthogonality and constancy of its modulus on the orbit of $k/g$. The order ratio divides the kernel size of reduction on the unit groups, namely $\varphi(m)/\varphi(m/g)$. Reduction is onto by the Chinese remainder theorem. This size equals $d'\varphi(g/d')$, where $d'$ is the product of the prime powers in $g$ whose primes still divide $m/g$. In particular $(d',g/d')=1$ and $r\le g$.

Let $j$ be the odd part of $|k|$. All spatial indices $\pm 2^a j$ have the same $g,r$, with $g\mid j$. Define $g(j,r)$ as the smallest divisor $g$ of $j$ for which $r\mid d'\varphi(g/d')$ at some $d'\mid g$ with $(d',g/d')=1$. Omit empty choices. For any nonnegative weights on the signed spatial indices $0<|k|<120$ and $v=1,\ldots,n$,
$$
 \boxed{\quad
 E\sum_{v,k}a_{v,k}|T_v(k)|\ \le\
 P\sum_{\substack{1\le j<120\\j\ {\rm odd}}}
       \max_r \frac{r}{\sqrt{g(j,r)}}
       \sum_{\substack{1\le v\le n\\ r\mid v}}
            \sum_{|k|=2^a j}a_{v,k} .\quad}                        \tag{8}
$$
The inner sum uses all $a\ge0$ in range. Apply (7) with the actual ratio of each odd part before maximizing. This keeps the sparsity of the time frequencies when a large multiplier occurs. It also allows either time sign to be represented by reflecting $k$ since $|T_{-v}(k)|=|T_v(-k)|$.

### The four kernels

Use the spatial polynomials of [WeightedBand, Section 1](WeightedBand.md) with $N=120$ throughout. Their common angular cost is $1/240$. At $t=k/N$, $1\le k<N$, put
$$
 A_k=\frac{\pi t(1-t)}{\sin(\pi t)}+t\cos(\pi t),\qquad
 D_k=t\sin(\pi t),\qquad w_k=\frac{\sqrt{A_k^2+D_k^2}}{\pi k}.
$$
Use the residual $R$, derivative $D$ and jump $Z$ of [PhaseEnergy, (5)](PhaseEnergy.md) with no smoothing in time. At the endpoints use $J^\sharp$ of [TemporalPrimitive, (6)](TemporalPrimitive.md). In that lemma take $nP\ge680$. The two endpoint errors in its (5) cost at most $7/(24\cdot680)$ in the original units. Use $1.95\le c\le2.65$ for the scale in the real odd multiplier
$$
           L(y)=\operatorname{sgn}(y)\min(3|y|/c^2,1/c,1/|y|),
                  \qquad L(0)=0 .
$$
At a given slope apply (8) to each kernel times $w_k$, using both time signs at positive $k$. This accounts for both spatial signs by conjugation. The bounds are unchanged on reflecting the slope.

For $|v|>n$ keep the derivative tail (6) of PhaseEnergy with $H=4.65$, $T=680$. The same tail works for unit jumps and, multiplied by the absolute slope, for the residual. For $J^\sharp$ use
$$
 \frac1\pi\sum_{k=1}^{119}w_k\left[
   \log\frac{1+z_k}{1-z_k}
     +\frac{P\sqrt{o(k)}}T z_k\left(\frac1{1-z_k}+\frac1{1+z_k}\right)
                  \right],\qquad z_k=Hk/T ,
$$
where $o(k)$ is the odd part of $k$. Indeed at fixed slope the two differences from $1/y$ in absolute value are bounded by $1/(y-Hk)-1/y$ and $1/y-1/(y+Hk)$, $y=|v|P$. Each is decreasing above $T$. Bound the sum by its first possible term and integral divided by spacing $rP$, and use (7) with $1/\sqrt g\le1$, $r/\sqrt g\le\sqrt{o(k)}$. This proves the stated tail in units of $1/E$.

## 4. Integrating the error in the mean

After the two angular shifts the one-sided spatial polynomials give two full phase means with affine part $f_{\rm u}$ and Fourier coefficients $T_0(k)(\mathrm i A_k\pm D_k)/(2\pi k)$ at positive frequencies. Use the common field $\widetilde f$ with the same affine part and coefficients $\mathrm i T_0(k)B_k/(2\pi k)$, where
$$
    B_k=(A_k-\gamma tD_k)_+,\qquad
    \gamma=\begin{cases}3&p<33,\\6&p\ge33,\end{cases}\qquad
    h_k=\frac{\sqrt{D_k^2+(A_k-B_k)^2}}{\pi k}.
$$
The negative coefficients are conjugate. Write $H_0$ for either mean minus $\widetilde f$, and $\mathcal H$ for its periodic primitive of mean zero.

For a nonnegative list $a=(a_k)_{1\le k<120}$ put $a_k^*=\max_{j\ge k}a_j$, $\mathcal L(a)=\sum a_k^*$. For any positive weights $w$ put
$$
 Q(a,w)=\sqrt{\left(\sum_k a_k^2/w_k\right)
                     \max_{j\ {\rm odd},\,1\le j<120}
                                  j\sum_{j\mid k} w_k}.
$$
Here $w$ is a fresh list of test weights. Recall $p'=p+1-\nu$. Set $\Delta=2(p+1)/b$. The following upper bounds suffice with $s_k=2B_k$, $a_k=B_k/(\pi k)$ and $h'_k=h_k/(2\pi k)$:
$$
 \begin{aligned}
 \|\widetilde f-f_{\rm u}\|_\infty
    &\le d=\frac{p'}E \mathcal L(a)+1.8\Delta,\\
 \|1+\widetilde f'\|_\infty
    &\le d_s=\frac{p'}E \mathcal L(s)+250\Delta,\\
 \|1+\widetilde f'\|_2
    &\le\epsilon=\frac{p'}E\left(\frac12\sum_k(s_k^*)^2\right)^{1/2}
                   +250\Delta,\\
 E\|H_0\|_\infty&\le U=p' Q(h,w)+E\Delta \mathcal L(h),\\
 E\|\mathcal H\|_\infty&\le V=p' Q(h',h')+E\Delta \mathcal L(h').
 \end{aligned}                                                       \tag{9}
$$
Subtract the transform on all units from $T_0(k)$. The difference has the bounds in [CosetEnergy, (1)–(2)](CosetEnergy.md) with factor $(1-\ell/\varphi(m))\sqrt m/\ell\le(P-\nu)/E$. Apply partial summation with decreasing envelopes for the first two inequalities, and Parseval followed by partial summation with the squared envelope for the third. For the last two use Cauchy–Schwarz with the test weights, then the divisor maximum of CosetEnergy, (1). The removed unit term contributes at most $\Delta$ times the envelope sum by the Ramanujan sum bound of PhaseEnergy, since $2^{\omega(m)}/\varphi(m)\le2P/b$. We have $\mathcal L(a)<1.8$, $\mathcal L(s)<250$. In the computation replace $1/E$ by $1/2896$, $\Delta$ by $2\nu(p+1)/B$ and $E\Delta$ by $2\nu(p+1)/2896$, rounding up further as in Section 6. At $p\ge2$ the driver checks that the rounded bounds at $\nu=1$ also hold for $\nu=2$. The decrease from $p$ to $p-1$ in the first term pays for doubling the unit contribution. We keep the same names for these uniform bounds. In particular $d\le.01766$, $d_s\le.9824$, so the field is decreasing.

### A single primitive for the zero time frequency

Use the unwrapped argument $\xi$ of [CoherentSpectrum](CoherentSpectrum.md), its slope $u$, and an arbitrary constant angular shift $z=\xi+\theta$. Set
$$
          \rho_0=.4,\qquad L_0(u)=\frac{u}{\max(\rho_0^2,u^2)} .
$$
On a free arc $u'=a_0(\xi)u$ with $a_0=-\widetilde f'$, and
$$
 H_0(z)=
     \frac{d}{dt}\big(L_0(u)\mathcal H(z)\big)
      +(1-uL_0(u))H_0(z)-L_0'(u)u'\mathcal H(z).                    \tag{10}
$$
This also holds on waits where $u=1,u'=0$, using the actual derivative in (10). At the two knots of $L_0$ use either derivative bound. On a level set of a knot the derivative of the slope vanishes almost everywhere.

Use the following additions to the four scaled kernel sums at absolute slope $x$, with the absolute midpoint slope in the third line
$$
 \begin{aligned}
 D_0(x)&= V/\max(\rho_0,x)^2,\\
 R_0(x)&= U(1-x^2/\rho_0^2)_+ + xD_0(x),\\
 Z_0(x)&= V\min(2/\rho_0,\,1/\max(\rho_0,x-1/2)^2),\\
 J_0(x)&=2V/\max(\rho_0,x).
 \end{aligned}                                                       \tag{11}
$$
Indeed the residual in (10) is bounded in scaled units by $R_0(x)+D_0(x)|1-a_0(\xi)|x$ on free arcs. On a wait the residual vanishes. At a slope jump the primitive is continuous in its spatial argument and the multiplier changes. Its derivative bound gives $D_0$ per unit of variation. A unit jump also permits the bound $Z_0$ by the two endpoint values or the derivative across that interval. The two end contributions cost $J_0$. Thus (10) has exactly the same form of estimates as the time-dependent terms. A uniform loss $U$ per unit of time would ignore the disappearance of its coefficient for $|u|\ge.4$.

## 5. From kernel bounds to (2)

Use the unwrapped argument of [JumpSpectrum, Section 1](JumpSpectrum.md) for the reference with field $\widetilde f$ at $|A|\le3.07$. The slope satisfies $|u|\le1+|A+1/2|+d<4.65$. On the adverse strip, first compare the step arguments by monotonicity of the original floor rules. Apply the one-sided polynomials with the angular cost $1/240$ and integrate directly in time as in TemporalPrimitive. Restore the integer floors by translation. The step correction costs $12/b$ per time and $20/b$ in angle. The bounds in Sections 3–4 apply at every constant angular shift of the reference, without any time-centering charge.

Integrate the resulting four kernel bounds as in [CoherentSpectrum, Sections 2–4](CoherentSpectrum.md), with all errors in units of $1/E$. In detail use $\epsilon$ of (9) for the derivative error, add $24/2896\ge12E/b$ to the scaled rate, and retain the harmless $.001$ extra endpoint allowance of that calculation. With angular surplus parameter $\tau$ at shift $\tau/E$, let the resulting bound on an interval of duration $T'$ with $n'$ interior clock seams be $RT'+Sn'+J$, after accounting for the surplus. In addition, (5) of TemporalPrimitive costs $7/(24\cdot680)$ once in the original units. Either of the following scaled charges suffices:
$$
           2R+S+J+\tau,\qquad q(R+S)+J+S\quad(\tau=0).            \tag{12}
$$
The first choice uses the shifted clock at $(R+S)/E$ after trimming the partial mismatches. The second uses $n'\le T'+1$ on the fixed clock, with a permitted factor $q$ in CoherentSpectrum. If [SpatialFeedback](SpatialFeedback.md) is used, all its factors are at least $1.48$. For any selected factor at least $1.48$ the driver requires $(R+S)/2896<.01$ and $q(R+S)/2896<.012$, as required for that argument. Its assumptions on the field and the cost follow from (9) and the branch on which it is available.

Section 6 gives a choice with charge at most $K$ on every needed cost cell. The angular cost and endpoint cost, the charge in (12) divided by $E$, and $260/b$ for the step and strip allowances give exactly (2). Indeed the partial mismatch loss is at most $100/b$ as in [JumpSpectrum, Section 4](JumpSpectrum.md), and the bottom of the strip is $20/b$. The height ceiling is below
$$
                    \frac7{24\cdot680}+\frac{37}{2896}
                              +\frac{250}{B_\nu}<.014 .
$$
The full-period comparison of [ShiftedSeams, (1)](ShiftedSeams.md) thus gives displacement allowance $1.014<C_0$. This proves the spectral input to Section 1.

## 6. Reproducing the bounds

Run the following command in this directory with assertions enabled and a C11 compiler available.

```text
python -B verify_long_periods.py --grid --jobs 10
```

Without `--grid` the [driver](verify_long_periods.py) checks the scalar bounds, the spatial durations, (9), the tails, and the sufficiency of (2). The full calculation also proves the ceilings in (2). All period intervals are $[p,p+1]$, $p=1,\ldots,39$, with upper endpoints included in upper bounds.

### Spatial weights

Use the upper bounds on $A_k,D_k,w_k$ in [PhaseGrid](PhaseGrid.md) from [the shared driver](verify_phase_energy.py). To bound $B_k$ above use a lower bound for $\sin(\pi t)$ by twelve alternating terms at $3.14159\min(t,1-t)$ rounded down to ten decimal places. Bound $A_k-B_k$ by the smaller of the upper bounds for $A_k$ and $\gamma tD_k$. This gives upper lists for (9).

For $Q(h,w)$ initialize $w$ at the upper list for $h$. In each of four passes store $M=\sum w_k$ at the start. For successive odd $j=3,\ldots,119$, if $m_j=j\sum_{j\mid k}w_k>M$, multiply the entries at multiples of $j$ by $M/m_j$. At the end of a pass round up to billionths. This balances the divisor sums. Only positivity and the final value of $Q$ are needed. Round $d$ upwards to $10^{-5}$ and $d_s,\epsilon$ to $10^{-4}$. The scaled $U,V$ and the two tails are rounded up to millionths.

### Frequency calculation

For each $p$ and multiplier scale $c$ take a mesh $(L,D)$ as follows.

* Use $(32,64)$ at $c=1.95$.
* For the second choice use $(32,64)$ at $c=2.30$. At $p=4,11,12,13$ refine this second mesh to $(48,128)$, with $c=2.65$ at $p=4$.

The [C calculation](long_periods.c) takes $a=Lp,\ldots,L(p+1)-1$, $\kappa=LP/a$, $n=\lceil680L/a\rceil$, and all cells of length $1/D$ for $|u|/\kappa$ starting at zero through $4.65$. It uses the [shared interval kernels](phase_kernels.h) of PhaseGrid, Section 3, reserving the letter $p$ here for the integer band. The common contraction of $P$ and $u$ keeps the sign of every detuning. The upper magnitudes expand by at most $(a+1)/a$.

For the new endpoint kernel use the bounds on $|L(y)|/\sqrt k$ over the absolute detuning interval $|y|\in[l,h]$. The maximum is as in PhaseGrid and the minimum occurs at one of the two ends. Round the lower bound down using the upper square root. The subtracted magnitude in (6) of TemporalPrimitive is enclosed by
$$
             \left[\frac{.822v L}{n^2(a+1)},\ \frac{vL}{n^2a}\right],
                        \qquad 1\le v\le n .
$$
Use the two differences of opposite endpoints when the signs give subtraction throughout. Use the sum of the upper values when addition is possible. Both bounds use units $1/2000000$. The signs for $ku-vP$ at $u\ge0,v>0$ give addition if the detuning is positive. For $ku+vP$ they always give subtraction.

Round the four weighted kernels up to units $2^{-25}$. The computation of (8) increases $g$ over odd divisors of $j\le119$, considering all coprime splits of $g$ and all divisors of the corresponding kernel size. It retains the first admissible $g$ for each $r$. Round $r/\sqrt{g(j,r)}$ up on the grid of step $1/300000$, rounding the square root down on the same grid. After summing as in (8) charge the factor $(a+1)/L$ and round up to millionths. Maximize over $a$ and combine adjacent refined slope cells to length $1/64$.

### Motion and arithmetic

For a slope cell with lower endpoint $l$ use the enlarged upper endpoint $z=(l+1/64)(1+1/(Lp))$. Add the derivative tail to both derivative and jump, its product by $z$ to the residual, and the endpoint tail to the endpoint sum. In (11) use $D_0(l),Z_0(l),J_0(l)$ and $U(1-l^2/.4^2)_++zD_0(l)$. Select the slope and midpoint cells with the same enlargement as in [PhaseGrid, Section 4](PhaseGrid.md).

Use closed cost cells of length $.05$ from $-3.07$ to $3.07$, clipping the last one. Omit the open plateau $(.082+d,.92)$ by monotonicity. A cell straddling $.92$ may be restricted to the portion above it when the remainder is inside that plateau. Test each applicable branch by the motion formulas of CoherentSpectrum and the upward roundings of PhaseGrid. In its (5) test $\tau=\beta=0$, $k_0=0,.5,\ldots,8$, and on a mixed slope interval also $\tau=2,4,\ldots,14$, $\beta=12,24,48$, $k_0=0,1,2$. Take the least charge across both choices of multiplier and all these options **for each cost branch**, keeping one multiplier on the entire excursion.

The integer bounds of PhaseGrid still apply. In particular the raw detuning is below $1300DL$, $D\le128$, $L\le48$, and $3\cdot2000000\cdot270000^2<2^{63}$ covers the linear part of the multiplier. Each column sum over both signs is below $2^{28}$ at scale $2^{25}$. The rounded ratio multiplier is below 11 because $r/\sqrt{g(j,r)}\le\sqrt{119}$ before rounding. The product before dividing by $300000$ is bounded by $680\cdot2^{28}\cdot11\cdot300000<2^{64}$. At each odd part $j$ there are at most $n/r$ terms. Use its own column bound $3\cdot2^{25}\sum_{o(k)=j,k>0}w_k$ plus the number of its signed indices for rounding. These bounds sum to less than $2^{28}$. Since the rounded ratio multiplier is at most $r$, the sum after maximization is at most $n(2^{28}+1000)$ including roundings. With $n(a+1)/L<765$ the next upward rounding fits below $2^{42}$. Multiplication by a million is safe. The code checks the 32-bit output conversions and the defining integer inequalities for each square root after a floating-point suggestion.

Of the 39 comparisons the smallest slack in (12) is $.029821$ on $32\le P<33$, where the largest charge is $30.810179$ against $K=30.84$. The smallest slack in (6) occurs at $p=33$ for $\nu=1$ and $p=32$ for $\nu=2$. This finishes the calculation. $\square$
