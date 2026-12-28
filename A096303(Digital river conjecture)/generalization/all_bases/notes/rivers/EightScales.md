# Eight digit scales and an explicit meeting theorem

**Status.** Hand proof candidate with rational arithmetic checks, extending [EffectiveTail](EffectiveTail.md). The scalar enclosure is independent of the individual labels. No Lean verification of this extension is claimed.

**Theorem.** In every integer base $b\ge2^{128}$, write $b-1=D=2^\alpha m$ with $m$ odd and use the base-$b$ digit sum $s$. For $e\ge0$ put $T_e(x)=x+s(x)+e$, allowing $x\ge0$ with $x+e>0$. Then
$$
    \boxed{\qquad \exists i,j\ge0:\ T_e^i(x)=T_e^j(y)
                      \quad\Longleftrightarrow\quad
             \exists k\ge0:\ x+e\equiv2^k(y+e)\pmod m .\qquad}      \tag{1}
$$
This bound on the base is sufficient. The theorem leaves a finite range of bases for other arguments.

We need only $2^{128}\le b<2^{256}$. Use the stable lift of the negative of an arbitrary nonzero doubling cycle modulo $m$. Write $\ell$ for its period, $\Lambda$ for the limiting cost and $p_j,q_j$ for the sign endpoints of [RotationIteration](../comparison/RotationIteration.md). In this proof $d_j=1+p_j-q_j$ denotes a width, not an individual phase. The two numerical estimates we use are [RelativeWidth, (1)](../comparison/RelativeWidth.md) and [DirectionalDrop](../comparison/DirectionalDrop.md). The first bounds the width that has to be resolved in terms of the separation of two speeds. The second controls how much of that separation is lost in passing from one digit scale to the next.

## 1. Two costs suffice

Put $\lambda=1-\sup_z\operatorname{avg}\{z+x_i\}$ for phase fractions $x_i$ and $\omega=\lambda+\Lambda$. Use two choices of accuracy:
$$
 \begin{array}{c|ccc}
                &\varepsilon &\tau_2&e_2\\ \hline
 \ell\le b\,2^{-38} &2^{-20}&\varepsilon/64&\varepsilon/64\\
 \ell> b\,2^{-38}   &2^{-11}&\varepsilon/16&\varepsilon/8 .
 \end{array}                                                       \tag{2}
$$
The smaller number in the first column of accuracies is possible because an entire cycle can then be included in a short cell. The larger accuracy allowance in the other case uses $\omega>0.43$.

Take
$$
     \delta_-=\lfloor b(q_6-1-\varepsilon)\rfloor,\qquad
     \delta_+=\lceil b(p_6+\varepsilon)\rceil,\qquad C=1-\delta_- .
$$
In the comparison $x'=x+s(x)+1-\delta-s(i)$ use the phase $x-i-\delta$ on the chosen lift. It suffices to prove common early exit at $C$ and a linear upper bound on exact peaks at $1-\delta_+$. Indeed these give $2-\delta_+\le c_i\le C$ on all minimal rotation orbits for their exact finite-peak thresholds. With $c=\min c_i$ and $g_*=\min g_i$ for the first speed-$b$ coefficients we obtain
$$
 \Delta=C-c\le b(d_6+2\varepsilon)+1,\qquad
               g_*-c>b(\omega-2^{-14}-d_6-\varepsilon)-2 .         \tag{3}
$$
For the second bound use $q_6-1\ge\Lambda-d_6$ and RelativeWidth. We also have $\max_i g_i-c<0.68b$, $C\le\lceil b/3\rceil$ and $c+D-1\ge\lceil b/2\rceil+8$ by $-1/8\le\Lambda\le1/6$, $d_6\le2^{-13}$ and [FastLines](../comparison/FastLines.md).

For [WiderGap](WiderGap.md) take $N$ as there, $U=\Delta+N+1$, $W=\Delta+2$ and $r=b^{-1/(g_*-c)}$. We have $N\le3\cdot256^2$ and $W\le U$, $U+W+2\le b$. Moreover
$$
                 U\log(1/r)<0.46 .
$$
For the first row of (2) divide (3) by $b\omega$ and use $\omega\ge1/512$, $d_6/\omega\le3/2048$ and $\log b<178$. For the second row use $\omega>0.43$ and $d_6\le2^{-13}$ directly. The [rational checks](verify_eight_scales.py) include the two upper ratios. Hence $L_r r^{g_*-c}<1$ and
$$
               r^{-U}+r^b<\exp(0.46)+0.001<1+\exp(-0.46)\le1+r^W .
$$
This proves the sufficiency of the two comparisons.

## 2. The finite comparison parameters

Use the signed rules and notation in [EffectiveScales, Section 2](../comparison/EffectiveScales.md), with $h=8$ and
$$
 \begin{gathered}
       \tau=2^{-26},\quad \eta_2=e_2+3\tau_2,\qquad
       e_j=\eta_{j-1}+\tau/2,\quad \eta_j=e_j+7\tau/2
                                             \quad(3\le j\le8),\\
             N_2=\cdots=N_6=2^{93},\qquad N_7=N_8=2^{65},\\
        G=2^{-22}\varepsilon^2,\qquad G_s=2^{-17}\varepsilon .
 \end{gathered}                                                     \tag{4}
$$
Thus $\eta_j\le7\varepsilon/16$, $e_j+2\tau<\varepsilon/2$ for $j\ge3$, $G_s\varepsilon=32G$, $4/G\le N_7$ and $N_6/b\le\tau/512$. Use the following domain instead of the larger one in EffectiveScales:
$$
  |a|\le3+2(8-j),\quad 0\le v\le N_j,\qquad
    |X|\le12(N_j+1),\qquad |x_{i+1}-x_i|\le11b,\quad |w_i-x_i|\le9b .
                                                                    \tag{5}
$$
Here $a$ is the normalized cost, $v$ the scaled time, and $X$ the interpolated height. These increment bounds hold for the ordered envelopes used below. The minimizing or maximizing argument differs by at most $8D+1$. Using the current input itself as a competing argument, the extremal value minus that input is between $-1$ and $8D$. The original or reduced cost has magnitude at most $2b$ and the clocks within a translated period cost at most $8D$. All subsequent cell translations keep the increments unchanged.

The desired period assertion is (8) of EffectiveScales for every $1\le n\le N_j$ and $2\le j\le7$. In any unit period use $V=20$ as an absolute bound on the speed of the reference by [GeometricThreshold, (2)](../comparison/GeometricThreshold.md). Use the same two one-sided comparisons with a reference begun at $Y(0)=X(0)$ and with cost $a+\eta_j$ on the lower side or $a-\eta_j$ on the upper side.

## 3. The first scale

Write $Z(v)=\{v\}+a-X(v)$ and take $m_i=\lfloor x_i/b^2\rfloor$ on each time step. On any subinterval of one period we have the lower displacement bound
$$
                     \int (f_0(Z(v)+e_2)-m_i)\,dv-E_2 ,             \tag{6}
$$
and the upper one with $f_{0,-}$, $-e_2$ and $+E_2$, with
$$
           E_2=\varepsilon/60000\quad\text{or}\quad
                    E_2=\varepsilon/7000                            \tag{7}
$$
respectively for the first or second row of (2). In (6) the integer $m_i$ can change at every step. The count formula in EffectiveScales, Section 3, has floor argument $Z(v_i)+\alpha_i$ with adjustment of magnitude at most $32N_2/b\le\tau/16$, where $\alpha_i$ is the current phase fraction. This uses (5) when estimating the count divided by $b$. On each cell below, round the argument without $\alpha_i$ up to a constant for a lower comparison or down to a constant for an upper one. The adjustment and the oscillation of $Z$ together are less than $e_2$. After using the cycle average, restore the term $-m_i$ in the integral by $f_0(z+k)=f_0(z)-k$.

For the first row of (2) take consecutive cells of exactly $\ell$ steps with at most one shorter last cell. The oscillation is at most $12\ell/b$. Each full cell has exact mean at the rounded argument. On the remaining cell the unnormalized discrepancy is at most $2\ell$, by the telescoping term and the range of the fractional part. The endpoint conversion from count to scaled height is made once on the entire requested subinterval. It costs at most $100/b$ including the two partial time steps, or $200/b$ with the integrals at the ends. Indeed the count multiplier is $(b-1)/b^2$, the rounded summands including $-m_i$ have magnitude at most $20$ and the endpoint error in the old coordinates is at most $2/b$. This proves (7) since $2\ell/b+200/b<\varepsilon/60000$.

For the second row use cells of $\lfloor b\varepsilon/128\rfloor$ steps, shortening at the endpoints. The oscillation is at most $12\varepsilon/128$. The number of cells is at most $129/\varepsilon$. By [RelativeWidth, (3)](../comparison/RelativeWidth.md) and the telescoping phase difference, the normalized discrepancy per cell is at most $2^{-42}+1/b$. Now
$$
             (129/\varepsilon)(2^{-42}+1/b)+200/b<\varepsilon/7000 .
$$
This proves (6)–(7).

On the strip $\tau_2\le Y-X\le2\tau_2$ we have $m_i\le\lfloor Y(v)-\tau_2/2\rfloor$ throughout each full step. Also $Z(v)+e_2\le\{v\}+a+\eta_2-Y(v)-\tau_2$. Hence (6) gives the surplus comparison (4) of [FourPeriods](../comparison/FourPeriods.md). For the opposite sign use $m_i\ge\lfloor Y(v)+\tau_2/2\rfloor$ with the reversed argument inequality. The endpoint allowances in (7) include dropping any two partial steps.

The surplus over four periods is at least $\tau_2/(4V)$ here. During a spatial crossing of Section 1 of FourPeriods the surplus is at least one. In Section 2 there the argument integral over a unit interval is exactly $\tau_2$ by the translation of $f_0$, giving at least $\tau_2/(1+V)$ in time. In both rows of (7), $4E_2<\tau_2/(4V)$ and $5E_2<\tau_2$. Thus the first comparison holds through any requested number of periods as in EffectiveScales, giving the desired period assertion.

## 4. The higher scales

Apply the cell translation of EffectiveScales, Section 4, with period counts from (4) here and clipped end groups as there. The exact cost change after rounding the spatial origin, in normalized units, differs from $Z(v_{\rm start})+m$ by at most $32N_6/b\le\tau/16$ with the chosen extremum $m$ of the integer parts. Indeed the rounding and prefix errors are bounded by $(1+|m|+\lfloor v\rfloor)/b$ using the translation there. The cell length is at most $N_6/b$. Thus the oscillation of $Z$ is at most $12\tau/512$ and that of $Y$ at most $20\tau/512$. The normalized cost changes by less than two, since $\{v\}\in[0,1]$ and $m-X(v_{\rm start})$ lies between $-1-\tau/8$ and $\tau/8$. The translated height starts in $[0,1)$ and has speed bounded by 11. These facts verify (5) at the preceding level.

The allowance $e_j-\eta_{j-1}=\tau/2$ gives the local inequalities (6) of EffectiveScales. In transferring the period assertion, use its unrounded displacement error $1+2\tau_{j-1}$, with $\tau_{j-1}=\tau$ for $j>3$. This follows directly from the strip comparison and the endpoint error one in the finite velocity inequalities. There are at most $b/N_{j-1}+1$ groups. The two omitted end blocks have combined length at most $2/b$. Thus the error per whole or partial period is bounded by
$$
         (1+2\tau_{j-1})(1/N_{j-1}+1/b)+100/b< E_j=2/N_{j-1}.
$$
Within a comparison strip of width from $\tau$ to $2\tau$ the small oscillations and the adjustment $\le9/b$ give the same two floor inequalities as in EffectiveScales. The allowance $\eta_j-e_j=7\tau/2$ pays for the height gap, the oscillations and a remaining argument separation of $\tau$. Hence the surplus comparison applies.

For $3\le j\le6$, DirectionalDrop at the input index $j-2\le4$ gives $c=2^{-26}$ in (1) of FourPeriods. Now $4E_j\le4\cdot2^{-92}<c\tau^2/(16V)$ and $5E_j<\tau$. For $j=7$ we only need $N_7 E_7=2^{-27}<\tau$. The induction proves the period assertion with the stated displacement errors, and the local inequalities through $j=8$. In particular $E_j\le2^{-64}\le G/4$ for $3\le j\le8$.


## 5. Carry and floor estimates

We give the details for using [EffectiveTail, Sections 1–4](EffectiveTail.md) with these constants and the asymmetric costs of Section 1. The final sign tests now refer directly to $q_6-1$ and $p_6$. No estimate of their individual distances from $\Lambda$ is needed.

* On the lower side every translated period of cost at most $q_6-1-7\varepsilon/8$ in normalized units also has cost at most $\Lambda-7\varepsilon/8$. For the single-strip ascent use the reference at $\Lambda-\varepsilon/4$ in (4) of EffectiveTail. For $j\ge3$ the argument error $e_j+2\tau<\varepsilon/2$ leaves strict slack between the reference and the actual integrand until a gap of $\tau$ is reached. On the first scale use (6) with $m_i=0$ and $e_2+\tau_2\le3\varepsilon/16$. The initial omission at any ordinary scale is at most $b^{-1/2}\le G/4$. In fact it is at most $(\lceil\log_2(2b)\rceil+4)/b$ even at the first scale. Together with (7) or $E_j\le G/4$ this precludes the relevant gap.
* The constants $c_0,\ldots,c_6$ in [LinearMargins, (9)](../comparison/LinearMargins.md) are at least $2^{-14}$. At $j\ge3$ the reference through local time $\varepsilon/16$ has velocity at least $3\varepsilon\,2^{-14}/16$. Its final height is at least $2^{-14}\varepsilon^2/64$ by (5) of LinearMargins with $r=\varepsilon/4$ and the initial interval average, also in the straight line case. By concavity the height from $\varepsilon/16$ on is at least $3G$. At $j=2$ retain the first-quarter count protection and the reference $\varepsilon v/16$ of EffectiveTail. Each completed period of the climb therefore gains at least $G$ unless the target has intervened, and the first scale gains at least $\varepsilon/32$.
* For $2\le j<8$ take the intermediate targets $(1-\xi_j)b^j$ with $\xi_j=j\varepsilon/128$, and put $\xi_8=8\varepsilon/128$. An earlier fall through the preceding protective strip would cross from $1-\xi_{j-1}$ to $1-\xi_j$ in the preceding units. The width $\varepsilon/128$ exceeds the sum of $2E_{j-1}$ and two edge steps of size at most $11/b$. The normalized argument on this strip is at most
$$
          \Lambda-\varepsilon+\varepsilon/16+1/b
                         +\xi_j+\varepsilon/2<\Lambda-\varepsilon/8 .
$$
  Hence a full period gains by the linear speed bounds, using $f_0(\Lambda-\varepsilon/8)\ge\varepsilon/16$ at level two. The argument adjustment $9/b$ fits inside the available margin below the top. This proves the same initial ascent, since $4/G<b\varepsilon/32$.
* At $j=8$ on the lower signed strip the velocity argument is at most $q_6-1-7\varepsilon/8+\{v\}+\varepsilon/2$, with the local supremum of fractional time understood. Thus the speed comparison is nonnegative and on the initial $\varepsilon/8$ gives at least $G_s$ by LinearMargins. On the upper side use $p_6+\varepsilon$ as the lower normalized cost. The argument on heights through $\varepsilon/8$ stays above $p_6$ throughout, and the speed on the last $\varepsilon/8$ is at most $-G_s$. Each assertion allows the error $E_8$ on a subinterval. A lower signed period missing at most $\varepsilon/32$ of its beginning still gains at least $G_s\varepsilon/16=2G$, including that error.

In the higher-carry argument take $B=b^8$, $M=b^7$, $\rho=\varepsilon/32$. The reflected comparison (5) of EffectiveTail uses cost at most $q_6-1-\varepsilon+\rho+1/b$ in normalized units, within the stated slack. All reduced costs in that proof have magnitude below $2b$ by the bounds on $q_6,p_6$. A partial loss $E_8<\rho/8$ and the complete-period gain above suffice for the small reverse entries. The larger-entry argument there applies verbatim except that $v>100h$ now means $v>800$ and the elementary inequalities use $\log_{10}(2(v+5))\le v/100$ from 800 onwards. We still have $(100h+5)b<\rho B/4$, $\rho^{-1}<b$, and $8\rho^{-1}b^3+1<(\varepsilon/32)M$. The large-deficit recovery therefore fits the omitted time. The subsequent signed ascent fits $4/G$ periods and restores the strict lead in $B$-blocks. In the upper-floor argument the full-period loss at the last end is again sufficient to restore the stated floor, since $G_s\varepsilon=32G$. The same elementary inequalities apply to its induction.

This gives both comparisons of Section 1, including the initial one-digit alternative since $\delta_-\le b/6$. The implication in that section proves meeting on every nonzero label. Use [AlignedZero](../../../zero_cycle/notes/AlignedZero.md) for the zero label and reduction modulo $m$ for necessity. With EffectiveTail for $b\ge2^{256}$ this proves (1). $\square$

The [rational checks](verify_eight_scales.py) verify both cost allowances and the common period bounds. All the case distinctions use the length of the period or bounds on the continuous velocities. They do not enumerate bases or labels.
