# Meeting in terms of the reduced denominator

**Status.** Hand proof candidate with [rational checks](verify_reduced_denominators.py). It uses the previously certified [Fourier grid](../comparison/CoherentGrid.md) without a new enumeration of bases or labels.

**Theorem.** Let $b\ge2^{22}$ be an integer and write $b-1=2^\alpha m$ with $m$ odd. Fix an integer $e\ge0$ and let $T_e(x)=x+s_b(x)+e$. For integers $x,y\ge0$ with $x+e,y+e>0$ set
$$
                  m_0=\frac{m}{\gcd(m,x+e)} .
$$
If $m_0\le b^2/2^{24}$, then
$$
 \boxed{\quad
 \exists i,j\ge0:\ T_e^i(x)=T_e^j(y)
 \quad\Longleftrightarrow\quad
 \exists k\ge0:\ x+e\equiv 2^k(y+e)\pmod m .\quad}
$$

In particular the criterion applies to **all labels** at odd $b\ge2^{23}$, and at $b\equiv1\bmod4$ from $2^{22}$. At an even $b\ge2^{23}$ it also applies whenever $\gcd(b-1,x+e)>1$. Indeed in the first two cases $m\le(b-1)/2$ and $m\le(b-1)/4$, respectively. In the last case $m_0\le(b-1)/3$.

Necessity follows by reduction modulo $m$. For sufficiency use [AlignedZero](../../../zero_cycle/notes/AlignedZero.md) at $m_0=1$ and [UniformEntrance](UniformEntrance.md) for $b\ge2^{24}$. On the remaining range put
$$
 B=2^{22}\le b<4B,\quad D=b-1,\qquad E=4096,\qquad
       \ell=\operatorname{ord}_{m_0}(2),\quad P=b/\ell .
$$
On the negative stable lift, dividing each representative by $D$ gives reduced denominator $m_0$ since multiplication by a power of two is invertible modulo $m$. Here $m_0$ is a proper divisor of $D$. In fact $b^2/(4B)<b-1$ for $b\le4B-2$ in our range, and $4B-1$ is odd so its predecessor is even. Thus $m_0\le D/2$, $P>2$. The central inequality we retain is
$$
                         E\sqrt{m_0}\le b .                         \tag{1}
$$

## 1. Coefficients and the common entrance calculation

Use the notation, order five, signed line of length $w+20/b$, and integer costs of [CoupledRange, (1)](CoupledRange.md). Its estimates (3)–(4) use the lower bound $G+\nu t$ on $(g_*-C)/b$ and upper bound $W+t$ on $(C-c+N+3)/b$ for $0\le t\le t_*$. We may retain $N\le1392$ throughout, by [CircularReturns](CircularReturns.md) at at most 24 bits. The three choices of parameters for (4) are
$$
\begin{array}{c|rrr}
  P&q'&j&\sigma\\\hline
  [2,48)&100000&833&.919\\
  [48,320)&30000&301&.905\\
  [320,\infty)&10000&123&.888
\end{array}
$$
For $P\ge48$ we need only $b<2B$, since CoupledRange already covers the rest.

For $P_0\le P<P_1$ we can use
$$
    \Gamma\le P_1/E,\quad \Gamma_0\le(P_1-2)/E,\quad
                      \delta_0\le2P_1/B                             \tag{2}
$$
in [CosetEnergy, (3)](../comparison/CosetEnergy.md). Indeed the index $t_0$ of the doubling subgroup among units modulo $m_0$ satisfies $t_0\le P/2$ and $\Gamma_0=(1-1/t_0)\Gamma$. For $P_1\le48$ these estimates preserve every full-mean bound in [CoherentSpectrum](../comparison/CoherentSpectrum.md), which used $(P_1-1)/E$ and $2P_1/(4B)$. In detail the derivative bound uses the sum $\Gamma_0+\delta_0$ and $96/B<1/E$. In the discrepancy bound the coefficient of $\Gamma_0$ is at least one for the prescribed $h=\lfloor E/(P_1-1)\rfloor\ge87$. The primitive and square-mean bounds need only $\Gamma$. For $48\le P_0$ use the formula of CoupledRange with $E$ in place of 2896, $B$ as above, and the weaker $(P_1-1)/E$.

## 2. Period ratios from 2 to 48

### Moving phase estimate

For each row of CoherentSpectrum, (2), let $C_{\rm sp}$ denote its ceiling. At $|A|\le3.07$ use the same centered field and the same displacement allowance $1.012$, now with cost tolerance
$$
             \eta_2=\frac1{88\pi}+\frac{C_{\rm sp}}E+
                                  \frac{72}{E^2}+\frac{260}b .       \tag{3}
$$
To verify this change of scale, multiply physical errors by $E$ in place of $\sqrt b$. At frequency $k$ with $g=(k,m_0)$ the bound on a time coefficient from [JumpSpectrum, Section 1](../comparison/JumpSpectrum.md) becomes
$$
                  E\frac{\sqrt{m_0/g}}{n_g}
                             \le \frac{b/n_g}{\sqrt g}
$$
by (1), with $n_g$ the reduced period. All frequency spacings and divisor restrictions of CoherentGrid therefore still apply. Keep the time radius $.373/E$ and multiplier cutoff 3500. The normalized quadratic endpoint loss is at most $4.6\cdot.373^2/E<.001$.

In (6) of CoherentSpectrum the step correction $12E/b$ is at most $48/E$ compared with $12/E$ there. Increase the normalized time rate by $36/E$. Its coefficient in both final charges is at most two, giving the added $72/E^2$ in (3). In the moving-clock case use the increased rate also in the clock shift. The normalized charge remains below $42.9+72/E<43$. In particular the spatial feedback test still has rate below $43/(1.48E)<.01$, and $43/E+260/B<.012$ bounds the strip ceiling. The original $260/b$ still covers the partial steps. This establishes (3) with the same domain and sign interval.

### Return and clock transfer

By (2) the first estimates of [FirstDrop](../comparison/FirstDrop.md) and Section 1 of UniformEntrance apply. Keep the three fractional parts at input $G_1=Rf$, the drop $1/3$, $d_2<.0225$ and
$$
       q_2-1>q=\max(.0018,.0163-\delta),\qquad p_2<.055 ,
$$
where $\delta$ is the original full-mean bound for this row. Here $q_2,p_2$ are the thresholds of the centered field. Use reduction $r=.000322$ twice in the returns and again for the final launch. The two-hit numerators at depth 19 are 165 and 1341 at denominator $B$, sufficient at $r-2/D$ before time $1/10$. The 24-cell test of UniformEntrance with time error $45/B$ still gives descending speed at most $1/8$ through $w_2$ at the second level of this profile.

Keep both endpoint gains as in [InverseSeams, Section 3](../comparison/InverseSeams.md). For $y_i=1+a_{i+1}-Q_i$ and $\epsilon=23/B$, the one-cell height estimates are
$$
     w_2\le(y_1)_+/4+\epsilon,\qquad w_3\le(y_2)_+/9+\epsilon .
$$
With $t=(w_3-2\epsilon)_+$ this gives $t\le.0225/36$ and
$$
             Q_3\ge q_2-2r-2\epsilon+35t .
$$
Indeed for positive $t$, $w_2\ge y_2\ge9t+9\epsilon$, so $y_1\ge4(w_2-\epsilon)$ and the two endpoint increments give at least $27t$ and $8t$. The lower cost is positive since $.0018>3r+46/B$.

Use [ReflectedWindows](../comparison/ReflectedWindows.md) in the transfer of UniformEntrance with
$$
 h=2.72/\sqrt b,\quad R_*=(1.013\cdot3.62/(2h)+460)/b,\quad
        \rho=3R_*,\quad g_0=R_*+711/b .
$$
Here $bh/3.62\ge1536$ and $1.012\cdot3072/3069<1.013$. Thus (3) there permits the indicated $R_*$ with the original fixed allowance on every run. We have $\rho<.003$, $g_0<.001$ and
$$
           h+(b/D)(\rho+g_0)+1/b<5.44/\sqrt b+2600/b .
$$
Take $\eta=\eta_2+5.44/\sqrt b+2600/b$. This preserves the arguments and speeds, including the shifted clock at the signed start, with $3.62$ as in UniformEntrance.

### Fast coefficient and intervals

For $g_*/b>\lambda-\beta$ take the following $\beta$ in millionths in the twelve successive rows of CoherentSpectrum, beginning at $P=2$:
$$
 24869,\ 24869,\ 17340,\ 12420,\ 9779,\ 7134,\
                5152,\ 4378,\ 3973,\ 3722,\ 3415,\ 3238 .
$$
Use [RewardShift](../comparison/RewardShift.md), with $\sqrt{m_0}\le b/E$ in both frequency estimates of Sections 2–3. With $K=104$, $H=\lceil2b/E\rceil$, the first term $H/(3b)$ in the normalized incomplete-interval bound is at most $.667/E$. The harmonic index is at most $\lceil E/(4P_0)\rceil$, so the same upper sums through $\lceil2048/P_0\rceil$ suffice. Use the triangular length $\lfloor b/13\rfloor$ or, from $P=4$, the smaller estimate with a full period. The checks recompute these losses at $B$.

In CoupledRange, (3), use
$$
  G=.5-\delta+q-3r-\eta-\beta-100/B,\quad
    W=r+2\eta+1500/B,\qquad \nu=35,\quad t_*=.0225/36 .
$$
Take the upper bound on $\eta$ at the lower radix endpoint. Use successive radix endpoints $B/16$ times $16,17,18,20,23,28,34,41,50,58,64$. This gives 120 tests.

## 3. Period ratios from 48 onwards at $B\le b<2B$

For $48\le P<320$ repeat CoupledRange, Section 3, with the following changes.

* Keep its rows with $k=6$ instead of 7 on $[256,320)$. For $k=4,5,6$ take $10^6r=370,414,460$, respectively. Depth 19 suffices in the two-hit tests. The mean bound with $E$ gives the same seed $.066$ and intercept $.85$. The four-cell inverse-time calculation uses $25/B$ and the endpoint bound uses $26/B$ as before.
* Keep the first two rows' three tolerances and radix splits. On every later row set $h=.0019$. Use $R_*=(1.024\cdot4/(2h)+520)/b_-$, with the same formulas for $\rho,g_0,\eta$. This is ReflectedWindows at $b_-h/4\ge1500$ with $1.022\cdot3000/2997<1.024$. The location bounds and the corresponding angular tests use the new $B$.
* Keep $G,W,\nu,t_*$ in Section 3.3 there with these new values. This gives 13 tests.

For $P\ge320$ repeat Section 2 of CoupledRange with $10^6(r_2,r_3,r_4)=(17,96,538)$. The one-hit numerators with depth 17 and 32 subdivisions are $65,398,2251$. The first margin $1/48$ and all the four-part estimates apply at $B$. In (6) there use the following lower bounds $L$.

* The full-mean rows with $L=7/16-\delta-.8/P_0-64/B$ have endpoints $320,410,600,900,1200,1500$.
* The frequency-one rows have endpoints $1500,2000,2600,3000$. Use $z=(7/33)(1-P_1/E)$ by (1), and $L=\min(.09,.75z+z^2/2)-2.42/P_0-40/B$.
* For $3000\le P<3500$ take $v=.050$, and for $P\ge3500$ take $v=1/22$. Use $L=.75v+.9v^2-2.42/P_0-40/B$. Indeed $m_0\le b^2/E^2<2^{22}$ here, so all constant binary runs have length below 22 and all the length-22 phase words are distinct. For the first row the weighted three-state count at weight $1/15$ uses at least $B/3500$ distinct words.

These ten tests use the full radix interval $[B,2B)$. The direct height error remains below $.001$ down to $P=320$.

## 4. Conclusion

Section 4 of CoupledRange now gives the common early exit and the finite-peak lower bounds in all three regimes. The size checks $505b<b^4/4$ and $16b^3+1<20b^3$ hold at the new lower endpoint. The bound $d_++10<.18b$ and the other size hypotheses of HarmonicEntrance follow as there. The first logarithm test of CoupledRange, (4), has margin greater than $.176$ on all 143 intervals. This proves the theorem. $\square$

The [entrance script](verify_reduced_denominators.py) checks the estimates in this note. Its use of the spectral row ceilings relies on the [separate grid calculation](../comparison/CoherentGrid.md).
