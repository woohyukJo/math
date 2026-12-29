# Moving costs for the remaining full-denominator labels

**Status.** Order-two comparison with the integer sums of [CoherentGrid](CoherentGrid.md). The [range checks](verify_primitive_spectrum.py) change the mean bounds, the error scale and the set of period ratios. The underlying kernels are unchanged.

Put
$$
        B=3\cdot2^{22}\le b<2^{24},\qquad E=\lfloor\sqrt B\rfloor=3547.
$$
Use a nonzero stable doubling cycle of period $\ell$ with reduced denominator $m$. Set $P=b/\ell<40$. In the application here the remaining labels have $m=b-1$ and $b$ is even. The estimates below allow any reduced denominator.

Use the velocity $G=Rf$ with the same centered mean $f$, $K=88$ and triangular time radius $.373/4096$ as in [CoherentSpectrum](CoherentSpectrum.md). Write $a=1/(88\pi)$ and $\alpha=1.91/4096$. For every $|A|\le3.07$ and $N\ge1$ the lower and upper rules of [ClockMatching, (1)](ClockMatching.md) at costs $A-\eta_2,A+\eta_2$ respectively have
$$
             X_{Nb}-X_0\ge NG(A)-1.013,\qquad
             X_{Nb}-X_0\le NG_-(A)+1.013 ,
$$
with
$$
             \eta_2=a+\alpha+\frac{C_{\rm sp}-E\alpha}{\sqrt b}
                       +\frac{260}b .                              \tag{1}
$$
The table gives ceilings for the charge at the lower square-root endpoint. The last column in each group rounds up the actual interval calculation to thousandths. Each interval includes only its lower endpoint.
$$
\begin{array}{c|rr@{\qquad}c|rr}
 P&C_{\rm sp}&\text{charge}&P&C_{\rm sp}&\text{charge}\\\hline
 [1,2)&40.67&40.662 &[8,12)&42.18&42.170\\
 [2,3)&40.87&40.866 &[12,16)&41.72&41.709\\
 [3,4)&41.65&41.643 &[16,20)&42.13&42.119\\
 [4,5)&43.15&43.141 &[20,24)&40.79&40.772\\
 [5,6)&42.65&42.638 &[24,32)&41.34&41.324\\
 [6,8)&41.70&41.690 &[32,40)&41.30&41.281
\end{array}
$$

## 1. A mean-square bound with the principal character removed

Let $e(z)=f(z)-(1/2-z)$. Use $d,d_s,\epsilon$ for bounds on $\|e\|_\infty,\|e'\|_\infty,\|e'\|_2$, with $d$ also bounding the error of the unsmoothed field. For $P_0\le P<P_1$, $P_0\ge2$, take
$$
       \Gamma_0=(P_1-1)/E,\qquad \delta_0=2P_1/B,\qquad
                         h=\lfloor E/(P_1-1)\rfloor.
$$
Use $d$ from [CosetEnergy, (3)](CosetEnergy.md), rounding up in millionths. The derivative bounds are
$$
         d_s=\pi K(\Gamma_0+\delta_0),\qquad
         \epsilon\le13.577\,\Gamma_0+\pi K\delta_0 .                \tag{2}
$$
Indeed, in the Parseval calculation of that note use the weighted energy inequality **after** subtracting the transform of the uniform measure on all units. This yields $\sqrt{2\pi K/3}\,\Gamma_0$ for the norm of the difference. The part from all units has supremum norm at most $\pi K\delta_0$ by the Ramanujan sum bound there, so the triangle inequality gives (2).

At $P<2$ the cycle consists of all units modulo $m$, as in [BlockSpectrum, Section 1](BlockSpectrum.md). Use $d=4/B$ and $d_s=\epsilon=8\pi K/B$, with upward rounding as before. In particular $d<.023$ throughout. Independently of (2), the primitive and second-moment estimates in CosetEnergy use $\Gamma\le40/E$. Thus the estimates for the first rotation and its sign plateau in [FirstDrop](FirstDrop.md) hold since $40/E<48/4096$. These facts concern only the full-period mean, so they are available before the moving-cost argument.

## 2. Transferring the grid to the new range

Use exactly the kernel estimates of CoherentGrid, including the six possible mask sizes and the tail calculation. Its divisor proof applies also to the added row with lower endpoint one, since $B_g/g\ge1$ for $g=(m,k)$ and reduced spacing $B_g=b/\operatorname{ord}_{m/g}(2)$. Indeed the order at modulus $m/g$ is at most $m/g$, using order one when the modulus is one. The same C program can therefore be used from its first spacing column. The range $P<40$ fits the divisor enumeration at $m\le2^{26}$ and $P<48$.

In Sections 1–4 of CoherentSpectrum retain units of $1/\sqrt b$. The time multiplier cutoff 3500 remains valid and the quadratic centering loss is still below $.001$ in these units. Evaluate all the cost cells there with the bounds of Section 1 above. There are two adjustments to the rate and angle.

* The step rate $12/\sqrt b$ can now use $12/E$, whereas the routine for a single estimate includes $12/4096$. Add $2(12/E-12/4096)$ with upward rounding to the final charge. The coefficient of this rate in (7) and (8) there is at most two.
* On a cost branch let $H$ be the upper bound on $1+|A+1/2|+d$. In those formulas the actual normalized contribution of time centering is $u\sqrt b/4096$ with $u=.373(H+1/3)<1.91$. The routine counts $u$, so the checks deduct $u(1-E/4096)$ with downward rounding. To use the answer at a larger $b$ add at most $1.91(\sqrt b-E)/4096$. This gives exactly (1).

For the first branch of CoherentSpectrum, Section 3, the checks also verify that for the selected multiplier the fixed endpoint allowance in the sum is greater than one in the normalized units. When [SpatialFeedback](SpatialFeedback.md) is used, the remaining charge bounds its rate times the factor $q\ge1.48$, in the same units. Consequently that rate times $q$ is at most $42.15/E<.012$ and the rate is below $.01$. On all branches the physical strip ceiling is below $43.15/E+260/B<.013$. This gives the stated displacement allowance by [ShiftedSeams](ShiftedSeams.md). The comparisons and right limits are exactly those in CoherentSpectrum. $\square$

**Reproduction.** From the directory of this note run `python -B verify_primitive_spectrum.py --grid --jobs 12` with assertions enabled. The command rebuilds [the C kernel](coherent_spectrum.c) in a temporary directory, recomputes all three spectra, and checks the twelve ranges. Without the grid option the script checks the scalars and the spatial tails.
