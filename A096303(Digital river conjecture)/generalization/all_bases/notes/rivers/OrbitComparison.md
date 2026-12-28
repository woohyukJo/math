# Meeting in all bases from $2^{36}$ with orbit-dependent entrance widths

**Status.** Uniform hand proof candidate with arithmetic certificates. The argument tests parameter intervals without generating individual phase cycles. It is not formalized in Lean.

**Theorem.** At every integer base $b\ge2^{36}$ write $D=b-1=2^\alpha m$ with $m$ odd. For each fixed integer $e\ge0$, let $T_e(x)=x+s_b(x)+e$ on the nonnegative integers with $x+e>0$. Then
$$
    \boxed{\qquad
       \exists i,j\ge0:\ T_e^i(x)=T_e^j(y)
          \quad\Longleftrightarrow\quad
       \exists l\ge0:\ x+e\equiv2^l(y+e)\pmod m .
                 \qquad}                                          \tag{1}
$$

Use [VariationComparison](VariationComparison.md) for $b\ge2^{38}$. We prove (1) on $2^{36}\le b<2^{38}$. We use the same two types of comparison with the new implication of [OrbitWidth](OrbitWidth.md). The upper width at the entrance to a physical block depends on the orbit that just produced that entrance.

## 1. The common weight check

Take any nonzero label, its stable negative lift and its rotation orbits in doubling order. Write $\ell$ for the period of the lift, $P=b/\ell$, and $\lambda=1-\sup_z\operatorname{avg}_i\{z+\alpha_i\}$ for the phase fractions. Use $c=\min c_i$, $g_*=\min g_i$, $C$, $\Delta=C-c$ and $N$ of OrbitWidth.

The [certificate](verify_orbit_comparison.py) checks at each choice of $u$ below
$$
     1+b/u<\exp(u(g_*-C)/b),\qquad
        u(\Delta+N+3)/b<0.69,\qquad (\Delta+N+3)/b<0.02 .           \tag{2}
$$
Here $N\le3\cdot38^2$ by [CircularReturns](CircularReturns.md). With $z=\exp(-u/b)$ we have $L_z\le1+b/u$. Also $u\ge54$, so $z^{b-\Delta-2}<0.001$ and $\exp(0.69)+0.001<2$. Thus (2) suffices for (1) of OrbitWidth. We always measure the first gap from $C$.

In both comparisons $C=1-\delta_-$ at the ordinary early exit and $c_i\ge2-\delta_+$ by the upper peak estimate. The cost bounds below imply $C\le\lceil b/3\rceil$ and $\delta_+/b<0.174$, so $c+D-1\ge\lceil b/2\rceil+8$. Also $\max_i g_i-c\le0.68b$ by the fast upper bound $\lceil b/2\rceil+8$. Thus these are all the required numerical conditions.

By (2) of [TaperedComparison](TaperedComparison.md) the error of $f_0$ from $1/2-z$ is bounded as follows:
$$
 \begin{array}{c|rrrrr}
       P\le&2^{10}&2^{11}&2^{13}&2^{15}&2^{16}\\
       \text{error at most}&0.044&0.062&0.125&0.245&0.341 .
 \end{array}                                                       \tag{3}
$$
Each entry uses its own value for the smoothing length and $\sqrt b\ge2^{18}$. Write $p_j,q_j,d_j=1+p_j-q_j$ and $\Lambda$ as in RotationIteration. The bound on $\lambda+q_1-1$ from Section 1 of VariationComparison gives $0.33$ for the first two columns and $0.375$ minus the error for the others.

## 2. Profile comparison at $P\ge1024$

Apply [ShortProfiles](ShortProfiles.md) with $B_0=2^{36}$ for computing the profiles of [DigitProfile](../comparison/DigitProfile.md). The table gives the period range, auxiliary exponent $p$, number of levels $J$, lower bound $\omega_0$ on $\lambda+q_1-1$, and weight exponent $u$:
$$
 \begin{array}{l|r|r|r|r}
 &p&J&\omega_0&u\\\hline
 2^{10}\le P<2^{11}&10&6&0.33&73\\
 2^{11}\le P<2^{13}&11&6&0.25&105\\
 2^{13}\le P<2^{15}&13&6&0.13&200\\
 2^{15}\le P<2^{16}&15&6&0.034&715\\
 P\ge2^{16},\ d_1>0.04&16&6&0.04&600\\
 P\ge2^{16},\ d_1\le0.04&16&5&1/76&1800
 \end{array}                                                       \tag{4}
$$
The last two margins use [TransportComparison, Section 1](TransportComparison.md) at binary order at most 38. Set
$$
                 r=0.9\cdot2^{-p}+0.00002,\qquad
                      \eta=4.06/P+600/b .                          \tag{5}
$$
With the same seeds $0.04$ at $J=5$ and $13/72$ at $J=6$, the certified bounds of DigitProfile give the two-strip advance at every level for radius $r-2/D$. They also give $J(r+2621/B_0)<\omega_0$ and $-0.13<a_J-w_J\le a_J\le1/6$. Use the costs (4) of ShortProfiles.

Here are the changes to [SlidingAverage, Section 2](../comparison/SlidingAverage.md) that permit (5). The actual returning and positive references have $|1-Y'|\le 1+1/6+J\le7.2$ by $f_0(z)\ge-z$ and the elementary upper bound $f_0(z)\le1-z$. They are taken before spatial translation, with starting cost in $[-0.14,1/6]$ and heights in $[0,1]$. Translations do not change the derivatives and the initial signed line has slope one. Thus the first argument allowance is $7.2\gamma/(2P)+10/b$ in the notation of SlidingAverage. Keep $\theta=108/b$ and the other vertical tolerances there. With $g=1/(4P)+3/P^2+433/b$, the bound (5) covers this allowance plus $\gamma(g+\theta)$. It gives $g<0.001$ and $g<(r-2/D)/(2+r-2/D)$, as needed after the first lowest period.

In that first period use the direct comparison of Section 2 of VariationComparison at $p_1-\beta$, $\beta=r+1.3/P$. The reference argument is $(13/6)$-Lipschitz by $p_1+1\le7/6$ and the geometric bound. Thus $2.17/P$ covers its full-cycle variation. Now
$$
 \beta<0.003,\qquad \frac1{4P}+\frac{200}{b}<\frac{\beta}{4(2+\beta)},\qquad
     \beta-r+\frac{2.17}{P}+2\left(\frac1{4P}+\frac{200}{b}\right)
                                     +100/b<\eta .
$$
The first quarter count and the argument after it therefore apply exactly as there. The remaining periods, signed restart, upper ceiling and reversed deficit estimate use the full profiles as in ShortProfiles. The same $K=bw_J+4$ in its signed reference allows the large-entry recovery since $16b^3+1<4b^{J-1}$.

The graph bound for full periods still gives $g_*/b>\lambda-9/P-1280/b$ by Section 5 of ShortProfiles. Consequently use the following lower and upper bounds in (2):
$$
 \begin{split}
    (g_*-C)/b &>\omega_0-(J-1)(r+2621/B_0)-r-\eta-9/P-1298/b ,\\
      (\Delta+N+3)/b&\le w_J+r+2\eta+(30+3\cdot38^2)/b .
 \end{split}
$$
Use $2^{38}$ for the first upper endpoint on $b$. This proves the theorem in the range (4).

## 3. Longer cycles

For $P<1024$ the error in (3) is at most $0.044$. The argument of [VariationComparison, Section 1](VariationComparison.md) gives
$$
                  \lambda+\Lambda>0.5163-2\cdot0.044 .
$$
Use the triangular graph argument in Section 3 of SlidingAverage with $\mu=\lambda-0.016$ and $L=\lfloor b/1000\rfloor$. Its normalized losses satisfy
$$
        0.001+2.5\cdot1001/\sqrt b+5b/(1000D)<0.016 .
$$
The same remainder $L/3+1$ and spatial charge below $0.001$ give
$$
                            g_*/b+\Lambda>0.411 .                    \tag{6}
$$

For the first integer comparison use [VariationAverage](../comparison/VariationAverage.md). Its proof holds on $2^{36}\le b<2^{38}$. The harmonic and prime bounds use only the same upper endpoint $2^{42}$, and the tail and multiplier estimates are checked at $2^{36}$ in our certificate. In (8) of that note the largest charge is 950. Thus the cost $0.001+950/\sqrt b+100/b$ suffices, with adverse gap below $0.005$ and displacement allowance $1.005$. The single-period initial error remains $210/\sqrt b$.

Take $k=5$ when $d_4\le0.0005$, otherwise $k=6$. Use $p=p_{k-1},q=q_{k-1},d=d_{k-1}$ and choose
$$
 \begin{array}{l|rrr}
      &\varepsilon&\eta_2&u\\\hline
       b<2^{37},\ k=5&0.0061&0.00465&54\\
       b<2^{37},\ k=6&0.0062&0.00465&54\\
       b\ge2^{37}&0.0052&0.0036&57 .
 \end{array}                                                       \tag{7}
$$
Set $\tau=0.0006$ and $\delta_-=\lfloor b(q-1-\varepsilon)\rfloor$, $\delta_+=\lceil b(p+\varepsilon)\rceil$. By (8) of TaperedComparison use $d\le0.0005$ for $k=5$ and $d\le0.000126$ otherwise. For (2) use
$$
      (g_*-C)/b>0.411-d-\varepsilon-2/b,\qquad
         (\Delta+N+3)/b\le d+2\varepsilon+(3\cdot38^2+4)/b .
$$
The second expression in (2) is largest in the first row of (7), where the certificate gives an upper bound $0.685804$.

## 4. The remaining shifts

In the proof of Section 4 of TaperedComparison the following $K$ suffice as reciprocal upper bounds for the drop:
$$
  \begin{array}{c|rrr}
        &i=1&i=2&i=3\\\hline
       k=5&16&155&\\
       k=6&16&30&30 .
  \end{array}
$$
Use the original directed rates at radii $2^{-5}$ and $2^{-11}$ at indices one and two when those are used. When $k=6$, $d_4>0.0005$ gives both ratios $d_4/d_3,d_3/d_2>1/30$ by (8)–(9) of that note. The unrestricted same-sign drops at index two are at least $1/12-0.044>1/30$. The other same-sign estimates are unchanged.

Use Sections 3–4 of [TransportComparison](TransportComparison.md). For the ordinary transfers with $h=3\theta$ take $\theta$ in millionths as follows:
$$
   \begin{array}{c|rrr}
      &j=3&j=4&j=5\\\hline
        k=5&40&95&\\
        k=6&49&54&42 .
   \end{array}
$$
Use $1.005$ in the group error, which still gives $E\le(1.006V/h+1000)/b$. In the time seam calculation of [IntegratedDrop](../comparison/IntegratedDrop.md) pair at shift $\theta/64$. The two parts together now supply $31\theta/(32K)$ because these drops hold at all positive separations. With $K$ at index $i=j-2$, the checks give
$$
             E<0.02\theta,\qquad E\le31\theta/(32VK) .
$$
All gaps stay below $0.005$. At the special cost $-0.55$ for the signed line take $\theta=0.002$, $h=0.04$, $V=3.2$ and use the shift $\theta/16$ and $K=28000$ as before. The argument domain is enlarged by less than $1.01$, the oscillation bound holds since $3+4\theta<3.2$, and the required shift is below $0.25$.

With the ordinary shift increment $6.02\theta+20/b$ we obtain
$$
             \eta_*+\tau<\varepsilon,\qquad
             \eta_*+0.00045+\tau/4<\varepsilon .                    \tag{8}
$$

## 5. Passage through the terminal order

For completeness we specify all the changes to Section 4 of VariationComparison.

At order two take the reference at $p_1-3\varepsilon/5$. Use the gap through $\varepsilon/6$. The cost allowance $0.001+10/b$ fits since $\tau/8+\varepsilon/6+0.001+10/b<2\varepsilon/5$. The reference gains at least $3\varepsilon/(10+3\varepsilon)$, exceeding twice the error $210/\sqrt b+70/b$. Its first-quarter speed is at least $1/48$ as before. This gives initial protection and the required gain by concavity. For the protective widths take $\xi_2=5\cdot10^{-6}$ and $\xi_j=(440+3(j-3))10^{-6}$ for $j\ge3$. The fixed-argument loss including edge steps is at most $112/\sqrt b+222/b<0.000435$. Later widths use (8) and $322/b<3\cdot10^{-6}$.

For orders $3\le j\le k$ use the endpoint rates $v_j$ at radius $2^{-14}\le\tau/8$, rounding the reciprocal up as in TransportComparison. Thus $v_j\ge1/5100$. Put $G_j=v_j\tau/32$, $G=\tau/(32\cdot5100)$ and $\rho=\tau/32$. After reaching height $0.002$ at a period start, use the larger argument shift $0.002$ in the second stage, instead of $0.001$. Both the first and the second reference are in the allowed interval. The nonzero part has length at most $d_{j-2}+0.002$. In (10) of [TransportCost](../comparison/TransportCost.md) charge at most $64/b$ for the four omitted blocks and the three last groups. Indeed the actual speed is bounded by eleven and the reference integrand by three, so $4(11+3)+3\cdot1.005<64$. This also suffices for a constant argument on the signed line. Hence
$$
        E_j=\frac{1.005(d_{j-2}+0.002)/(\tau/4-3/b)+64}{b}
                   <G_j/2,\qquad E_j<\tau/512 .
$$
For $j<k$ this gives the passage time
$$
             10+0.002/G_j+2000/v_j < b\tau/16
$$
in period units. The second gain is at least $v_j/2000$ by the same integral at distance $0.002$.

At the last order the ordinary and signed references need only the first shift $\tau/4$. In the signed comparison the cost at the junction is covered by $64/b<G_k/2$ on the first interval and $E_k<G_k/2$ on the second. The initial omission and adjustment each cost at most $G_k/16$. Thus the net gain exceeds $G_k>2/b$, including the factor $1-d-\rho$ on the positive part. Each succeeding period uses the translation by its index divided by $b$ just as in VariationComparison. The higher reverse entry estimate $16\rho^{-1}b^2+1<(G/16)b^{k-1}$ still holds, and the larger-floor conditions hold already at $2^{36}$. This proves both the common early exit and the linear upper peak bound.

OrbitWidth now gives sufficiency on every nonzero label by (2). Use [AlignedZero](../../../zero_cycle/notes/AlignedZero.md) for zero. Reduction modulo $m$ gives necessity and proves (1). $\square$
