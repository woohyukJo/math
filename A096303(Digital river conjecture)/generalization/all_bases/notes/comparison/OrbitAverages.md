# Sharing the phase energy in a discounted comparison

**Status.** Hand proof with integer checks. The [checker](verify_phase_blocks.py) uses this bound before generating any ordered phase lists in the long-period part of [AllPeriods22](../rivers/AllPeriods22.md). The input for one modulus consists of its arithmetic and the classes of the signed frequencies through 119. The cost of this test does not grow linearly with the phase period.

The maximum over the classes must be taken for each time frequency separately. After grouping the entire Fourier expansion, **including the constant time coefficient**, this maximum is controlled by [one Poisson integral](PoissonEnvelope.md). In particular the argument works for all slopes of the reference trajectory at once.

## 1. Quantities attached to a denominator

Use the notation of [DiscountedMotion](DiscountedMotion.md), with $b=dm+1$, $R=\lfloor\sqrt b\rfloor$, $P=b/\ell$, $t_0=\varphi(m)/\ell$. In this application
$$
 B=2^{22}\le b<2B,\qquad 4Bm>b^2,\qquad 1\le d\le3,\quad 1\le P<56.
$$
The following comparison does not require the frequencies to be units. Set
$$
    N=120,\quad \sigma=3/2,\quad H=3.57,\qquad
                 h=1/(6R),\qquad S=1/(\pi h),\qquad
                 D=P/(R\sqrt d).
$$
Use $p,q$ of (1) in DiscountedMotion. On the signed list $0<|k|<N$ take $\omega_k=w_{|k|}/2$ with $w$ from that formula. Let $W=\sum_k\omega_k$, $W_{\log}=\sum_k\omega_k\log |k|$. Partition the list into doubling orbits modulo $m$, using the entire orbit in defining equivalence. Write $g_k=(k,m)$ and $r_C=\ell/\operatorname{ord}_{m/g_k}(2)$ on the class containing $k$. We have $1\le r_C\le g_k$ by counting the fibers of reduction. Write
$$
 \begin{aligned}
   \omega_C&=\sum_{k\in C}\omega_k,\qquad
   \mathcal N=\left(\sum_C r_C\omega_C^2\right)^{1/2},\\
   J&=\min\left(W,\ \max_C r_C\omega_C\right),\qquad
   F=\sum_C\sqrt{r_C}\sum_{k\in C}\frac{\omega_k}{|k|}.
 \end{aligned}
$$

With $\theta=1-1/t_0$ use
$$
 \begin{aligned}
 M&=\frac1{2N}+D\min\{\sqrt\theta\,\mathcal N,\theta W\}
                             +\frac{2PW+8}{b},\\
 L&=M+D\sqrt{\frac{2q WJ}{3Ph}},\qquad
                   C_0=p+q\frac{(.804+L)^2}{\sigma^2}.             \tag{1}
 \end{aligned}
$$

For the Poisson integral take **any** multipliers $a_k=a_{-k}\ge T_k/\arctan T_k$ with $T_k=P/(2\sigma |k|)$ and any $u_C>0$ with $u_C=u_{-C}$. With $p_z$ denoting the Poisson density as in PoissonEnvelope, put
$$
 \begin{aligned}
  l_k&=\omega_k\sqrt{r_C |k| a_k}\quad(k\in C),\\
  \mathcal B&=\left(\sum_C u_C\sum_{k\in C}l_k\right)
       \int_{\mathbb R}\max_C \frac1{u_C}\sum_{k\in C}
                    l_k p_{kH+\mathrm i |k|\sigma}(x)\,dx .
 \end{aligned}                                                       \tag{2}
$$
For the single temporal endpoint take $A_0=H/\sigma$ and use the smaller of
$$
 \begin{aligned}
 E_1 &=W(1.5+\log(S/(2\sigma)))-W_{\log}+\frac{PF}{4\sigma},\\
 E_2 &=\mathcal N(1.5+\log(S/P))+\frac{A_0 W}4
             +\frac{PF}{4\sigma}\left(1+\frac{A_0}{2+A_0}\right).
 \end{aligned}                                                       \tag{3}
$$

**Theorem.** In the displacement comparison (2) of DiscountedMotion use
$$
 \boxed{\quad
 \delta=\frac1{2N}+\frac8b+
           \frac1{R\sqrt d}\left(\sqrt{\pi\sigma P C_0\mathcal B}
                               +\frac{\min(E_1,E_2)}{\pi}\right).
       \quad}                                                       \tag{4}
$$
If $\delta\le.02$ the same conclusion holds with $E=h/3+5.1h^2$ and any $\eta$ from $\delta+5.1h+E+25/b$ through $.03$. The estimates hold for every rotation on every cycle of reduced denominator $m$.

## 2. The two quadratic norms

For the normalized coefficients $T_v(k)$ of [PhaseEnergy, Section 1](PhaseEnergy.md), write $t_{v,C}=|T_v(k)|$ for $k\in C$. For **each** $v$ we have
$$
       \sum_C \frac{t_{v,C}^2}{r_C}\le D^2,\qquad
       t_{v,C}\le D\sqrt{r_C},\qquad
             t_{v,C}=0\ \text{unless }r_C\mid v .                   \tag{5}
$$
Indeed $t_{v,C}$ is constant on the full orbit, which has $\ell/r_C$ terms. Parseval over all residues gives $m/\ell$, and $\sqrt m/\ell\le D$. At $v=0$ subtraction of uniform measure on all units replaces $D^2$ in the first inequality by $\theta D^2$. This yields the $\sqrt\theta\,\mathcal N$ term of (1) by Cauchy–Schwarz. The other choice is [CosetEnergy, (2)](CosetEnergy.md) with the decreasing weights $w_k$. The part on all units costs at most $2PW/b$ by the partial sums of absolute Ramanujan sums in DiscountedMotion, Section 6. Thus $M$ bounds the constant terms of both sawtooth comparisons including the step allowance. In particular for the fast estimate $\lambda\ge1/2-M$.

Use the backward correction $e$, the perturbed argument $z=\xi+e$ and the squared-norm identity (5) of DiscountedMotion. For the nonconstant time terms in its Section 3 apply Cauchy–Schwarz with weights $\omega_k$. At each $v\ne0$,
$$
             \sum_k\omega_k |T_v(k)|^2\le D^2\max_C r_C\omega_C .
$$
The sum of squared time smoothing multipliers is bounded by $2/(3Ph)$. This gives the bound $L$ with the maximum in place of $J$. Alternatively, for any one $k$, (5) restricts the frequencies to multiples of $r_C P$ and gives the individual mean square at most $2D^2/(3Ph)$. Indeed for spacing $p'$ the sum over nonzero indices of $\operatorname{sinc}^4(\pi v p'h)$ is at most $2/(3p'h)$. For $p'h\le1/2$ use the periodized triangle, and for $p'h>1/2$ use $2\zeta(4)/(\pi p'h)^4$. Summing the individual norms with their weights gives the other choice of $J$. After folding the time period against the exponential density this proves (6) of DiscountedMotion with the $L$ in (1).

## 3. All time coefficients in one integral

Fix the starting clock of the discounted integral. Use $c=A+1/2$ with $|c|\le H$, and $Z_{v,k},B'_{v,k}$ for the two discounted Fourier integrals of DiscountedMotion, Section 4, now with both signs of $k$. For each $k$,
$$
        \sum_v\left(|Z_{v,k}|^2+|B'_{v,k}|^2/\sigma^2\right)
                    \le C_0 .
$$
The result of integration by parts there has two terms. The first has magnitude at most
$$
 \sqrt{A_{v,k}(c)}
       \left(|Z_{v,k}|^2+|B'_{v,k}|^2/\sigma^2\right)^{1/2},
        \quad A_{v,k}(c)=\frac{(k\sigma)^2}{(k\sigma)^2+(vP+kc)^2}.
$$
For this term bound the clock-cell and time-smoothing multipliers by one. Apply Cauchy–Schwarz to the sum over $k,v$ with weights $\lambda_k=u_C l_k$. The square of its contribution to the correction is at most
$$
    C_0 \left(\sum_k\lambda_k\right)
            \sum_{v,k}\frac{\omega_k^2}{\lambda_k}
                                  t_{v,C}^2 A_{v,k}(c).
$$
By (5) the last sum is at most
$$
          D^2\sum_{v\in\mathbb Z}\max_C
             r_C\sum_{k\in C}\frac{\omega_k^2}{\lambda_k}A_{v,k}(c).
$$
Apply [PoissonEnvelope, (3)](PoissonEnvelope.md) including the central cell. Since $r_C\omega_k^2 |k|a_k/\lambda_k=l_k/u_C$, this gives the square-root term of (4). The sample $v=0$ is already included here. Consequently only $1/(2N)+8/b$ from the constant part of (1) must be added outside the two spectral terms.

## 4. The endpoint

At $y=vP$ the remaining term has absolute multiplier at most
$$
        \frac1{2\pi}\min(1,S^2/y^2)
                  \min\left(\frac1{2\sigma|k|},\frac1{|y+kc|}\right).
$$
For (3), first sum at spacing $r_C P$ as in Section 4 of DiscountedMotion. Multiply by $D\sqrt{r_C}$ and use $r_C\ge1$ in the integral term. Summing the spatial weights gives $DE_1/(\pi P)$.

For the second estimate allow $1/|y|$ in place of the last minimum at every nonzero $v$. By Cauchy–Schwarz in (5) the corresponding contribution is at most $D\mathcal N(1.5+\log(S/P))/(\pi P)$. The zero coefficient costs at most $DF/(4\pi\sigma)$. The excess over $1/|y|$ can occur only on one side of zero for each $k$. In units $x=|y|/(\sigma|k|)$ it is bounded by $1/(\sigma|k|)$ times
$$
       f_a(x)=\left(\min(1/2,1/|x-a|)-1/x\right)_+,
                                  \qquad a=|c|/\sigma\le A_0<4 .
$$
This function vanishes through two, then equals $1/2-1/x$ up to $a+2$ and $1/(x-a)-1/x$ thereafter. Its maximum is $a/(2(a+2))$ and its integral is $a/2$. For a unimodal function a lattice sum is at most the integral divided by the spacing plus the maximum, by integrating the superlevel intervals. Use the spacing $r_C P/(\sigma|k|)$ and (5) to get the remaining two contributions $A_0 W/4$ and $PF A_0/(4\sigma(2+A_0))$ in $E_2$. This proves (3) and the bound $|e|\le\delta$. Section 5 of DiscountedMotion now gives the displacement conclusion. $\square$

## 5. The fast coefficient and the final comparison

The price test is made at the actual $b$, for all phase orbits at once. In [PrimitiveReward](PrimitiveReward.md) keep the factor $1/\sqrt d$ from $m\le b/d$ in (2). The quadratic norm gains $1/d$ and the speed penalty $Z$ is bounded by $Z_0=.000507B/(db)$. The supremum estimate for $V$ there suffices unchanged. Use
$$
 \begin{aligned}
  X_0&=.000556+\frac{1.146(1.5+\log(1200/(\pi P)))}{R\sqrt d}
                                 +Z_0/P,\\
  \beta&=M+.005+Z_0+2.01X_0+.000007 .
 \end{aligned}                                                       \tag{6}
$$
Indeed $X_0$ bounds $X/b$ since the weight sum at radius $1/200$ is at most $1.8$. With $X_0\le .00525$, $X/(b-1)+E'/(1-E')\le2.01X_0+.000007$ for $E'=X_0+(10+\log b)/b$. Thus $g_*/b>1/2-\beta$ by Section 1 and PrimitiveReward. The accepted cases have $\beta\le.08$, giving the required positive parameter there.

Use (2) of DiscountedMotion with $\eta_2=\delta+5.1h+E+25/b\le.017$ and require $2\delta+E+13/b\le.035$. In Section 2 of AllPeriods22 take the same affine rotation and the same return profile. As in Section 6 of DiscountedMotion, the rate can now use $1.037$ since $1.035\cdot3072/3069<1.037$ and $14\cdot15+15\cdot1.037<230$. Thus $h_*=2.72/\sqrt b$, $R_*=(1.037\cdot3.62/(2h_*)+460)/b$, $\rho=3R_*$, $g_0=R_*+711/b$ satisfy
$$
 \rho<.003,\qquad g_0<.001,\qquad
 h_*+\frac b{b-1}(\rho+g_0)+1/b<5.50/R+2600/b .
$$
The [rational checks](verify_poisson_bound.py) verify these inequalities and the elementary constants in this note. Take
$$
 \begin{aligned}
   r&=.000322,\quad \eta=\eta_2+5.50/R+2600/b\le .0205,\\
   G_*&=.5163-\beta-3r-\eta-120/b,\\
   W_*&=\max(r+2\eta+1500/b,96300/b).
 \end{aligned}
$$
As in (1) of AllPeriods22, for some $0\le t\le.0036$ the normalized speed gap is at least $G_*+(52/3)t$ and the normalized width is at most $W_*+t$. Require
$$
       20(W_*+.0036)\le.963,\qquad
          .963G_*>W_*\log(1+bW_*/.963).                            \tag{7}
$$
The derivative test holds since $1+\log(1+2B/20)<.963\cdot52/3$. The lower term in the maximum enforces the minimum weight size at the actual $b$. Therefore (7) gives the same entrance conclusion as in AllPeriods22, Section 1.

## 6. Integer implementation

[The C header](poisson_bound.h) tests (1)–(7). The proof needs only sufficient upper bounds. A failed test can still use the same bounds in [SignedClockShifts](../rivers/SignedClockShifts.md) before going to the ordered scan. The following details specify all roundings.

**Poisson integral.** Group signed frequencies by removing factors of two before reducing the odd part modulo $m/g_k$. Use the pair of $g_k$ and the orbit identifier of [BlockGrid](BlockGrid.md) at the projected modulus. Powers of two in the original list retain the same class and the same $r_C$.

For the discrete-to-integral factor take $p'=\lceil4P\rceil/4$, $T=p'/(3|k|)$. Jensen's inequality on eight equal subintervals gives
$$
 \frac{\arctan T}{T}\ge\frac18\sum_{j=0}^7
                  \frac1{1+T^2(3j^2+3j+1)/192}.
$$
The bound also works at $P$ by monotonicity. Round the eight summands down and the reciprocal of their average up to get $a_k$.

For the positive half-axis use nodes in hundredths starting at zero, adding $\max(10,\lfloor.06x\rfloor)$ at integer node $x$, through the first node at least $4\,000\,000$. The factor in [PoissonEnvelope, (4)](PoissonEnvelope.md) is at most $1.011$ by either of its two second derivative bounds. The integral is even by symmetry of the classes and the chosen factors. At node $x$ use the two neighboring distances added together, with the missing distance zero at the ends. Multiply this by
$$
     \frac{29}{90}\frac{150|k|}{(x-357k)^2+(150k)^2}.
$$
Here $29/90>1.011/\pi$, and doubling the positive half cancels the factor one half in the trapezoid. For the tail from the last node $x$ use $2000\cdot150|k|/(3141(x-357|k|))$ for either sign.

The inner scale is $s=2^{26}$. Round $\omega_k$ up using $\pi>3.1415$, and round the square roots, node weights and products up separately. Let $q_k$ denote the rounded $\omega_k\sqrt{|k|a_k}$ and $l_C'$ the upward rounded $\sqrt{r_C}\sum_{k\in C}q_k$. Use as **exact** $u_C$ the square root of $l_C'$ rounded up to this grid. Reflection preserves it. For the integral sum the products of $q_k$ and the node weights in each class. Then multiply by the upward bound on $\sqrt{r_C}/u_C$ and take the maximum. This is why no lower bound on the approximation to $u_C$ is required.

**Outer calculation.** In millionths use upper bounds on $P,1/P,1/\sqrt d$. For a logarithm with $P$ in the denominator use the upper bound on $P$ minus one unit. Take $\pi$ between $3.14159$ and $3.14160$ and use $W\le1.6411$, $W_{\log}\ge3.2834$. The logarithm routine for $a/b\ge1$ removes powers of two using $\log 2<.693148$ and upper bounds $\log x$ on $[1,2]$ by $2z+2z^3/(3(1-z^2))$, $z=(x-1)/(x+1)$. The local variables for the mean, square root and endpoint in (1)–(4) store estimates multiplied by $R$. Every positive product, quotient and root is rounded upwards. The speed gap is rounded downwards before the last test.

**Ranges.** A square root is computed by integer Newton iteration with a power of two as initial upper bound. The grid has fewer than 208 nodes and the largest sum of the two neighboring distances is below $480\,000$. Products in its numerator before scaling are checked below $2^{38}$. The angular polynomials and the eight Jensen fractions fit in unsigned 64 bits since $4N^3\cdot10000s<2^{63}$ and $8Ns^2<2^{63}$. Each entry in the node matrix is checked before storage in 32 bits. The sums of the spatial and the modified weights are checked below $2s$ and $12s$. Thus the weighted squared norm numerator is below $119(2s)^2$. The products with the ratios and the accumulated first factor in (2) are checked directly, and each term in the final integral sum is below $2^{38}$ after division by $s$. The two factors are checked below $1600s$ before conversion to millionths. The outer products and ratios use checked unsigned 64-bit operations. In (7) both final products are below $2^{42}$ since $G_*<1$, $W_*<.05$ and the logarithm is below 14. At $\mathcal B>400$ the program retains the case for the ordered scan.
