# Two Poisson integrals for arbitrary phase denominators

**Status.** Analytic bound with [two fixed rational upper sums](verify_divisor_envelope.py). It applies simultaneously to every nonzero cycle throughout the indicated range of periods. The calculation has no input depending on the factorization of the base, the denominator or a particular orbit.

## 1. A common price for long periods

Set
$$
 b\ge2^{27},\quad z=\frac{1+\log_2 b}{28},\qquad
 4\le J\le 4+4\log z,\qquad V=J+5 .
$$
Take any nonzero doubling cycle with fractions $\alpha_i$ of reduced denominator $m\mid b-1$, period $\ell$, and $P=b/\ell$. Use the two ordered comparisons of [DiscountedMotion, Section 1](DiscountedMotion.md) with the step bound $V/b$ in place of $11/b$, and write $G=R(1/2-x)$ for the rotation of the affine field.

**Theorem.** For either of the following triples $(P_0,H_0,\eta_0)$,
$$
               (34.6,3.57,.0145),\qquad (45,3.75,.0165),
$$
suppose $P\le P_0 z^{3/2}$ and $|A|\le J-4+H_0-1/2$. Put $\eta_2=\eta_0 z^{-3/2}$. At any starting phase and any positive number $n$ of whole clocks,
$$
 \begin{aligned}
   A_i\le A-\eta_2&\quad\Longrightarrow\quad X_{nb}-X_0\ge n G(A)-1.1,\\
   A_i\ge A+\eta_2&\quad\Longrightarrow\quad X_{nb}-X_0\le n G_-(A)+1.1
 \end{aligned}                                                        \tag{1}
$$
on the lower and upper sides, respectively.

The principal issue is uniformity in the denominator. For each temporal frequency the energy bound in [CosetEnergy, (1)](CosetEnergy.md) is a weighted sum over divisors. The total weight is at most one. We can therefore take a maximum over **all odd positive integers** in place of the maximum over actual orbits in [OrbitAverages](OrbitAverages.md).

## 2. A divisor maximum

Use $N=\lfloor112 z^{3/2}\rfloor$, $\sigma=1.8$, $h=.2/\sqrt b$, $S=1/(\pi h)$ and $H=J-4+H_0$. For $1\le k<N$ write
$$
 \begin{aligned}
   w_k&=\frac{1+x(1-x)/4-x^3}{\pi k},\qquad x=k/N,\qquad
   a_k=\frac{T_k}{\arctan T_k},\qquad T_k=\frac{P}{2\sigma k},\\
   q_k&= w_k\sqrt{k a_k},\qquad
   A_*=\sum_{k=1}^{N-1}q_k,\qquad W=\sum_{k=1}^{N-1} w_k .
 \end{aligned}
$$
For the Poisson density $p_w(u)$ of [PoissonEnvelope](PoissonEnvelope.md), put
$$
 \mathcal M_*=\int_{\mathbb R}\max_{\substack{1\le d<N\\ d\ {\rm odd}}}
       d\sum_{\substack{0<|k|<N\\d\mid k}}\frac{q_{|k|}}{2}
                   p_{kH+\mathrm i |k|\sigma}(u)\,du .              \tag{2}
$$
The families in the maximum may overlap. The proof of PoissonEnvelope is unchanged for any finite collection of sums with nonnegative coefficients. Each member is harmonic as a function of the common center and scale, and all members transform in the same way under dilation and reflection of the integration variable.

Here is the precise substitution in OrbitAverages. For the normalized complete time coefficients $T_v(k)$ there, and any nonnegative $b_k$,
$$
      \sum_k b_k |T_v(k)|^2\le \frac{P^2}{b}
                  \max_{d\ {\rm odd}} d\sum_{d\mid k} b_k
$$
by (1) of CosetEnergy, since $m<b$. With the previous choice of $p=1+1/(12P^2)$, $q=p+1/(2P)$, use
$$
       L=\frac1{2N}+\frac{PW}{\sqrt b}+\frac Vb
                         +W\sqrt{\frac{2Pq}{3b h}},\qquad
       C=p+q\left(\frac{.804+L}{\sigma}\right)^2 .
$$
The bound on $L$ uses (2) of CosetEnergy for the whole mean. For the oscillating part one can use the individual reduced periods as in OrbitAverages, Section 2. In fact $Ph<1/2$ and $2\sigma N\le S$ since $\sqrt b\ge11585 z^{9.7}$.

Apply Cauchy–Schwarz to the main term in Section 3 of OrbitAverages with weights $\lambda_k=q_{|k|}/2$ on the signed list. At each $v$ use the last complete sum bound and then PoissonEnvelope, (3), including the central lattice point. This gives the main term below, since
$$
      |k|a_{|k|}\,(w_{|k|}/2)^2/\lambda_k=q_{|k|}/2 .
$$
For the endpoint use the first estimate in Section 4 of OrbitAverages with $r_C\le |k|$. The correction of the affine reference therefore satisfies
$$
 \begin{aligned}
   |e(t)|&\le \delta=\frac1{2N}+\frac Vb+
                \frac{1}{\sqrt b}\left(\sqrt{\pi\sigma P C A_*\mathcal M_*}
                                              +E_1/\pi\right),\\
   E_1&=\left(1.5+\log\frac{S}{2\sigma}\right) W-\sum_k w_k\log k
                     +\frac P{4\sigma}\sum_k w_k/\sqrt k .           \tag{3}
 \end{aligned}
$$
Both sums on the second line use positive $k<N$.

In (4) of DiscountedMotion use $\epsilon=\mp V/b$. This covers the clock multiplier since the comparison cost has magnitude at most $J+1$ and $|F_i(x)|\le1+|x|$. For the step with variable cost first use monotonicity to take the constant $A\mp\eta_2$. The step bound now costs $V/b$ in the interpolation. Use the excursion strip from $(V+1)/b$ to $(V+2)/b+E$, where
$$
               H'=H+1.55,\qquad E=h/3+H'h^2 .
$$
Indeed $\delta<.02$ below gives $|(\xi+e)'|\le H+1+\delta+1/2+V/b\le H'$. The argument inequality in Section 5 there needs
$$
                  \delta+H'h+E+(2V+3)/b\le\eta_2 .                 \tag{4}
$$
The lower and upper displacement allowances are then at most $1+2\delta+(V+2)/b+E<1.1$. It remains to verify (4).

## 3. Bounding the entire range by two evaluations

At $z=1$, set $N=112$, $P=P_0$, $H=H_0$. For the first triple we use
$$
               A_*\le6.66,\qquad \mathcal M_*\le6.95 .
$$
For the second we use $A_*\le7$ and $\mathcal M_*\le7.36$. Denote the applicable upper bounds by $A_0,M_0$. The rational checks are described in Section 4.

First vary $N$ continuously above 112 while freezing $P,H$ at $P_0,H_0$. A new $q_k$ starts at zero at $N=k$. Since $\arctan x\ge x/(1+x)$, we have $k a_k\le k+12.5$. Thus at $t=k/N$,
$$
      \partial_N q_k
       = \frac{\sqrt{k a_k}}{\pi N^2}(3t^2+t/2-1/4)
                        \le\frac{1.10}{N^{3/2}}\,t .
$$
Here $3t^2+t/2-1/4\le 3.25t$ on $[0,1]$. For each $d$, the number of positive multiples of $d$ below $N$, times $d$, is at most $N$. Therefore the increase of $A_*$ per unit of $N$ is at most $1.10/\sqrt N$. For the integral an upper bound on the increase is
$$
      \frac{1.10}{\sqrt N}\int_{\mathbb R}
                 \sup_{0<t\le1} t\,p_{t(H_0+\mathrm i\sigma)}(u)\,du .
$$
Indeed apply the derivative bound under each sum, scale $u$ by $N$, and take the same bound for the negative terms by reflection. The inequality can be integrated in $N$ before taking the maximum.

For $c=H_0/\sigma$ the last integral equals $1+(c-\arctan c)/\pi$. In fact the product by $t$ cancels the dilation factor in the density, and the supremum equals the peak on $0<u<H_0$ and the original density elsewhere. Use $c\le25/12$ and $\arctan c\ge\pi/2-1/c$ at that upper endpoint. The rate is below $1.48/\sqrt N$. Consequently either frozen bound increases by at most $2.96(\sqrt N-\sqrt{112})$. Since $2.96\sqrt{112}<5\min(A_0,M_0)$ and $1+5(s-1)\le s^5$ for $s\ge1$, both bounds can be multiplied by $z^{15/4}$.

Next, $T/\arctan T$ is increasing in $T$ and grows at most linearly in a scaling factor above one. Hence varying $P$ costs a further $z^{3/4}$ in both estimates. Finally the absolute derivative of the logarithm of a Poisson density in the common slope $H$ is at most $1/\sigma$. Since $H-H_0\le4\log z$, we obtain
$$
           A_*\le A_0 z^{9/2},\qquad
            \mathcal M_*\le M_0 z^{9/2+4/\sigma}.                    \tag{5}
$$

The remaining factors in (3) have simple majorants. We have $W\le1.63z$. At $N=112$ use the fixed check, then sum $\partial_N w_k\le3.25/(\pi N^2)$ and use $1.5\log z\le1.5(z-1)$. For every $N\ge112$,
$$
         \sum_k w_k\log k\ge3,\qquad \sum_k w_k/\sqrt k\le.89.
$$
For the first sum use $1-(k/112)^3$ in the numerator through $k=111$ and omit subsequent terms. For the second use $1.0625\zeta(3/2)/\pi$ and integrate the tail after 64.

Use subscript zero on $p,q$ for their values at $P_0$, and put
$$
 \begin{aligned}
   L_0 &=1/222+\frac{1.63P_0+9/11585}{11585}
                           +1.63\sqrt{\frac{2P_0q_0}{.6\cdot11585}},\\
   C_* &=p_0+q_0\left((.804+L_0)/\sigma\right)^2,\qquad
     U_0=\sqrt{\pi\sigma P_0 C_* A_0M_0},\\
   l_0&=1.5+\log(5\cdot11586/(2\pi\sigma)),\qquad
   V_0=(1.63 l_0-3+.89 P_0/(4\sigma))/\pi .
 \end{aligned}
$$
Both $Pp$ and $Pq$ are increasing on $P\ge1$ and grow at most linearly in a scaling factor above one. With $N\ge111z^{3/2}$, $V\le9z$ and $\sqrt b\ge11585 z^{9.7}$ this gives $L\le L_0$ and $PC\le P_0 C_* z^{3/2}$. Thus the square root in (3) is at most $U_0 z^{6.5}$ by (5). The logarithmic factor in $E_1$ is at most $l_0 z$ since $l_0>14\log2$. Also $1.63 l_0 z^2-3\le(1.63l_0-3)z^3$ for $z\ge1$ by differentiation. This gives $E_1/\pi\le V_0 z^3$.

Since $H'\le (H_0+1.55)z$ and $3V+3+.04H'\le40z$, the left side of (4) is at most
$$
   z^{-3/2}\left[\frac1{222}+
    \frac{U_0+V_0+.2(H_0+1.55+1/3)+40/11585}{11585}\right].
$$
The bracket is below $.014447$ and $.016448$, respectively. This proves (4) and hence (1). $\square$

## 4. Fixed rational upper sums

Run [verify_divisor_envelope.py](verify_divisor_envelope.py) with Python assertions enabled. For $a_k$ at $P_0$ the code uses the reciprocal of a lower sum for $\arctan T_k/T_k$, by Jensen's inequality on 16 equal subintervals of $[0,1]$. On the interval starting at $j/16$ the mean of the squared argument of $(1+s^2)^{-1}$ is $T_k^2(3j^2+3j+1)/(3\cdot16^2)$. Round $q_k$ up to units of $10^{-12}$.

The two signs together give an even integrand in (2). On the positive half-axis take grid points measured in hundredths from zero, adding the larger of 8 and the integer part of $x/25$ at coordinate $x$ until the first point at least $4\,000\,000$. There are 280 nodes. At each node sum both signed densities with the corresponding weights, then maximize over the odd divisors. The trapezoidal sum needs the factor $1.004$ by [PoissonEnvelope, (4)](PoissonEnvelope.md) using the two bounds on the second derivative there. Doubling the positive half cancels the half in the signed weights. For the tail beginning at $X$ in ordinary units use a common majorant denominator $(u-NH_0)^2$ for $u\ge X$. Its integral permits a single maximum of the numerator sums.

The resulting bounds for $A_*,\mathcal M_*$ rounded upwards to millionths are $(6.653510,6.938667)$ and $(6.990439,7.347943)$. Use $3.14159<\pi<3.14160$ and the log and square-root roundings of the checker. The integral is evaluated only at the two fixed parameter triples of Section 1.
