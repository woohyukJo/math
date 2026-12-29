# Phase energy at one fixed time frequency

**Status.** A hand inequality for any nonzero doubling cycle and a range application with a finite arithmetic calculation. The calculation uses [phase_energy.c](phase_energy.c) and [verify_phase_energy.py](verify_phase_energy.py). Its interval bounds and integer conventions are in [PhaseGrid](PhaseGrid.md).

## 1. The common squared norm

Let $m>1$ be odd and $a$ prime to $m$. Write $\ell=\operatorname{ord}_m(2)$, $\alpha_i=\{a2^i/m\}$ and $\mathrm e(z)=\exp(2\pi\mathrm iz)$. For an integer $v$ put
$$
       T_v(k)=\frac1\ell\sum_{i=0}^{\ell-1}
                            \mathrm e(k\alpha_i-vi/\ell).
$$
Group a list of signed spatial frequencies $k$ by their doubling orbits $C$ **modulo $m$**. Put
$$
       g_k=(k,m),\qquad n_C=\operatorname{ord}_{m/g_k}(2),
             \qquad r_C=\ell/n_C ,
$$
using order one for modulus one. Every member of $C$ has the same $g_k$. We have $1\le r_C\le g_k$ by counting the fibers of the projection of the phase cycle modulo $m/g_k$.

**Lemma.** For nonnegative weights $a_k$ on any finite list, allowing repetitions, and $P=b/\ell$ with $m<b$,
$$
 \boxed{\quad
 \sqrt b\sum_k a_k |T_v(k)|
    \ \le\ P\left(\sum_{C:r_C\mid v} r_C
                             \left(\sum_{k\in C}a_k\right)^2\right)^{1/2}.
       \quad}                                                       \tag{1}
$$
The inner sum is over the given list in that orbit. The same inequality holds at $v=0$ for the difference from the transform of the uniform measure on all units, with the additional factor $\sqrt{1-1/t}$, $t=\varphi(m)/\ell$.

Indeed $T_v(2k)=\mathrm e(v/\ell)T_v(k)$, so the magnitude is constant over a whole orbit of $n_C$ residues. The coefficient is zero unless $r_C\mid v$. Orthogonality over all spatial frequencies gives
$$
                 \sum_{k\bmod m}|T_v(k)|^2=m/\ell
$$
since the phases are distinct. At zero time frequency subtracting the uniform measure on all units multiplies the squared norm by $1-1/t$. The difference is still constant on each orbit. Cauchy–Schwarz with multiplicities $n_C$ proves (1).

We will also use $\sqrt b |T_v(k)|\le P r_C/\sqrt{g_k}$ by applying the same argument to the single projected cycle modulo $m/g_k$. The energy inequality allows much smaller bounds than the sum of these individual estimates. Crucially (1) holds simultaneously for every choice of the initial unit $a$.

## 2. The full mean

Take $N=120$ and use the one-sided polynomials of [WeightedBand, Section 1](WeightedBand.md). Keep $A_k,D_k,w_k$ from that note. For a nonnegative list $z=(z_1,\ldots,z_{119})$ put
$$
     z_C=\sum_{1\le |k|<N,\ k\in C}z_{|k|},\qquad
       M(z)=\left(\sum_C r_C z_C^2\right)^{1/2},\qquad
       M_2(z)=\left(\max_C r_C (z^2)_C\right)^{1/2}.
$$
In $M_2$ the entries are squared before summation. Let $f$ be the common field obtained by averaging the two polynomial means there. Use $\lambda$ for the minimum of $\operatorname{avg}_i\{x-\alpha_i\}$ and $f_0$ for the original mean. Write
$$
   \xi=P/\sqrt b,\qquad \tau=\sqrt{1-1/t},\qquad
   \Delta=2P/b,\qquad
   a_k=A_k/(2\pi k),\quad d_k=D_k/(2\pi k).
$$
With $e(x)=f(x)-(1/2-x)$ the following suffice:
$$
 \begin{split}
   \|e\|_\infty&\le \xi\tau M(a)+1.8\Delta,\\
   \|e'\|_\infty&\le \xi\tau M(A)+250\Delta,\\
   \|e'\|_2&\le \xi\min\{\tau M_2(A),11.70\tau^2\}+250\Delta,\\
   \sqrt b\,|\text{either polynomial mean}-f|
              &\le E_0=P\tau M(d)+2P/(\pi\sqrt b).
 \end{split}                                                       \tag{2}
$$
Here and below the polynomial means include their shifts by $1/240$. For the part after subtraction of the uniform transform these bounds follow from (1). For $M_2$ use Parseval on $e'$ and bound the weighted sum of squares by the common squared norm times the largest orbit factor. The other bound for that term is [CosetEnergy, (1)](CosetEnergy.md) after deletion of the principal character, using the decreasing upper envelope $U_k$ of WeightedBand with $2\sum U_k^2<2\cdot.57N<11.70^2$. For the part on all units use the prefix bound on the absolute Ramanujan sums in WeightedBand. The constants use $1.04 H_{119}/\pi<1.8$ and $2.08N<250$.

Denote the first three bounds by $d,d_s,\epsilon$. For the original mean take
$$
 d_0=\min\left\{d+\frac1{240}+\frac{E_0}{\sqrt b},\
                \text{last bound of CosetEnergy, (3)}\right\}.        \tag{3}
$$
The first term follows from the shifted one-sided inequalities. In particular $\lambda\ge1/2-d_0$. The calculation below gives $d<.015$, $d_s<.86$, so $f$ is decreasing. It is smooth, has $f(z+1)=f(z)-1$ and $\int_0^1 f=0$ by construction.

## 3. The moving comparison

Take $2^{23}\le b<3\cdot2^{22}$, $m=b-1$ odd, and $3<P<40$. At every $|A|\le3.07$ consider the lower and upper rules of [ClockMatching, (1)](ClockMatching.md). With the spectral ceiling $C_{\rm sp}$ of PhaseGrid for the range in use, set
$$
                    \eta_2=1/240+C_{\rm sp}/\sqrt b+260/b .        \tag{4}
$$
Then at $A-\eta_2$ for the lower comparison and $A+\eta_2$ for the upper one, respectively,
$$
        X_{nb}-X_0\ge n(Rf)(A)-1.013,\qquad
        X_{nb}-X_0\le n(Rf)_-(A)+1.013 .
$$
These hold for all positive integers $n$ and all starting rotations.

Use the interpolation and centering argument of WeightedBand, Section 3, now with time radius $L_0=1/(3500\pi)$ and the reference clock and angular shifts of [CoherentSpectrum](CoherentSpectrum.md). The time expansion of the phase at each $k$ has coefficient at frequency $vP$ of magnitude at most $|T_v(k)|$, since the samples are held through one step. This applies to all aliases and all starting rotations. The time smoothing adds the multiplier bound $W_v=\min(1,3500^2/(vP)^2)$. The constant mode is covered by (2) and costs $E_0$ per time in units of $1/\sqrt b$.

For completeness, the reference has unwrapped argument $A+t'-Y$ at shifted clock $t'$. Write $u$ for its slope. Use
$$
 L(x)=\operatorname{sgn}(x)\min\{3|x|/c^2,\,1/c,\,1/|x|\},\qquad
                       c=1.80,\qquad L(0)=0 .
$$
On real slopes use the four kernels of CoherentSpectrum, (3)–(4), at $x=(ku\mp vP)/\sqrt k$, $k>0,v>0$:
$$
\begin{split}
 R(x,u)&=\left|1-xL(x)+\frac{\mathrm i uL'(x)}{2\pi}\right|,
               &D(x)&=\frac{|L'(x)|}{2\pi},\\
 Z(x,k)&=\frac{|L(x+\sqrt k/2)-L(x-\sqrt k/2)|}{2\pi\sqrt k},
               &J(x,k)&=\frac{|L(x)|}{\pi\sqrt k}.
\end{split}                                                        \tag{5}
$$
The slope for $Z$ is the midpoint of a unit jump. The time frequencies $v,-v$ at positive $k$ correspond in (1) to the signed indices $k,-k$ since $|T_{-v}(k)|=|T_v(-k)|$. The spatial weight $w_k$ already accounts for complex conjugation. For $u<0$ the permutation $C\mapsto-C$ gives the same bound as at $|u|$.

For each kernel and each $v>0$ use (1) with weights $w_{|k|}$ times the corresponding kernel and time multiplier. Apply this at fixed slope before integrating. Thus one sum for each of the four kernels replaces the sums of individual frequency bounds in CoherentSpectrum. This substitution uses no cancellation in the signs of different free arcs, or at different clock phases. The bounds on the continuous part, starts and ends of waits, unit jumps and partial mismatch intervals there require only (2), the form of the reference equation, and these four upper sums. The angular surplus uses $f$ because the difference of each one-sided mean from $f$ has already been charged. In the step before removing the clock and height floors, monotonicity is used on the original step functions, as in WeightedBand.

## 4. The infinite part of the time sum

Let $T=680$, $H=4.65$. All slopes, including intermediate slopes at jumps, have magnitude at most $H$. In the finite calculation take at least all $vP\le T$. Write $z_k=Hk/T$, $u_k=1/(1-z_k)$, and $o_k$ for the odd part of $k$. For $vP>T$, $T-Hk>2\sqrt k$ ensures the reciprocal formula for $L$. For the derivative kernel use the tail
$$
        D_{\rm tail}=\sum_{k=1}^{119}\frac{w_k k}{2\pi T}
            \left(1+u_k+\frac{P\sqrt{o_k}}T(1+u_k^2)\right).         \tag{6}
$$
Indeed at any fixed slope one sign has denominator at least $vP$ and the other at least $vP-Hk$. For each sign use the individual coefficient $P r_C/\sqrt{g_k}$ with time spacing $P r_C$. The decreasing sum is bounded by its integral divided by the spacing plus its first possible value. Use $1/\sqrt{g_k}\le1$ and $r_C/\sqrt{g_k}\le\sqrt{o_k}$. The same tail bounds $Z$ by integrating the derivative across one unit. For the residual kernel the cost is $|u|D_{\rm tail}$.

For $J$ write $W_C^*=\sum_{k\in C,\ 1\le|k|<N}w_{|k|}$ and take $c_0=2.14>\tfrac12+\log(3500/T)$. A bound is
$$
 \begin{split}
 J_{\rm tail}={}&\frac1\pi\sqrt{(c_0+P/T)
          \left(c_0\sum_C(W_C^*)^2+(P/T)\sum_C r_C(W_C^*)^2\right)}\\
 &+\frac1\pi\sum_{k=1}^{119}w_k
       \left[-\log(1-z_k)+\frac{P\sqrt{o_k}}T z_k u_k\right].
 \end{split}                                                       \tag{7}
$$
First replace both reciprocals by $1/(vP)$. Apply (1), then Cauchy–Schwarz in $v$ with weights $W_v/v$. The sum of those weights for $vP>T$ is at most $c_0+P/T$. For $r_C\mid v$ the sum multiplied by $r_C$ is at most $c_0+Pr_C/T$. These bounds follow by the same decreasing sum estimate. This proves the first line. At most one sign needs a further term. Integrate $1/(x-Hk)-1/x$ from $T$ to infinity and include the first possible value with the individual coefficient bound. This proves the second line.

## 5. Conclusion of the comparison

[PhaseGrid](PhaseGrid.md) supplies $C_{\rm sp}<34.132$ by applying the motion inequalities of CoherentSpectrum to these sums, including (6)–(7). In particular $34.132/\sqrt b+260/b<.013$. Thus the adverse strip and the whole-period estimate of [ShiftedSeams](ShiftedSeams.md) give (4) and its two displacement inequalities. $\square$

The restriction to $3<P<40$ and to the stated radix interval is used for the numerical conclusion. The norm in (1) applies to any cycle, at each time frequency separately.
