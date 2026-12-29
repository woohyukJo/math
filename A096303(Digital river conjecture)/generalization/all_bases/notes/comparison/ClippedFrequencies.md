# A flat interval in the frequency multiplier

**Status.** Hand comparison with an integer interval calculation. This estimate concerns $2^{26}\le b<2^{27}$ and a stable nonzero doubling cycle of length $\ell$ with $P=b/\ell<128$. It uses all initial rotations of that cycle. The [Python bounds](verify_clipped_frequencies.py) and the [C sum](clipped_frequencies.c) cover continuous ranges of slopes and lattice spacings, independently of the individual bases in the interval.

Retain the centered field $f$ of [CenteredAverage](CenteredAverage.md) with $K=104$, its unaveraged field $f_0$ and the first rotation $G=Rf$. Use the two order-two rules of [ClockMatching, (1)](ClockMatching.md), with costs in the scaled units there.

**Theorem.** The two inequalities (2) of ClockMatching hold at $|A|\le4.27$ with velocity $G$, displacement allowance $1.01$ and cost tolerance
$$
            \eta_2=\frac1{\pi K}+\frac{C}{\sqrt b}+\frac{260}{b}.     \tag{1}
$$
In the table $\delta$ bounds the deviation of both $f_0$ and $f$ from $1/2-x$. Each interval includes its left endpoint.
$$
\begin{array}{c|r|r|r|r}
 P&10^3\delta&h&C& \text{computed charge, rounded up}\\\hline
 [1,2)&4&280&76&75.695\\
 [2,4)&6&171&77.5&77.145\\
 [4,8)&9&108&77.5&76.806\\
 [8,16)&14&69&76&75.359\\
 [16,24)&18&51&74&73.617\\
 [24,32)&22&42&74.5&73.985\\
 [32,48)&28&33&72&71.144\\
 [48,64)&34&27&73&72.136\\
 [64,128)&53&17&74&72.786
\end{array}                                                         \tag{2}
$$
The full means use CenteredAverage, (3), with the displayed smoothing parameter $h$. The proof of that estimate uses the complete sum and $m\le b$ for the reduced denominator $m$. These remain valid here.

## 1. The two kernels

Use the normalization of [FrequencyGrid](FrequencyGrid.md),
$$
 a(k)=\frac{1}{\pi k}\left(\frac{\sin(k/K)}{k/K}\right)^2,\qquad
  g=\gcd(k,m),\quad n_g=\operatorname{ord}_{m/g}(2),\quad B_g=b/n_g ,
$$
where the period at denominator one is one. Write $d=ku-v B_g$ for a nonconstant time frequency $v$ and a slope $|u|\le H\le6$. Fix $1\le c\le4$ and put $h_k=c\sqrt k$. Use the multiplier
$$
 w(x)=\min(3x^2,|x|,1),\qquad
          \frac{w(d/h_k)}{b(1-\exp(2\pi\mathrm i d/b))}
$$
with value zero at the origin. For $1/3<|x|<1$ the function $w(x)/x$ is constant on each of the two components. The cost of the nonconstant part of the multiplier there involves only the regular remainder. Define
$$
 Q_1(x)=1-w(x),\qquad
 Q_2(x)=\begin{cases}
 3& |x|\le1/3,\\
 0& 1/3<|x|<1,\\
 1/x^2& |x|\ge1 .
 \end{cases}
$$
Let $A_1,A_2$ bound the two sums
$$
  \sup_{|u|\le H}\frac1c\sum_{k\ge1}\frac{a(k)B_g}{\sqrt g}
                \sum_{v\in\mathbb Z\setminus\{0\}}
                     Q_i\left(\frac{ku-v B_g}{c\sqrt k}\right)       \tag{3}
$$
for the given $P$ interval and $c$. We use these bounds only when $H/c\le2$.

## 2. The error over a time interval

Use the centered list estimate of [SeamVariation, Section 1](SeamVariation.md). For a reference argument with slope bounded by $H$, slope variation $V$ and elapsed time $T$, the argument allowance and displacement error become
$$
 \frac1{\pi K}+\frac{H}{3\sqrt b}+\frac{10}{b},\qquad
     \frac{(cA_1+0.005)T+\gamma V+J_0}{\sqrt b} ,                    \tag{4}
$$
where $P_0$ is the left endpoint in (2) and
$$
 \gamma=\frac{A_2}{2\pi c}+0.003,\qquad
 N_0=\lceil17400/P_0\rceil,\qquad
 J_0=\frac{(6.01+2\log N_0)1.74+(H/c)7.3}{\pi}+0.2 .
$$

To check the changes, apply [VariationAverage, Section 3](VariationAverage.md) for $k\le b/128$ and the centered triangular time weights of length $L_0=\lfloor\sqrt b/3\rfloor\ge2730$. For $|d|\le0.55b$ the modulus of the multiplier is at most $1/(2\pi\max(h_k,|d|))+1/b$. The modulus of its derivative is bounded almost everywhere by
$$
               \frac{Q_2(d/h_k)}{2\pi h_k^2}
                          +\frac{10}{b^2}+\frac{1}{b h_k}.
$$
Indeed the derivative of the principal imaginary term comes from $w(d/h_k)/(2\pi d)$. For the cotangent remainder use $|w'|\le2$ and the same bound $3\pi/b^2$ there. The last term bounds the real derivative. The multiplier is locally absolutely continuous, including across the ends of the flat parts.

For the last derivative term keep the time weights $W_v$ of CenteredAverage. Their sum over the nonconstant frequencies of a period is at most $n_g/L_0$. Thus the contribution to the variation coefficient after summation is at most $\sum_k a(k)\sqrt{k}/L_0\le7.3/L_0$. With $20K/b$ from the other remainder this is less than $0.003$. The residual and the principal derivative contribute $cA_1$ and $A_2/(2\pi c)$ by summation by parts, using (3) on the slopes between consecutive samples. The time-frequency tail and the count-to-height conversion cost at most
$$
                4\cdot128^2 K^2/(\pi b^{3/2})+12/\sqrt b<0.005
$$
per time unit in the scaled error. The two spatial sums with weights $1,\sqrt k$ are below $1.74,7.3$ by the same squared-sine calculation as in [ClockComparison](../rivers/ClockComparison.md). The two-end estimate of SeamVariation applies since $b/(2L_0)\le17400$ and $N_0\ge128$. This proves (4).

Using the variation bound $vT+jn+e$ with $n$ interior clock seams from SeamVariation, take intervals of length $1/100$ in the cost variable. Write $R=cA_1+0.005$. The charge from the shifted comparison is
$$
                 2R+\gamma(2v+j+e)+J_0+H/3.
$$
When the reciprocal-slope option of that proof is present, use also its charge $qR+\gamma(q(v+j)+e+j)+J_0+H/3$ and take the smaller. The scalar calculation takes $H=1+\delta+\max|A+1/2|$ on the interval and tries $c=1,9/8,\ldots,4$ and $1.49,1.99$, retaining $H/c\le2$. Taking the smallest resulting charge on each cost interval gives (2), with the bounds on (3) below. The adverse height strip has width including its initial gap at most $C/\sqrt b+250/b<0.010$. Thus the displacement allowance is valid. The time shift, the removal of partial end intervals and the treatment of integer contacts are exactly those in SeamVariation, Sections 2–3.

## 3. The lattice ranges

For the tail $k>4096$ use Section 2 of FrequencyGrid with $K=104$. Write $A\beta+F|u|$ for its band estimate at radius $\beta\sqrt k$, including the factor $(K/4096)^2$. The first kernel is at most $(1-x^2)_+$. The second is at most $\min(1,1/x^2)+2\mathbf1_{\{|x|\le1/3\}}$. Using $|u|/c\le2$ gives respective charges $2A/3+2F<0.11$ and $8A/3+6F<0.40$. These are included in the maxima.

For the finite sum group $k=gj$ and set $R=B_g/(gc)$, $t=|u|/c$. Use the monotone envelope of the squared sine weights and the exponent-vector reduction of FrequencyGrid, (3), with three changes.

* Retain membership of $3,5,7$ among the primes dividing $m$, and replace all larger primes by the first available primes above seven in order. Exclude multiples in $j$ of each retained prime dividing $m$ but not $g$. Use the product bound $m<2^{27}$. With $r$ distinct prime factors of $m$ and $\nu(g)$ of $g$, keep only $2^{r-1}<P_{\rm upper}$. As there, $B_g/g\ge2^{\max(0,r-1-\nu(g))}$ by the least common multiple of the unit group orders. Indeed the denominator after reduction still contains at least $r-\nu(g)$ odd primes. For $g$ supported on $3,5,7$ retain also $B_g/g\ge P_0/g$.
* We have the upper bound $R\le P/c$. The $\ell$ distinct residues on the full cycle project to $n_g$ residues modulo $m/g$, each with at most $g$ lifts. Thus $\ell\le g n_g$. Keep the same $R$ in the divisor replacement. It suffices to cover $1/4\le R\le128$.
* The first kernel is nonincreasing in distance. For the second kernel when $g$ has any prime above seven, use the nonincreasing majorant with the middle value replaced by one. Thus reducing $g$ in the factor $1/\sqrt g$, the weight envelope and the distance $\sqrt{g/j}\,|jt-vR|$ gives an upper bound. If all primes of $g$ are retained, $g$ itself has not changed and we can keep the middle gap with the interval check below.

## 4. Integer enclosure

Use the grid of FrequencyGrid, Section 4, with denominator $D_0=4096$, spacing steps $d'= \lceil97d/96\rceil$ and angular mesh $8/D_0$. Scan $d$ starting at $D_0/4$ up to $128D_0$. Store the two maxima for each of the angular upper endpoints
$$
                  (6,8,9,10,11,12,13,14,15,16)/8
$$
and separately for the spacing bins indexed by $\lfloor\log_2(4d'/D_0)\rfloor$. If $d\le D_0 R\le d'$, we have $R\le d'/D_0<1.012 R$. The Python summation includes every bin intersecting the resulting range for the upper endpoint, with the preceding lower bound and upper endpoint $1.012 P_{\rm upper}/c$. For each choice in (4) use the first angular upper endpoint at least $H/c$.

As in FrequencyGrid, contract $R$ to $d/D_0$ by multiplying both $R,t$ by $d/(D_0R)$. At fixed $j$, let $x$ be the distance from $vd$ to $[ja,j(a+8)]$ on the contracted angular grid. Put $M=\lfloor D_0\sqrt{j/g}\rfloor$. The first kernel on the nonzero frequencies is bounded on the three successive pieces by
$$
 1-3g x^2/(jD_0^2)\quad (3x\le M),\qquad
 1-x/(M+1)\quad (3x>M,\ x\le M),\qquad 0\quad(x>M).
$$
For the second kernel the bounds are $3,1,jD_0^2/(g x^2)$ on the same pieces. In the middle part one may use **zero** for unchanged $g$ when
$$
                       x+8j\le0.988M .
$$
Indeed the original distance before contraction is multiplied back by at most $97/96+1/1024<1/0.988$, so the normalized argument has absolute value strictly between $1/3$ and one. At endpoints where the unrounded radius is not integral use $3x>M$ with $3x$ integral for the lower inequality. All frequencies on either side of the grid interval form arithmetic progressions. Sum the squares and first powers in the first two parts and use the two explicit inverse squares and integral tail of FrequencyGrid for the last one. The count at zero is removed using a lower rounding of its included bound. Rounding directions for the weights and the output are unchanged.

The integral loop uses the same checked $2^{59}$ bound after addition as FrequencyGrid. The maximum radius still satisfies $gM\le2^{18}$. The cubic count and weighted sum of squares fit with the additional factor three. The integer product for the linear part is at most $2^{20}\cdot257\cdot 2^{18}$ before division. Also $d\le2^{19}$, $g\le4096$, so the inverse-square denominators fit with room even when the third sample has distance $M+3d$. With at most 33 interior points and at most $257$ points before the tail on each side, a kernel sum is below $2300\cdot2^{20}$ and its product with a weight at most $2^{29}+1$ is below $2^{61}$. This verifies the unsigned range. The remaining operations use Python integers and rationals.

Run `python -B verify_clipped_frequencies.py --grid --jobs 14` in this directory to reproduce (2). This evaluates 993 divisor and exclusion pairs in 1,225 independent parts. Omitting `--grid` runs the scalar checks alone. No empirical estimate of any phase trajectory is used. $\square$
