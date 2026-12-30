# The digital river criterion in every base from $2^{22}$

**Status.** Hand proof candidate with finite calculations in integers and rationals. The calculation uses the order of the phases on the longest cycles, one estimate per reduced denominator for intermediate cycles, and a count of binary words for the shortest cycles. The conclusion is uniform over starting values and fixed drifts. This extension has not been formalized in Lean.

**Theorem.** Let $b\ge 2^{22}=4\,194\,304$ be an integer and write $b-1=2^\alpha m$ with $m$ odd. Let $s_b$ be the base-$b$ digit sum. Fix an integer $e\ge0$ and put $T_e(x)=x+s_b(x)+e$. For integers $x,y\ge0$ with $x+e,y+e>0$,
$$
 \boxed{\quad
   (\exists i,j\ge0)\ T_e^i(x)=T_e^j(y)
       \quad\Longleftrightarrow\quad
         (\exists k\ge0)\ x+e\equiv2^k(y+e)\pmod m .\quad}
$$

Since $T_e(x)+e\equiv 2(x+e)\pmod m$ and doubling is invertible, the condition is necessary. For sufficiency use [AllPeriods23](AllPeriods23.md) when $b\ge2^{23}$. Set $B=2^{22}$ and suppose $B\le b<2B$. If $m_0=m/\gcd(x+e,m)$ is at most $b^2/(4B)$ use [ReducedDenominators](ReducedDenominators.md). For the rest take the negative stable lift of the label, with normalized phases $\alpha_i$. They have reduced denominator $m_0$, as explained there. Write
$$
         \ell=\operatorname{ord}_{m_0}(2),\qquad P=b/\ell,\qquad
         D=b-1,\qquad \lambda=\min_z\operatorname{avg}_i\{z-\alpha_i\}.
$$
The [block estimates](../comparison/BlockGrid.md) apply with their modulus equal to $m_0$.

## 1. The entrance test

Use the order-five construction of [CoupledRange](CoupledRange.md). For the last return of cost $a$, rounded width $w$, launch reduction $r$ and transfer tolerance $\eta$, take
$$
 d_-=\lfloor b(a-w-r-\eta)-32\rfloor,\qquad
 d_+=\lceil b(a+\eta)+8\rceil,\qquad C=1-d_- .
$$
Write $c=\min c_i$ and $g_*=\min g_i$ for the finite-peak and first speed-$b$ coefficients on the rotation orbits. The integer comparison gives $2-d_+\le c_i\le C$ and a common early exit at $C$, as detailed below. Take $U=C-c+N+3$ with $N\le1392$ by [CircularReturns](CircularReturns.md). We will use
$$
         (g_*-C)/b\ge G+\nu t,\qquad U/b\le W+t,\qquad 0\le t\le t_* .
                                                                    \tag{1}
$$
On each radix interval $[b_-,b_+)$ the tests are
$$
 \begin{split}
 q'\sigma&\le b_-W,\qquad 20(W+t_*)\le\sigma,\\
 \log(1+b_+W/\sigma)&<\sigma G/W,\qquad
  1+\log(1+b_+(W+t_*)/\sigma)<\nu\sigma .                          \tag{2}
 \end{split}
$$
As in [ThreeQuarters, Section 1](ThreeQuarters.md) the last inequality bounds the derivative of $z\log(1+b_+z/\sigma)$. Thus we can take $\lambda_0=\sigma/(b(W+t))$.

Use the following parameters.
$$
\begin{array}{c|rrr|rr}
  P&q'&j&\sigma&\nu&t_*\\\hline
 [1,56)&100000&833&.963&52/3&.066\cdot3/55\\
 [56,320)&30000&301&.905&52/3&.066\cdot3/55\\
 [320,\infty)&10000&123&.888&35&13/(72\cdot36)
\end{array}
$$
The last two rows use [HarmonicEntrance](HarmonicEntrance.md) as in ReducedDenominators. For the first row use [OrbitWeights](OrbitWeights.md) with its upper bound on $\lambda_0$ changed to $1/100000$ and $\lambda_0 U\le.963$. In Section 1 there, with the indicated $q',j$, the auxiliary $t$ exceeds 200, $\lambda t<.118$ and $\lambda W<.166$ in the notation of that section. In particular $1/L_y+2y^k<1$. The estimates in Sections 2–3 are unchanged with these parameters. In Section 4 separate the two affine lower bounds at $\mu=.520$ and replace $.973$ by $.963$. The four differences exceed $.0018$. The bound $\log(1+1/\lambda_0)<13.65$ and $N+3\le1400$ still hold.

## 2. Long periods, $P<56$

Take $G_1=R(1/2-z)$ and $|A|\le3.07$. Apply [OrbitAverages](../comparison/OrbitAverages.md) to each denominator. When the test there succeeds it supplies (1)–(2) using the return estimates of this section and its own displacement and speed bounds. When that test is insufficient, [SignedClockShifts](SignedClockShifts.md) also uses the same estimates to locate a simultaneous velocity between two translates of $G_1$. For the remaining denominators use [CyclicBlocks, (7)](../comparison/CyclicBlocks.md) with allowance $1.004$, $\eta_2=.01522$ and $g_*/b>.48$ by BlockGrid. In each case the velocity is common to every rotation on the label.

For the first two sign intervals use Section 2 of [OuterPeriods](OuterPeriods.md) with uniform error zero. In particular
$$
 .077<p_1<.087,\quad .118<d_1<.128,\quad
 p_2<.032,\quad q_2-1>.0163,\quad d_2<.066,\quad
 G_1(x)-G_{1,-}(x+1+\theta)\ge 1/3\quad(\theta>0).
$$
Apply [DigitProfile](../comparison/DigitProfile.md) with input $G_1$, $a_1=p_2$, $Q_1=q_2$, $w_1=d_2$, and three fractional parts. Use $r=.000322$ for both returns and the last launch. The gain $\min(z,1/2)/5$ gives the two-hit numerators 165 and 1341 at depth 19 as in ReducedDenominators. The four-cell estimate of CoupledRange, Section 3.2, gives
$$
                 w_3\le52/B+t,\qquad
          Q_3\ge q_2-2r-52/B+(52/3)t .                             \tag{3}
$$
Indeed the seed $.066$ and intercept $.85$ suffice and $.0163>3r+52/B$.

The reflected-window comparison of ReducedDenominators, Section 2, at speed bound $3.62$ uses $h=2.72/\sqrt b$ and
$$
       R_*=(1.013\cdot3.62/(2h)+460)/b,\qquad
                         \rho=3R_*,\qquad g_0=R_*+711/b .
$$
The block calculation fits the allowance $1.012$ used before taking this rate. For the joint energy bound use Section 5 of OrbitAverages in the same transfer and entrance inequalities. The domain of the arguments and the line at $a_3-r-1$ follow with the smaller $p_2$ and zero affine error. For the ordered blocks evaluate
$$
 \eta=.01522+5.44/\sqrt b+2600/b,\qquad
 G=.4963-3r-\eta-120/B,\qquad W=r+2\eta+1500/B .
$$
For (2) estimate $\eta$ at the lower endpoint using the integer part of its square root. Take successive radix endpoints $B/16$ times $16,17,18,20,24,28,32$.

## 3. Matched clocks, $56\le P<320$

Use the first four rows of [BlockGrid, (3)](../comparison/BlockGrid.md), writing $p$ for the lower period-ratio endpoint and $\delta$ for the indicated error ceiling. In the same order take $k=5,5,5,6$. Follow CoupledRange, Section 3, with the transfer at the lower base of ReducedDenominators, Section 3. More explicitly take
$$
   C_0=1.022,\qquad \eta_2=.5/p+20/B,\qquad
       e_c=1.32/p+1000/B,\qquad e_g=2.82/p+1000/B .
$$
The clock location and the two-radius tests use the displayed $\delta$ for the original mean. They give the drop $1/k$ and the same width seed $.066$ and intercept $.85$ as before. The two-hit tests with gain $\min(z,1/2)/(k+2)$ use $r=.000414,.000460$ at $k=5,6$ respectively, at depth 19. This gives (3) with $q_2$ replaced by the matched endpoint $\bar q_2$.

On the first row split the radix at $5B/4,6B/4$, with $10^6 h=1570,1400,1280$ respectively. Elsewhere take the whole range with $h=.0019$. Use
$$
 R_*=(1.024\cdot 2/h+520)/b_-,\qquad
 \rho=kR_*,\qquad g_0=R_*+801/b_-,\qquad
 \eta=\eta_2+h+\frac B{B-1}(\rho+g_0)+2/b_- .
$$
The reflected-window hypotheses are $b_-h/4\ge1500$ and $1.022\cdot3000/2997<1.024$. The arguments and speed fit $3.18$ and 4 as in CoupledRange. With $\beta=.6/p+64/B$ for $\delta\le.08$ and $.8/p+64/B$ otherwise, use
$$
 G=\max(.5163-2\delta,.4375-\delta)-e_c-\beta-3r-\eta-120/B,\qquad
                         W=r+2\eta+1500/B .
$$
This uses $g_*/b>\lambda-\beta$ from the full-period calculation of CoupledRange, (2), and $\lambda\ge.5-\delta$.

## 4. Shorter periods, $P\ge320$

Here no matched field is needed. Use four fractional parts above the original mean as in ReducedDenominators, Section 3. With $10^6(r_2,r_3,r_4)=(17,96,538)$, $r=r_4$ and $S=r_2+r_3+r_4$, the one-hit tests of depth 17 have numerators 65, 398 and 2251. Every constant binary run has length below 23. Thus the frequency of $01$ is at least $1/46$, and the margin $1/48$ for the construction holds by [BinaryWidth](../comparison/BinaryWidth.md). The proof of CoupledRange, Section 2, gives
$$
         w_4\le50/B+t,\qquad Q_4\ge q_1-S-75/B+35t .
$$
On a row beginning at $P=p$, take
$$
 \eta=2.85/p+600/B,\qquad g_0=1/(4p)+3/p^2+433/B,
 \qquad G=L-r-S-\eta-120/B,\quad W=r+2\eta+1500/B,
$$
where $L$ is a lower bound on $g_*/b+q_1-1$. The angular speed bound $5.17$ and $g_0<.001$ suffice for the direct transfer. Use $[B,2B)$ as a single radix interval.

For $320\le P<1200$ take each of the last four rows of BlockGrid with error $\delta$. Use $L=7/16-\delta-.8/p-64/B$ from the same full-period calculation and $q_1>15/16$.

### Counting distinct words

For $P\ge1200$ the following counts replace any further scan. The first 23 bits of the $\ell$ fractions are distinct since they are spaced by at least $1/m_0>2^{-23}$. Let $v_j$ be the frequency of zeros among the last $j$ zeros before a one in the cyclic expansion. This counts all the zeros of a run shorter than $j$. On each finite word let $W_j$ count the occurrences of $0^h1$, $1\le h\le j$, wholly in the word. For $0\le i<j$ the number of length-$n$ words with $W_j=i$ is
$$
                         {n\choose i+1}+\mathbf1_{i=0}.
$$
Indeed all zeros before the last one must then be counted. A run losing any zero would contribute at least $j$. Choose those $i$ zeros and the last one, or take the word of all zeros. Each cyclic occurrence is counted at most 22 times among the length-23 words. Counting deficits below three and two respectively gives
$$
        v_3\ge\frac{3-2349/\ell}{22},\qquad
        v_2\ge\frac{2-301/\ell}{22}.                                \tag{4}
$$
For example $2349=3\cdot24+2\cdot253+1771$. The proportion of all zeros is at least $(3-302/\ell)/23$ by the ordinary binomial counts.

For $1200\le P<1800$ take the successive endpoints $1200,1300,1500,1800$. On $[p,p')$ put
$$
          u_3=(3-2349p'/B)/22,\qquad z=\min(.103,u_3).
$$
We claim $\lambda\ge z$. At a minimizing representative $x<1/2$ we have $\lambda=x+\Pr(x<\alpha_i<1/2)$. For $x\le1/16$ this counts all the zeros of $v_3$. For $1/16<x\le1/8$ it counts those of $v_2\ge2v_3/3$. Above $1/8$ the first term suffices.

At $x>1/2$ use $s=\Pr(1/2<\alpha_i\le x)$ and $u=1-s$. Then $\lambda=x-s$. For $s\le2/3$ the six columns of [CyclicPrefix, Section 2](../comparison/CyclicPrefix.md) give $x-s\ge1/8$. For $s>2/3$, (4) of CyclicPrefix gives $1-x\le8u^2/7$. Also $u$ is at least the proportion of zeros, which exceeds $.12$ throughout the three rows. Thus $\lambda\ge u-8u^2/7>.103$ on $.12\le u<1/3$. This proves the claim.

Use [CyclicPrefix, (2)](../comparison/CyclicPrefix.md) with
$$
 L=\min(.09,3z/4+z^2/2)-2.42/p-40/B .
$$
For $1800\le P<4000$ use (4) with $v_2\ge .070$. From $P=4000$ use $v_2\ge1/23$ by grouping each zero run with the following one run. Use $L=.75v+.9v^2-2.42/p-40/B$ with the indicated lower bound $v$ on each row.

## 5. Conclusion

In each of the three regimes apply the translated upper return, complemented reverse return and shortened signed launch of [CoupledRange, Section 4](CoupledRange.md). The transfer errors satisfy the hypotheses there by the bounds above. The signed line has length $w+20/b<.01$, and the respective reserves of the one-hit or two-hit calculation survive the error. The upper and recovery steps use $505b<b^4/4$ and $16b^3+1<20b^3$. This proves the common early exit and the peak bounds used in Section 1. The roundings fit $120/B$ and $1500/B$ in (1). In all rows $d_++10<.18b$, so the remaining size conditions follow from $g_i\le\lceil b/2\rceil+8$ as in CoupledRange.

The first logarithmic difference $\sigma G/W-\log(1+b_+W/\sigma)$ in (2) exceeds $.1004$ on all 21 tests. The second test allows the full coupled width interval. The corresponding entrance theorem proves the required meeting. $\square$

**Reproduction.** Use the [rational entrance tests](verify_all_periods_22.py) together with the full command in [BlockGrid](../comparison/BlockGrid.md). The latter includes the two scans. All earlier ranges are covered by the separate results cited at the beginning.
