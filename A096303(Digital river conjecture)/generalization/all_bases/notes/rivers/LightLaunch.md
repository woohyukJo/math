# Meeting in every base from $2^{16}$

**Status.** Hand proof candidate with reproducible finite integer and rational tests. The extension uses a separate charge for each side of the digit comparison, faster initial motion, and [two integer words](StripWord.md) for the remaining cases. This extension has not been formalized in Lean.

**Theorem.** Let $b\ge2^{16}=65\,536$ be an integer. Write $b-1=2^\alpha m$ with $m$ odd. For the sum $s_b$ of base-$b$ digits put $T_e(x)=x+s_b(x)+e$, with any fixed integer $e\ge0$. For integers $x,y\ge0$ with $x+e,y+e>0$,
$$
    \boxed{\quad
       (\exists i,j\ge0)\ T_e^i(x)=T_e^j(y)
             \quad\Longleftrightarrow\quad
       (\exists k\ge0)\ x+e\equiv2^k(y+e)\pmod m .
    \quad}
$$

The congruence is necessary since $T_e(x)+e\equiv2(x+e)\pmod m$ and doubling is invertible. For sufficiency use [ThreeLevels](ThreeLevels.md) from $2^{18}$ and [ShortPeriodBand](ShortPeriodBand.md) through period ten, including the zero label. Assume below
$$
          2^{16}\le b<2^{18},\qquad
          m_0=m/\gcd(x+e,m),\quad
          \ell=\operatorname{ord}_{m_0}(2)>10 .
$$
Use the negative stable lift of the label. As before, the normalized phases are $\alpha_i=\{a2^i/m_0\}$ for a unit $a$ modulo $m_0$. Write $D=b-1$, $P=b/\ell$ and $\lambda=\min_z\operatorname{avg}_i\{z-\alpha_i\}$.

[DirectionalGrid](../comparison/DirectionalGrid.md) gives the exhaustive split. Its modulus is $m_0$. Most cases use one of the comparison bounds of Sections 1–3 below. An additional 96 phase lists up to reflection use exact integrals in Section 4. For the last 743 radix-orbit pairs up to reflection we apply Section 5. The same computation generates the inputs for both remaining tests.

## 1. More progress at the first level

Use [DigitProfile](../comparison/DigitProfile.md) with $f=f_{\rm u}$ or $f=f_0$ as in [PathBounds](../comparison/PathBounds.md). Let $p_1,q_1,d_1$ denote the two sign endpoints of $Rf$ and the first width. Write $d=\sup|f-f_{\rm u}|$.

**First gain.** At cost $p_1-r$ and initial height $x\in[0,1)$ put $z=r+x>0$. When $d\le.10$, a whole first-level period gives a gain of at least
$$
                c z,\qquad c=\frac{1-2d}{.5+p_1+d},                \tag{1}
$$
unless the next integer is reached. Indeed set $\phi=1/(1-f)$ where finite, with the infinite convention of [RotationIteration](../comparison/RotationIteration.md). In a free strip the argument starts at $p_1-z$. If $z\ge .5+p_1+d$ the lower affine bound makes the argument nonincreasing from its start by comparison with the linear equation. Otherwise a traversal ending at $1+p_1-(1+c)z$ takes at least one time unit, since
$$
 \begin{split}
 \int_{p_1-z}^{p_1}\phi
  &\ge -\log\left(1-\frac z{.5+p_1+d}\right),\\
 \int_{1+p_1-(1+c)z}^{1+p_1}\phi
  &\le -\log\left(1-\frac{(1+c)z}{1.5+p_1-d}\right).
 \end{split}
$$
The logarithms coincide and $\int_{p_1}^{1+p_1}\phi=1$. This is the inverse-time comparison of [VelocityBounds](../comparison/VelocityBounds.md). It gives (1) by subtracting the final argument from its value at zero gain. Infinite integrals can only delay the traversal, with the right limit sufficient at the starting argument.

When $d\le.10$ we also have $p_1<.15$. In fact the identity $\int_{p_1}^{1+p_1} f=-p_1$ gives
$$
                p_1=\int_{p_1}^{1+p_1}\frac{f^2}{1-f}.
$$
If $p_1\ge.15$ use the positive part through $1/2$ and the negative part thereafter. Both fields have the indicated weak signs on this interval. The first integral is at most $\int_0^{.45}v^2/(1-v)\,dv$ and the second at most $\int_0^{.6+1/6}v^2/(1+v)\,dv$, using $p_1\le1/6$. Their sum is below $.15$.

Let $2^h=B\le b<2B$, $h=16,17$. The following table gives the initial lower gains, the reductions in units $1/B$, and the data for the coupled width estimate. Use a row only under its stated bound, retaining the same field on both sides.
$$
\begin{array}{c|c|rr|rr|rr}
  &\text{gain}&\multicolumn{2}{c|}{h=16}&\multicolumn{2}{c|}{h=17}\\
  f& & Br_2&Br_3&Br_2&Br_3&\nu&D_1\\\hline
 f_{\rm u}&1.7z&23&121&24&132&13&.124\\
 d\le.04&1.3z&25&136&26&147&12&.154\\
 d\le.10&z&27&151&28&167&11&.181\\
 \text{arbitrary } f_0&z/(2+z)&58&240&59&260&8&.181
\end{array}                                                        \tag{2}
$$
For the first two rows use $p_1<.082+d$ from [LayeredProfile](../comparison/LayeredProfile.md). The last row uses [AlignedEntrance, Section 2](AlignedEntrance.md). Apply the one-hit tests of ThreeLevels with eight subdivisions down to depth $h-3$ in the first three rows and 32 down to depth $h-5$ in the last. The times at radii $r_i-2/D$ are below $.01$ in the next units. The inequalities $r_2+2r_3+52/b<1/48$ and $1/16+r_2+2r_3+52/b<.11$ ensure existence of the returns and launch by the same argument as in ThreeLevels.

## 2. Keeping the two charges separate

With $a_3,Q_3,w_3$ as in ThreeLevels, Section 3, the same inverse-time tests, evaluated with the new lower base, give
$$
 w_3\le52/b+t,\qquad Q_3\ge q_1-r_2-r_3-52/b+\nu t,\qquad
               0\le t\le d_1/(\nu+1)\le D_1/(\nu+1).               \tag{3}
$$
In particular the cell test for descending speed $1/3$ at the second step uses $G^3(1)>d_1$ with the time correction $45/b$ in each iteration. For an arbitrary original mean one may improve the last row to $\nu=11$ if the actual $d_1\le.14$. Indeed the third corrected iterate of the three-cell bound of [InverseSeams, Section 3](../comparison/InverseSeams.md) then suffices. This improvement uses the same first-step half-speed bound.

In the two inequalities of PathBounds, (1), use separate $s_\pm,r_\pm,U_\pm$ for the upper and lower bound, respectively. Put
$$
 \omega_\pm=s_\pm+2r_\pm+U_\pm,\qquad
          \eta_\pm=\omega_\pm+60/b,\qquad
          \bar\eta=(\eta_++\eta_-)/2 .
$$
Here $r_\pm,U_\pm\le.004$, $\omega_\pm\le.025$. Each comparison uses its own time shift $\rho_\pm=r_\pm+12/b$ and height error $g_\pm=U_\pm+\rho_\pm+22/b$ in the lower units of PathBounds. The proof of Section 3 there is unchanged. In particular $s_\pm\le.025$ still gives the integrand bound eleven, and $\eta_\pm\ge s_\pm+\gamma(g_\pm+\rho_\pm+12/b)$ with $\gamma=1+1/b+1/b^2$.

For the uniform and empirical path tests take argument speed bounds $3.60$ and $3.80$ respectively. For the latter use $\gamma(3.5+p_1+d)$ as in ThreeLevels. For a full-period test with $p\le P$ use
$$
 \omega_+=\omega_-=
       \begin{cases}
        2.16/p&d\le.10,\ p\ge135,\\
        2.36/p&\text{otherwise},\ p\ge230 .
       \end{cases}
$$
The two speed bounds for these rows are $3.80,4.20$. In the centered-shift estimate of PathBounds use $s>H/(2P)$ and $U=1/(4P)+H/(4P^2)$. For instance $2.15+.95/135<2.16$. The numerical use in the second row is illustrated by $2.35+1.05/230<2.36$.

Retain the height $b^4$ and clock $b^3$ of ThreeLevels. Take
$$
 d_-=\lfloor b(a_3-w_3-r_3-\eta_-)-20\rfloor,\qquad
 d_+=\lceil b(a_3+\eta_+)+8\rceil,\qquad C=1-d_- .                  \tag{4}
$$
The signed line uses $K=bw_3+10$. We have $K/b<.022$, and the line followed by the launch fits the lower separation including the $4/D$ moving cost error. Use the reserve $.06/R$ instead of $.05/R$ in (1) of ThreeLevels, with $R=b^2$. The same proof works since $.94-.11-.06b/D>.75$, every constant binary run is shorter than 18, and $.06\cdot36<3$. In particular $g_-+11\rho_-<.06$. The recovery time $8b$ fits $10b^2$ and $405b<b^3/4$. All the arguments for common early exit and $2-d_+\le c_i\le C$ in Section 4 there therefore apply. The size bound $d_++10<.18b$ uses $p_1<.15$ under the first three rows and $p_1\le1/6$ in the last full-period row.

The reason to use two charges is that the fast estimate in Section 2 of PathBounds needs only the **upper** path inequality. With $E_0\le U_++36/b$ we have $U_+/D+E_0/(1-E_0)<.0047$, hence
$$
                     g_*/b>\lambda_f-\omega_+-.0047                 \tag{5}
$$
where $\lambda_f=1/2$ or $\lambda$ according to the field. In (4) the lower bound for $g_*-C$ uses $\omega_-$ once. Thus (5) and (4) together charge just the **sum** of the two errors. Reflection interchanges the two estimates and preserves this sum.

## 3. The entrance test

Take [CompactEntrance](CompactEntrance.md) with $N=\min(49,G_0)$, where $G_0$ is the number of rotation orbits. As there let $c=\min_i c_i$. The remaining size bounds follow from Section 2 and $g_i\le\lceil b/2\rceil+8$. Use $z$ for the common ceiling on $(\omega_++\omega_-)/2$ in (1)–(2) of DirectionalGrid. Use the upper bound on $\bar\eta$ in each row. For a lower bound on $(g_*-C)/b$ and an upper bound on $(C-c+N+3)/b$ take, respectively,
$$
 \begin{split}
 G(t)&=L(t)+\nu t-r_2-2r_3-\bar\eta-85/b_-,\\
 W(t)&=t+r_3+2\bar\eta+\min(49/b_-,1/p)+85/b_- .
 \end{split}                                                       \tag{6}
$$
Here $b_-$ is the lower endpoint of a radix interval. For tests using (5), take $p=1$. Indeed the integer roundings and (3) cost at most $(52+20+2)/b$ and $(52+20+8+4)/b$ in the respective bounds. Use $N\le\ell$ in the second.

* In the uniform case take $L(t)=.5-z-.0047-.042$ since $q_1>.958$.
* For the empirical path comparison take $L(t)=.5-d-z-.0047-\min(.042+d,1/16)$. Here $\lambda\ge.5-d$ and $q_1$ is bounded by the corresponding translate of the uniform sign endpoint and by [SignedEntrance, Section 3](SignedEntrance.md).
* For the full-period rows of DirectionalGrid, (3), take $L(t)=7/16-d-.8/p-64/b_-$ as in [CoupledRange, (2)](CoupledRange.md). Where $p\ge448$ and $7/16-d<.181$ take its maximum with $9t-2.42/p-40/b_-$. This uses [CyclicPrefix, (2)](../comparison/CyclicPrefix.md) and $9t\le d_1$ on those rows.

Split each dyadic radix interval into 16 equal parts $[b_-,b_+)$. On each affine piece of $G$ and $0\le t\le D_1/(\nu+1)$ take a row of CompactEntrance, set $V(t)=\max(W(t),\sigma q/b_-)$, and check
$$
                 \frac{\sigma}{V(t)}\ge15,\qquad
           \sigma G(t)>V(t)\log(1+b_+V(t)/\sigma).                  \tag{7}
$$
The endpoint test of ThreeLevels, Section 5, applies by convexity, allowing subdivision and a separate row on each closed subinterval. It gives (1) of CompactEntrance with $\lambda_0=\sigma/(bV(t))$. Rounding the logarithm argument up to an integer, the smallest tested logarithmic difference after division by $V(t)$ exceeds $.0013$.

## 4. Exact calculations on 96 short lists

The remaining integral tests use triples $(m_0,a,\ell)$. Use both $a$ and $m_0-a$ and each $b\equiv1\bmod m_0$ in the specified radix range. Sort the phases as $x_1<\cdots<x_\ell$ and put $\bar x=\operatorname{avg}x_i$. Then
$$
          \lambda=\min_j(x_j+1-j/\ell)-\bar x.
$$
On the cells cut out by $1-x_j$ in $[0,1]$, $\phi$ has successive values $1/(1-\bar x+i/\ell)$ starting at $i=0$. To find $p_1$ solve $\int_{p_1}^{1+p_1}\phi=1$ by linear interpolation, since the derivative of this integral on a cell of value $v$ is $-v^2/(1+v)$. Then use
$$
      d_1=\int_{p_1}^{1/2}(\phi-1),\qquad q_1=1+p_1-d_1 .
$$
The [checker](verify_light_launch.py) evaluates these integrals exactly. Use the actual $d_1$ for the seed in (6), and $\nu=11$ for $d_1\le.14$, otherwise $\nu=8$. Take the reductions of the last row of (2) except for the extra gain below.

For $\ell>100$ the lists satisfy $p_1\le.09$, $d_1\le.14$ and $d<.15$ by testing both limits at the jump points. Thus $3.80$ still covers the speed. Use $\bar\eta=(2.16\ell+60)/b$ and $L(t)=\lambda-(.8\ell+64)/b+q_1-1$.

For $\ell\le100$ use $\bar\eta=(2.36\ell+60)/b$ and $L(t)=g_0+q_1-1$. Take the best applicable lower bound $g_0$ from [LatticeJump, (2)](../comparison/LatticeJump.md) with exponent $3/4,4/5$ or 1. For (1) there check the four possible shifts $-1,0,1,2$ with positive logarithm argument, using an upper logarithm and rounding the resulting minimum down in units $10^{-8}$ before the cap at $1/2$.

**Extra gain.** On the cycle containing $-1$ modulo 65535 use $\min(z,1/2)$ at the first level and the reductions of the third row of (2). To justify this one improvement the checker proves
$$
                 \int_{p_1-z}^{1+p_1-2z}\phi\ge1
                               \qquad (0\le z\le1/2).
$$
All the integrands on the required range are finite. The left side is piecewise affine with breakpoints where one of its two endpoints crosses a jump of $\phi$. Its rational values at these breakpoints and the two ends suffice. This gives gain at least $z$ through $1/2$ by the free-strip argument of Section 1. At larger $z$ use monotonicity in the reduction at a fixed starting height, or the same inverse-time comparison started farther to the left. More explicitly, for a prescribed gain $1/2$ the time integral has fixed interval length $1/2$ and $\phi$ is nonincreasing.

Test (7) with $b_-=b_+=b$ and $N\le\min(49,\ell)$. These 1,566 tests, counting both orientations even when they agree, have logarithmic difference greater than $.0029$.

## 5. Integer comparison and conclusion

For the remaining 743 pairs of radix and representative, use the same [two word comparisons](RowBarriers.md) as in [WordEntrance](WordEntrance.md). The quadratic moment of the phases and the fee for the two directions give the integer parameters by [DirectionalGrid, Section 3](../comparison/DirectionalGrid.md). Its [word checker](phase_moment.c) gives a common early exit at $C=1-d_-$ and $2-d_+\le c_i\le C$. The same calculation verifies the fast coefficient and weight test. CompactEntrance proves the meeting on the whole label.

Together with the exhaustive split in DirectionalGrid and the two earlier results at the start this proves the theorem. $\square$

**Reproduction.** In the directory of each linked script use Python with assertions enabled. Run the first command in the rivers directory and the second in the comparison directory. The second generates all the remaining cases, checks the scalar estimates and exact integrals of this note, and runs the two word comparisons.

```text
python -B verify_compact_entrance.py --grid --jobs 15
python -B verify_shorter_scan.py --grid --jobs 15
```

The calculations use the word, clock and weight inequalities. The passage to every permitted start and unbounded iteration counts is in the hand arguments. The earlier ranges use the checks in their respective proofs.
