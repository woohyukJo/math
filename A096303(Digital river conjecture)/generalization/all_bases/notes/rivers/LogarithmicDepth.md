# One depth rule for all integer bases from $2^{32}$

**Status.** Hand proof candidate. No list of bases, phases, Fourier bands or depth parameters is required. The proof uses elementary inequalities, a mean-square estimate and the common entrance argument. It is not a Lean formalization.

**Theorem.** For every integer $b\ge 2^{32}$ let $m$ be the odd part of $b-1$ and $T_e(x)=x+s_b(x)+e$, where $e\ge0$ is any fixed integer. For nonnegative integers $x,y$ with $x+e,y+e>0$,
$$
   (\exists i,j\ge0)\ T_e^i(x)=T_e^j(y)
    \quad\Longleftrightarrow\quad
   (\exists k\ge0)\ x+e\equiv 2^k(y+e)\pmod m .
$$

Necessity follows by reduction modulo $m$ and invertibility of two. For sufficiency use [AlignedZero](../../../zero_cycle/notes/AlignedZero.md) on the zero cycle. For a nonzero cycle take the stable lift of its negative. Use the notation of [ProfileEntrance](ProfileEntrance.md) and [PrimitiveAverage](../comparison/PrimitiveAverage.md), with the reduced denominator of the phases in the latter note. Set
$$
       L=1+\log_2 b,\qquad
       J=\min\{j\ge4:36\cdot3^{j-4}\ge .8L-3\},\qquad
       A=36\cdot3^{J-4}.
$$
The integer $J$ counts the fractional parts retained in a continuous trajectory. At each added level a large final width forces a compensating increase in the endpoint. The factor $A$ measures that compensation. Thus $J=O(\log\log b)$ suffices, even when $b$ has no upper bound.

## 1. Two estimates at the same depth

Let $\ell$ be the length of the phase cycle and $P=b/\ell$. For the chosen field $f$, write $p_1,q_1$ for the sign endpoints of its first rotation, $d_1=1+p_1-q_1$ and $\lambda_f=1-\sup_z(f(z)+z)$. We will have
$$
 \begin{aligned}
 0<p_1&\le1/6,\quad q_1>15/16,\quad d_1\le .181,\\
 \Gamma&=\lambda_f+q_1-1\ge 1/(2L),\qquad
          \omega=s+2r+U,\qquad r=0 .                               \tag{1}
 \end{aligned}
$$
Here $s,r,U$ are the parameters of the two path estimates for the transfer. Both fields have $f(z)+z$ of mean $1/2$ and values in $[0,1]$ including the one-sided limits.

For numerical estimates use $z=L/33\ge1$. We have
$$
        J\le4+3\log z\le4z,\qquad
        \mathcal E=\frac{10L^{J-1}}b\le .000084\, z^{-3}.            \tag{2}
$$
Indeed the first increase requires $L>48.75$ and the lower endpoints of later increases have successive ratios above two. Substituting the smooth upper bound for $J$, the logarithmic derivative in $L$ of $L^{J+2}$ is at most $(3\log L+6+3\log z)/L$, decreasing from less than $.51$. The denominator grows at rate $\log 2$.

Put $P_*=244 z^3$. For the affine field $f_{\rm u}(x)=1/2-x$ the first endpoints are
$$
      p=\frac{1}{\exp(1)-1}-\frac12,\qquad q=\tfrac12+\log(1.5+p),
      \quad .0819<p<.082,\quad .9586<q<.959 .
$$
By comparison at translated costs in [RotationIteration](../comparison/RotationIteration.md), both sign endpoints for any field at distance $\delta$ from $f_{\rm u}$ differ from these by at most $\delta$.

### Longer periods

For $P<P_*$ use [OneMeshAverage](../comparison/OneMeshAverage.md) with
$$
  H=J+.61,\qquad T=(b/2^{32})^{1/4}/\sqrt z,\qquad
           n=\lfloor T(110-14P/P_*)\rfloor
$$
as the mesh size. Here $T\ge z^2$. To check its (1), set $x=P/P_*$, $y=110-14x$. We have $H\le4.61z$ and $P n/\sqrt b\le244xy/65536$ since $z^{5/2}\le (b/2^{32})^{1/4}$. In particular $2.125 Pn/\sqrt b<1$. Also
$$
       .792 H n^2/\sqrt{3b}+.567 Pn/\sqrt b
          \le \frac{.792\cdot4.61\,y^2/\sqrt3+.567\cdot244xy}{65536}
                <\tfrac12 .
$$
The right side increases up to $x=1$, where it is below $.4991$.

Take the field of (2) in that note. Since $1.125+\log n\le5.826z$ and $2+\log b\le24.19z$, it satisfies
$$
 \begin{gathered}
   \|f-f_{\rm u}\|_\infty<.007,\quad \Gamma>.4446,\qquad
    p_1<.091,\quad d_1<.142,\\
   s=1/n,\qquad U\le (.00044+.00089/P)/T,\qquad
       \omega\le .01098/z^2.                                       \tag{3}
 \end{gathered}
$$
For the first bound use $5.826\cdot244/(\pi\,65536)<.007$ and $z^4\le(b/2^{32})^{1/2}$. For the fixed cost use $2\cdot24.19\cdot5.826/(\pi^2\,65536)<.00044$ and $.792\cdot4.61\cdot110/(4\sqrt3\,65536)<.00089$. The powers of $z$ are absorbed since $T^2z=\sqrt b/65536$. Finally $T\omega$ is bounded by $1/(109-14P/P_*)+.00044+.00089/P$, convex in $P$ with both endpoint values below $.01098$.

### Shorter periods

For $P\ge P_*$ take $f=f_0$. By [EightRotations, Section 1](../comparison/EightRotations.md), [SignedEntrance, (4)](SignedEntrance.md) and [BinaryWidth, (1)](../comparison/BinaryWidth.md), the endpoint bounds hold. Indeed $1-q_1\le H_0/(1+2H_0)$ for $H_0=\tfrac12\operatorname{avg}\|\alpha_i\|$. Put
$$
 c_0=.09L/\sqrt b,\qquad
 P_1=(7/16-1/(2L))/c_0,\qquad \delta=\|f_0-f_{\rm u}\|_\infty .
$$
Then $c_0P_*\le.01106$, $P_1>P_*$ and
$$
         \Gamma\ge\max(1/(2L),\,7/16-c_0P).
$$
For the second bound only $P\le P_1$ matters. Use the first estimate in [PrimitiveAverage, (3)](../comparison/PrimitiveAverage.md) with radius $P/(\pi\sqrt b)<1/16$. Paying that radius to remove the convolution gives
$$
        \delta\le \frac{P}{\pi\sqrt b}(2+\log(\pi\sqrt b/P))
                      \le c_0 P\qquad(P_*\le P\le P_1).
$$
The last inequality holds at $L=33$, $P=244$, and follows thereafter by $\log b=(L-1)\log 2$.

Take $H=\min(J+1.2,J+.583+2\delta)$. Use symmetric shifts over a full period as in [PathBounds, Section 1](../comparison/PathBounds.md). The proof by translation gives
$$
    s=(H+.001)/(2P),\qquad U=1/(4P)+H/(4P^2),\qquad
                      2\omega\le(H+.512)/P.                         \tag{3a}
$$
Here $H/P\le5.2/244$. In particular $\omega<.012/z^2$ and $U<.0011/z^2$.

In both estimates $g+V\rho<.05$ in (2) of ProfileEntrance, since $r=0$, $U\le .00133$ and $(2V^2+4V+1)/b<10^{-6}$. We will establish the remaining assumptions of that note.

## 2. Producing the successive returns

Use [DigitProfile, Sections 1–3](../comparison/DigitProfile.md) with $a_1=p_1$, $w_1=d_1$, $Q_1=q_1$. At level $j$ the cost, rounded maximum and upper endpoint are $a_j,w_j,Q_j=1+a_j-w_j$. Its unwrapped return $Y_j$ starts and ends at zero. The arguments apply to both fields above. They use the two one-sided limits of a nonincreasing field and its unit translation, with $f\ge0$ below $p_1$. The first return is the inverse-time path of RotationIteration. We justify the required lower margins inductively in Section 3.

Use integer counts
$$
    u_1=1,\quad n_1=\lfloor3L\rfloor,\qquad
    u_{j+1}=u_j+n_j+1,\quad n_{j+1}=\lfloor L n_j\rfloor .
$$
Take the reduction $r_{j+1}=u_{j+1}/b$ to construct the next return and $\tau=u_J/b$ for the last launch. We claim that $n_j$ whole periods suffice to reach the next integer from an integer at cost $a_j-u_j/b$ for $j<J$. All the counts used satisfy $n_j\le3L^j<b/10$ by (2).

At the first level, from height $x$ within a strip, the gain is at least $v/(2+v)$ with $v=x+1/b$ unless the top is reached. This is [AlignedEntrance, Section 2](AlignedEntrance.md), using $f(s+1)=f(s)-1$ and $f(s)\ge0$ for $s<p_1$. Until $v\ge1$ it grows by a factor at least $4/3$. At most $\lceil\log_{4/3} b\rceil+1\le n_1$ periods suffice.

For the induction, (5) of DigitProfile applies with $s=u_j/b$ since $n_j+u_j<u_{j+1}$. After that return has been constructed, write $m'$ for the integer part of the starting height in units $1/b$ within a strip of level $j+1$. Use (6) there with
$$
          q'=\min\left(1+\lfloor m'/n_j\rfloor,
                                  \lfloor(b-1)/n_j\rfloor\right).
$$
Indeed $q'n_j<b$ and $q'n_j+u_j<u_{j+1}+m'$. The gain in $m'$ is at least $q'$ or the integer is reached. Before the second bound intervenes, after the first step the growth factor is at least $1+1/n_j$. Once the second bound is strictly smaller, fewer than $n_j+1$ units remain and the gain is at least $b/(2n_j)$. Thus at most
$$
                  3+(n_j+1)\log b+2n_j^2/b<n_{j+1}
$$
periods are needed, using $\log(1+1/n_j)\ge1/(n_j+1)$. This proves the count. In particular $u_j\le4L^{j-1}$ for $j\ge2$, and the last one-hit test has time $n_{J-1}/b<.01$.

## 3. A width pays for itself in the endpoint

Put $\varepsilon=(2J+20)/b$ and $y_j=1+a_{j+1}-Q_j$. We claim that
$$
 \begin{aligned}
       -r_{j+1}&\le y_j\le w_j,\qquad Q_{j+1}-Q_j=y_j-w_{j+1},\\
       w_{j+1}&\le(y_j)_+/k_j+\varepsilon,\qquad
                 k_3=4,\quad k_j=3\ \ (j\ne3).
 \end{aligned}                                                       \tag{4}
$$
The first line follows from the return construction. For the second line, by (10) of DigitProfile it suffices to bound the negative velocity $M_j(s)$ at cost $Q_j+s$ by $1/(k_j-1)$ through $0<s\le w_j$. The time loss of [RoundedDescent](../comparison/RoundedDescent.md) plus $1/b$ for rounding fits $\varepsilon$ with up to three cells since the increasing argument speed is at most $J+4$ whenever its value is at most one. This follows from $Q_j\le7/6$ and $f(z)\ge-z$. These estimates work at every level.

For the first level use [InverseSeams, (2)](../comparison/InverseSeams.md),
$$
 M_1(s)\le 1/2\quad (s\le\max(d_1,.125)),\qquad
 M_1(s)\le 1\quad (s\le.55).
$$
For the smooth field the same estimate follows directly. Use the inverse-time argument of Sections 1–2 of that note. Its identities hold since $f(p_1)<1$, $f(z+1)=f(z)-1$, and $\int_0^1 f=0$. In the notation there $f(p_1)<.44$, $K=d_1/(2-f(p_1))<.092$, $\Psi(1)\ge 1/(2+p_1)>.478$. For $s\le\max(d_1,.125)$ we have $2s+K\le .376<.478-.142/2\le\Psi(1+s-d_1)$. For $s=.55$ use $\Psi(1+s-d_1)\ge.478+(.55-.142)/4>.55$. Thus (1) of InverseSeams gives both bounds.

At every level $M_j(s)\le7/6+s\le13/6$ for $s\le1$ by the exponential comparison in (3) of DigitProfile, which uses only $f(z)\ge-z$. In the update (11) there, write $F(z)=(G_j(z)-\varepsilon)_+$ with $G_j$ the integral of $1/(1+M_j)$ using the stated step bounds. If $F^n(1)>w_j+s$, then $M_{j+1}(s)\le1/n$. For this use the estimate at a parameter at least $Q_{j+1}+s$ since $Q_{j+1}\le Q_j+w_j$.

Use the three respective bounds $1/2,1,13/6$ on successive cells ending at $.125,.55,1$. This gives $F(1)>.437$ and $F^2(1)>.239$. We have $w_2\le .181/3+\varepsilon<.061$. To obtain the half-speed bound through this actual width, use $F^2(1)>w_1$ directly. Indeed at $Q_2+w_2=1+a_2\le Q_1+w_1$ the proof of (11) applies at parameter $Q_1+w_1+\delta$ for arbitrarily small $\delta>0$. This proves $M_2\le1/2$ through $w_2$.

The next update can use just the three bounds $1/2,1,13/6$ through $.05,.25,1$ respectively by $F^2(1)>.238$ and $F(1)>.436$. With those endpoints the third iterate exceeds $.09>w_2$. Apply the same endpoint observation to obtain $M_3\le1/3$ through $w_3$. For all later updates the single bound $13/6$ gives $F^2(1)>.099$ while $w_3<.021$ and the widths remain below $.021$ by (4). This proves (4) inductively.

To check the margins throughout, each loss $Q_j-Q_{j+1}$ is at most $r_{j+1}+\varepsilon$. By (2),
$$
 \sum_{j=2}^J r_j+\tau+J\varepsilon
          < 9L^{J-1}/b<1/(2L)\le\Gamma .
$$
This holds with all terms nonnegative, so every partial construction has its required margin $a_j-w_j-r_{j+1}>-\lambda_f$, and the final launch has $a_J-w_J-\tau>-\lambda_f$. All these costs exceed $-.11$ by $q_1>15/16$.

Set $t=(w_J-2\varepsilon)_+$. We have proved more precisely that
$$
 \begin{aligned}
       0\le t&\le .181/A,\qquad w_J\le t+2\varepsilon,\\
       Q_J&\ge q_1-\sum_{j=2}^J r_j-J\varepsilon+(A-1)t .           \tag{5}
 \end{aligned}
$$
For $t=0$ the individual loss estimates suffice. Otherwise if $w_{j+1}\ge v+2\varepsilon$ with $v>0$, (4) gives $y_j\ge k_j(v+\varepsilon)$, $w_j\ge k_jv+2\varepsilon$ and $y_j-w_{j+1}\ge(k_j-1)v$. Reading backwards multiplies $t$ successively by the $k_j$, whose product is $A$. The contributions to the endpoint telescope.

## 4. Launch and transfer

Take $a=a_J$, $w=w_J$, $Y=Y_J$, and the unwrapped launch $Z$ at cost $a-\tau$. The last one-hit test and (7) of DigitProfile give
$$
           Z(t')\ge 1/b+Y(t'-n_{J-1}/b)
                       \quad(n_{J-1}/b\le t'\le1).
$$
This comparison is valid until the upper integer since the unwrapped solution lies below the line $t'$ for $t'<1$. Both fields satisfy $f_-(z)\le-1/(2L)$ at $z>3/4$. For the smooth field this follows from the affine bound, and for $f_0$ from the frequency of $01$ as in [OneCrossing, Section 1](OneCrossing.md). Each run in the binary word has length below $L$.

In fact $Y(u)>.05/R$ for $.94\le u\le1-L/R$. If $0<Y(u)\le.05/R$, the spatial sum is at most $.05 b/D$, whereas the clock sum is at least $u$. The argument exceeds $3/4$ since $a>-.11$. Thus a small height would fall to zero in at most $.1L/R$. It could never become positive again there. The terminal open time cell has strictly negative upper velocity at zero near the endpoint, since the clock sum tends to $J$ and the left spatial sum at zero is $J-1$. This contradicts nonnegativity of the return. Now $L/R<1/b\le n_{J-1}/b<.01$ proves the required strict bound on $Z$ for $.96\le t'\le1$.

For $Y,Z$ the underlying cost is between $-.11$ and $p_1$. The arguments differ from that cost by at most $J$. For the smooth field the affine error $.007$ and $p_1<.091$ give $\gamma|1-Y'|,\gamma|1-Z'|\le J+.61$. For the empirical field use $-x\le f(x)\le1-x$ for the bound $J+1.2$. The affine error $\delta$ and $p_1\le .082+\delta$ give the other bound $J+.583+2\delta$. Also $f_-(a-\tau)\ge0$ since $a\le p_1$. All assumptions of ProfileEntrance now hold. In (4) there, $\beta\le2.02\omega+(3L+30)/b<.025/z^2$. On the empirical field $\lambda_f\ge1/L-2^{1-\lceil\log_2 D\rceil}$ by BinaryWidth, and on the smooth field $\lambda_f>.49$. Thus $\lambda_f>\beta$ in both cases.

## 5. One scalar weight

Let $c=\min_i c_i$ and $g_*=\min_i g_i$. By [CircularReturns, (2)](CircularReturns.md) the necessary string length can be taken with $N\le3L^2$. Use $C,d_\pm$ of ProfileEntrance. Since $r=0$ and $U\le.00133$, its (4) gives $\beta\le\omega+1.02U+(3L+30)/b$. Thus
$$
 \begin{aligned}
 W&=2\omega+\mathcal E,\qquad
       (C-c+N+3)/b\le W+t,\\
 (g_*-C)/b&\ge\Gamma-W-1.02U+(A-1)t.                               \tag{6}
 \end{aligned}
$$
Indeed $b(\sum r_j+\tau)\le4L^{J-1}(1+L/(L-1))$. The remaining errors including $J\varepsilon$, both roundings, $18V/b$, $(3L+30)/b$ and $(N+3)/b$ total at most $20L^2/b$. They fit $\mathcal E$ in (2). We have $C\le\lceil b/3\rceil$ and $d_+/b<.179$ by (1)–(4). The bound $g_i\le\lceil b/2\rceil+8$ of [FastLines](../comparison/FastLines.md) gives the size hypotheses $c+D-1\ge\lceil b/2\rceil+8$ and $g_i-c<.68b$.

Put
$$
       \sigma=.94+1/L,\qquad
       n_0=b\max\{.6/L^2,W/\sigma\},\qquad n=n_0+bt/\sigma .
$$
We will use [AutomaticWeight](AutomaticWeight.md) with weight $\exp(-1/n)$.

### The width fraction

Here $W\le .022044/z^2$. This is immediate in (3). In (3a) use
$$
                2\omega\le(J+1.095)/P+2c_0
                            <.021/z^2 .                             \tag{7}
$$
For $P>P_1$ the cap $J+1.2$ on $H$ is at most $J+.583+2c_0P$, so (7) remains valid. The numerical bound uses $J\le4z$, $P\ge244z^3$ and $c_0z^2\le .09\cdot33/65536$. Consequently
$$
      2^{21}\le n,\quad n_0/b<.0228,\quad n/b<.0283,\qquad
                      (N+3)/n<.002 .
$$
Use the increase of $z^2\sigma$ and $t\le.181/36$ for the two upper bounds.

In (1)–(4) of AutomaticWeight choose
$$
             q=2^{21},\qquad j=2^{13},\qquad a'=.70L
$$
where $a'$ is its auxiliary scalar $a$. Then $\log(1+n)+1+1/a'<a'$ and $(b/n)a'/(a'+1)>\log q+4>13$. In its (3) and (4) replace $(N_0+3)/q$ by $(N+3)/n$. This retains the exact initial weight $1/n$ in bounding $\lambda(N+3)$ in the last step of Section 2 there. All the other uses of $q\le n$ are unchanged.

Here are elementary checks of the fraction. The harmonic sum satisfies
$$
                  \log j+.54<H_j<\log j+.579 .
$$
Use the sum through 16 followed by the integral from 17 to $j+1$ for the lower bound, and the sum through eight followed by the integral from $8.5$ to $j+.5$ for the upper bound, using convexity. With $.6931<\log 2<.6932$ the two lines in (2) of AutomaticWeight are bounded below by
$$
                 E_0(\mu)\ge .941+.028\mu,\qquad
                 E_1(\mu)\ge .814+.264\mu .
$$
The first two fractions in its (3) exceed $\sigma$. For the last one use the first lower line through $\mu=.55$ and the second thereafter. For either chosen line $E$ it suffices to check
$$
       .70L(E-.94)-.70>\sigma(\mu+.002-E).
$$
Check the endpoints of each interval by linearity. Use $L\ge33$ on the left and $.94\le\sigma<.971$ on the right, choosing the bound according to the sign. The smallest difference exceeds $.014$. Thus $C-c+N+3\le n\sigma$ suffices for the width condition, and this holds by (6).

### The speed inequality

It remains to prove $n\log(1+n)\le g_*-C$. The increase from $n_0$ costs at most $(bt/\sigma)(.694L-3.2)$ by $n/b<.0283$. This fits $(A-1)bt$ since $A\ge .8L-3$. At $n_0$ use $\log(1+n_0)\le .694L-4.46$. If $n_0=.6b/L^2$ then $W\le.6/L^2$, $U\le W/2$, and
$$
      n_0\log(1+n_0)/b+W+1.02U
                     <.417/L+.906/L^2<1/(2L).
$$

For the other term set $Q=(.694L-4.46)/\sigma\le19.02 z^{3/2}$. This follows at $z=1$ and the logarithmic derivative with respect to $\log z$ is below $1.3$. It suffices that
$$
                        (Q+1)W+1.02U<\Gamma.                         \tag{8}
$$
For longer periods the left side is at most $20.02\cdot.022044+1.02\cdot.00133<.443$, so (3) suffices. For shorter periods use (7) and $1.02U<.266/P$. The left side is at most
$$
       20.02 z^{3/2}\left(\frac{J+1.095}{P}+2c_0+\mathcal E\right)
                       +\frac{.266}{P}.
$$
This decreases in $P$. Through $P_1$ compare it to $7/16-c_0P$ at the two endpoints, which suffices by convexity. At $P_*$ it is at most
$$
       \frac{20.02(5.095+2\cdot .01106)+.266}{244}
                     +20.02\cdot.000084<.423<7/16-.01106.
$$
At $P_1$ it is at most
$$
             \left(\frac{20.02\cdot5.97+.266}{9319}
                        +20.02\cdot.000084\right)/z<1/(2L).
$$
Indeed $J+1.095+2c_0P_1\le5.97z$, $P_1\ge9319z^{7/2}$ by its definition, and $\mathcal E\le.000084/z^3$. This endpoint also covers every $P>P_1$. Thus (8) holds, completing the speed inequality and the proof. $\square$
