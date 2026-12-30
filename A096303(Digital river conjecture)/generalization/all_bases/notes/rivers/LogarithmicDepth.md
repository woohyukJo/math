# One depth rule for all integer bases from $2^{36}$

**Status.** Hand proof candidate. No list of bases, phases, Fourier bands or depth parameters is required. The proof uses elementary inequalities, a mean-square estimate and the common entrance argument. It is not a Lean formalization.

**Theorem.** For every integer $b\ge 2^{36}$ let $m$ be the odd part of $b-1$ and $T_e(x)=x+s_b(x)+e$, where $e\ge0$ is any fixed integer. For nonnegative integers $x,y$ with $x+e,y+e>0$,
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

Let $\ell$ be the length of the phase cycle and $P=b/\ell$. For the chosen field $f$, write $p_1,q_1$ for the sign endpoints of its first rotation, $d_1=1+p_1-q_1$ and $\lambda_f=1-\sup_z(f(z)+z)$. We will use
$$
 \begin{aligned}
 0<p_1&\le1/6,\quad q_1>15/16,\quad d_1\le .181,\\
 \Gamma&=\lambda_f+q_1-1,\qquad
 \frac1{2L}\le\Gamma\le 2/3,\qquad
              \omega=s+2r+U\le .60\,\Gamma/L .                     \tag{1}
 \end{aligned}
$$
The last quantity is the cost of the path estimates for the transfer. In both cases $f(z)+z$ has mean $1/2$ and values in $[0,1]$ including the one-sided limits.

For the numerical estimates below the depth satisfies
$$
        J\le4+4\log(L/37)\le4L/37,\qquad
        \frac{L^{J+1}}b\le \frac{37^5}{2^{36}}<.00101 .             \tag{2}
$$
Indeed the first increase requires $L>48.75$, and the lower endpoints of later increases have successive ratios above two. Substituting the smooth upper bound for $J$, the logarithmic derivative of the numerator in the second inequality is at most $(4\log L+5+4\log(L/37))/L$, decreasing from less than $.53$. The denominator grows at rate $\log 2$.

Put $P_*=2L(J+1.8)$ and $c_0=.14L/\sqrt b$. By (3) of PrimitiveAverage,
$$
  \|f_0-f_{\rm u}\|_\infty\le c_0P,\qquad c_0P_*<.009.                \tag{3}
$$
Indeed $(2+\log(\pi\sqrt b))/\pi\le.14L$ and $2(.14)L^2(J+1.8)/\sqrt b$ is bounded using (2) by its majorant at $L=37$, below $.0085$.

**Longer periods, $P<P_*$.** Take
$$
       H=J+.62,\qquad
       h=.0032\sqrt{L/37}\,(2^{36}/b)^{1/4},\qquad f=f_h .
$$
This is the symmetric convolution in PrimitiveAverage. It has $\|f-f_{\rm u}\|_\infty<.009$ by (3). Both sign endpoints of $Rf$ differ by at most $.009$ from those of $Rf_{\rm u}$ by comparison at translated costs in [RotationIteration](../comparison/RotationIteration.md). For the affine field these are
$$
      p=\frac{1}{\exp(1)-1}-\frac12,\qquad q=\tfrac12+\log(1.5+p),
      \quad .0819<p<.082,\quad .9586<q<.959.
$$
Consequently $p_1<.091$, $d_1<.142$, $\lambda_f\ge .491$ and $\Gamma>.440$.

Use (2) of PrimitiveAverage. We have $s=h$, $r\le h/2$ by $H\le4.62L/37$. The endpoint term
$$
        \frac{2(2+\log b)(1+\log(1/h))}{\pi^2\sqrt b}
                    <.00017\,(37/L)
$$
follows by evaluating the majorant at $L=37$. In fact $2+\log b\le27L/37$ and $1+\log(1/h)\le6.75L/37$, and $L^3/\sqrt b$ decreases. As $Lh\le37\cdot .0032$,
$$
        L\omega\le (2+1/8)Lh+.00017\cdot37<.259<.60\Gamma .
$$

**Shorter periods, $P\ge P_*$.** Take $f=f_0$, $H=J+1.2$. By [EightRotations, Section 1](../comparison/EightRotations.md), [SignedEntrance, (4)](SignedEntrance.md) and [BinaryWidth, (1)](../comparison/BinaryWidth.md), the endpoint bounds hold and
$$
  \Gamma\ge\max(1/(2L),\,7/16-c_0P).
$$
Indeed $1-q_1\le H_0/(1+2H_0)$ for $H_0=\tfrac12\operatorname{avg}\|\alpha_i\|$, and the other estimate uses (3). Use symmetric shifts over a full period as in [PathBounds, Section 1](../comparison/PathBounds.md). Its proof by translation gives, at this value of $H$,
$$
          s=(H+.01)/(2P),\quad r=0,\quad
          U=1/(4P)+H/(4P^2),\qquad
          \omega\le (J+1.8)/(2P).
$$
To compare with $\Gamma$, the minimum of $P\max(1/(2L),7/16-c_0P)$ on $P\ge P_*$ is attained at $P_*$ or at the intersection of the two lines inside the maximum. This follows by concavity up to that intersection and increase thereafter. Thus
$$
 \frac{L\omega}{\Gamma}\le
 \max\left\{\frac{1}{4(7/16-.009)},
    \frac{L^2(J+1.8)c_0}{7/16-1/(2L)}\right\}<.60.
$$
For the second term use (2) and $L^4/\sqrt b$ decreasing, giving less than $.371$. This proves (1).

In both estimates $U<.00061$. Also $g+V\rho<.05$ in (2) of ProfileEntrance. Indeed $(J+6)r\le10\cdot .0016$ by (2) and the decrease of $Lh$, and $(2V^2+4V+1)/b<10^{-6}$. We will establish the remaining assumptions of that note.

## 2. Producing the successive returns

Use [DigitProfile, Sections 1–3](../comparison/DigitProfile.md) with $a_1=p_1$, $w_1=d_1$, $Q_1=q_1$. At level $j$ the cost, rounded maximum and upper endpoint are $a_j,w_j,Q_j=1+a_j-w_j$. Its unwrapped return $Y_j$ starts and ends at zero. The arguments apply to both fields above. They use the two one-sided limits of a nonincreasing field and its unit translation, with $f\ge0$ below $p_1$. The first return is the inverse-time path of RotationIteration. We justify the required lower margins inductively in Section 3.

Use integer counts
$$
    u_1=1,\quad n_1=\lfloor3L\rfloor,\qquad
    u_{j+1}=u_j+n_j+1,\quad n_{j+1}=\lfloor L n_j\rfloor .
$$
Take the reduction $r_{j+1}=u_{j+1}/b$ to construct the next return and $\tau=u_J/b$ for the last launch. We claim that $n_j$ whole periods suffice to reach the next integer from an integer at cost $a_j-u_j/b$ for $j<J$. All the counts used satisfy $n_j\le3L^j<b/10$ by (2).

At the first level, from height $x$ within a strip, the gain is at least $z/(2+z)$ with $z=x+1/b$ unless the top is reached. This is [AlignedEntrance, Section 2](AlignedEntrance.md), using $f(s+1)=f(s)-1$ and $f(s)\ge0$ for $s<p_1$. Until $z\ge1$ it grows by a factor at least $4/3$. At most $\lceil\log_{4/3} b\rceil+1\le n_1$ periods suffice.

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
Here is the justification for the convolved field. Use the inverse-time argument of Sections 1–2 of that note. Its identities hold since $f(p_1)<1$, $f(z+1)=f(z)-1$, and $\int_0^1 f=0$. In the notation there $f(p_1)<.44$, $K=d_1/(2-f(p_1))<.092$, $\Psi(1)\ge 1/(2+p_1)>.478$. For $s\le\max(d_1,.125)$ we have $2s+K\le .376<.478-.142/2\le\Psi(1+s-d_1)$. For $s=.55$ use $\Psi(1+s-d_1)\ge.478+(.55-.142)/4>.55$. Thus (1) of InverseSeams gives both bounds.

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
For $t=0$ the individual loss estimates suffice. Otherwise if $w_{j+1}\ge z+2\varepsilon$ with $z>0$, (4) gives $y_j\ge k_j(z+\varepsilon)$, $w_j\ge k_jz+2\varepsilon$ and $y_j-w_{j+1}\ge(k_j-1)z$. Reading backwards multiplies $t$ successively by the $k_j$, whose product is $A$. The contributions to the endpoint telescope.

## 4. Launch and transfer

Take $a=a_J$, $w=w_J$, $Y=Y_J$, and the unwrapped launch $Z$ at cost $a-\tau$. The last one-hit test and (7) of DigitProfile give
$$
           Z(t')\ge 1/b+Y(t'-n_{J-1}/b)
                       \quad(n_{J-1}/b\le t'\le1).
$$
This comparison is valid until the upper integer since the unwrapped solution lies below the line $t'$ for $t'<1$. Both fields satisfy $f_-(z)\le-1/(2L)$ at $z>3/4$. For the smoothed field this follows from the affine bound, and for $f_0$ from the frequency of $01$ as in [OneCrossing, Section 1](OneCrossing.md). Each run in the binary word has length below $L$.

In fact $Y(u)>.05/R$ for $.94\le u\le1-L/R$. If $0<Y(u)\le.05/R$, the spatial sum is at most $.05 b/D$, whereas the clock sum is at least $u$. The argument exceeds $3/4$ since $a>-.11$. Thus a small height would fall to zero in at most $.1L/R$. It could never become positive again there. The terminal open time cell has strictly negative upper velocity at zero near the endpoint, since the clock sum tends to $J$ and the left spatial sum at zero is $J-1$. This contradicts nonnegativity of the return. Now $L/R<1/b\le n_{J-1}/b<.01$ proves the required strict bound on $Z$ for $.96\le t'\le1$.

For $Y,Z$ the underlying cost is between $-.11$ and $p_1$. The arguments differ from that cost by at most $J$. For the smoothed field the affine error $.009$ and $p_1<.091$ give $\gamma|1-Y'|,\gamma|1-Z'|\le J+.62$. For the empirical field the bounds $-z\le f(z)\le1-z$ and $p_1\le1/6$ give $J+1.2$. Also $f_-(a-\tau)\ge0$ since $a\le p_1$. All assumptions of ProfileEntrance now hold. In (4) there, $\beta\le2.02\omega+(3L+30)/b<.81/L$ by (1). On the empirical field $\lambda_f\ge1/L-2^{1-\lceil\log_2 D\rceil}$ by BinaryWidth, and on the smoothed field $\lambda_f>.49$. Thus $\lambda_f>\beta$ in both cases.

## 5. One scalar weight

Let $c=\min_i c_i$ and $g_*=\min_i g_i$. By [CircularReturns, (2)](CircularReturns.md) the necessary string length can be taken with $N\le3L^2$. Take $C,d_\pm$ from ProfileEntrance. Equations (1) and (5) and the transfer give
$$
 \begin{aligned}
   \frac{C-c+N+3}{b}
      &\le t+2\omega+\mathcal E
          \le t+1.222\,\Gamma/L,\\
   \frac{g_*-C}{b}
      &\ge \Gamma-3.02\omega-\mathcal E+(A-1)t
          \ge(1-1.834/L)\Gamma+(A-1)t,\\
   \mathcal E&=10L^{J-1}/b<.022\,\Gamma/L .                          \tag{6}
 \end{aligned}
$$
Indeed $b(\sum r_j+\tau)\le 4L^{J-1}(1+L/(L-1))$. The remaining errors, including $J\varepsilon$, the two cost roundings, $18V/b$, $(3L+30)/b$ and $(N+3)/b$, total at most $20L^2/b$. The last estimate follows from (2) and $\Gamma\ge1/(2L)$. We have $|d_\pm|<b/3$, $d_+/b<.179$ and $g_i\le\lceil b/2\rceil+8$ by [FastLines](../comparison/FastLines.md). Thus $C\le\lceil b/3\rceil$, $c+D-1\ge\lceil b/2\rceil+8$ and $g_i-c<.68b$.

In [HarmonicEntrance](HarmonicEntrance.md) take $q=10^6$, $j=4096$. Its formula (1) gives $\sigma(q,j)>.89$ already from $H_j\le1+\log j$, $8.31<\log j<8.32$ and $\log(q/j)<5.5$. Choose weight $\exp(-1/n)$ with
$$
                   n=\frac b{.89}(t+1.222\,\Gamma/L).
$$
Then $n\ge10^6$ by (1) and $n/b<.031$ by $t\le.181/36$. Hence $b/n>\log q+4$ and $\log(1+n)\le .694L-4$. Finally
$$
  .694L-4<.89(A-1),\qquad
       1.222(.694L-4)<.89(L-1.834).
$$
Use the first inequality on $t$ and the second on $\Gamma/L$. By (6), $n\log(1+n)\le g_*-C$ and $C-c+N+3<\sigma n$. The digit mass at the chosen weight is at most $1+n$, proving the entrance hypotheses. This proves the theorem. $\square$
