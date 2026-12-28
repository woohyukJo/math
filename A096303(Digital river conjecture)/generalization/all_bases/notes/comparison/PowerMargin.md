# A power saving for the cost interval, uniform over all doubling cycles

**Status.** Hand proof candidate for both integer comparisons in [AllDepthThreshold](AllDepthThreshold.md). All statements about growth of the radix are uniform over the cycle, including the starting rotation. No numerical lower cutoff for the radix is claimed.

Write $D=b-1$, $s=s_b$, $F(x)=x+s(x)$, let $(d_i)$ be a doubling cycle modulo $D$ and let $\mu_b$ give equal masses to its representatives divided by $D$. Use $\lambda=\Lambda(\mu_b)$ of [RotationIteration](RotationIteration.md). Consider
$$
      x_{i+1}=F(x_i)+1-\delta-s(i)+D l_i,\qquad
                           x_i-i-\delta\equiv d_i\pmod D .           \tag{1}
$$
The lower comparison has $l_i\ge0$ and the upper comparison $l_i\le0$, always integral. Negative output stops a nonnegative portion.

**Theorem.** Fix $0<\alpha<1/6$. For all sufficiently large integers $b$ the full conclusion of [AllDepthThreshold, Section 1](AllDepthThreshold.md) holds with
$$
        \boxed{\qquad \varepsilon=b^{-\alpha},\qquad
        h=2+\left\lceil\sqrt{\frac{\log b}{\log\log b}}\right\rceil .
                    \qquad}                                       \tag{2}
$$
Here and below logarithms without a base are natural. Explicitly, for $|\delta|\le2b$ the following hold.

* If $\delta/b\le\lambda-\varepsilon$, start the lower comparison at $0\le i_0\le\lfloor\sqrt b\rfloor$ with $0\le x_{i_0}<E$ and $x_{i_0}=i_0+\delta+d_{i_0}+Dn_0$, $n_0\ge0$. For $E=d b^n$, $n\ge0$, $1\le d<b$, assume also $x_{i_0}\ge i_0$ if $E<b$. Then it reaches $E$ by clock $E$ without a prior negative output.
* If $\delta/b\ge\lambda+\varepsilon$, an upper comparison from entries up to $200b$ stays below $b^h$. From entries up to $b^r$ with $r\ge h$ the peak is below $b^{3r}$ and at clock $b^n$ with $n\ge6r+4$ the state, if present, is at most $b^r$. These upper bounds allow arbitrary fresh entries and larger costs with the corresponding phase condition.

The normalized margin in [FasterMargin](FasterMargin.md) was $\exp(-(\log b)^{2/3}(\log\log b)^{1/3}/30)$. The change permitting a fixed power in (2) is to use **the same number of periods at every digit scale**. Inside a comparison strip, any four full periods pay for their own accumulated approximation error.

## 1. Parameters and the two margins

Use the following choices at scales $2\le j\le h$:
$$
 N=\lfloor\sqrt b\rfloor,\qquad
 \tau=\frac{\varepsilon}{(h+1)^3},\quad e_j=10j\tau,\quad
              \eta_j=e_j+4\tau,\qquad G=2^{-h-22}\varepsilon^2 .
$$
The thresholds of the final input function $f_{h-2}$ satisfy
$$
    1+p_{h-2}-q_{h-2}\le b^{-1/4+o(1)}=o(\varepsilon)
$$
by [DescentTime, (1)](DescentTime.md), since
$(h-2)^2\log(h-2)=(1/2+o(1))\log b$.
At each $0\le l\le h-2$, [LinearMargins, (2)](LinearMargins.md) gives
$$
 \begin{split}
       f_l(s)&\ge \varepsilon/(32768\cdot 2^h)
                            &&(s\le\lambda-\varepsilon/64),\\
       f_{l,-}(s)&\le-\varepsilon/(32768\cdot 2^h)
                            &&(s\ge\lambda+1+\varepsilon/64).
 \end{split}                                                       \tag{3}
$$
We also use [UnitDrop, (2)](UnitDrop.md) at $J=h$, $H=20h$, $\eta=\tau/2$. It provides (1) of [FourPeriods](FourPeriods.md) for all these $f_l$ with one $c=b^{-o(1)}$ and $V=O(h)$, since $h^2+h\log\log b=o(\log b)$. This is a quantitative estimate on velocity differences over an argument interval just longer than one. A bound on the signs alone would not imply it.

## 2. Local inequalities on the signed clock

We prove (3) and (4) of [ScaleError](ScaleError.md) with all $N_j=N$ and the new parameters. For clarity we give the changed error calculation. At level $j$ use
$$
       S_j(x)=s(x\bmod b^j)+\lfloor x/b^j\rfloor .
$$
The lower rule is $x_{i+1}\ge w_i+S_j(w_i)+1-\delta-S_{j-1}(i)$ with $w_i\ge x_i$, $w_i\equiv x_i\bmod D$ and the phase in (1). For the upper rule reverse both inequalities. Put $a=\delta/b$, $t=i/b^{j-1}$ and $X(t)=x_i/b^j$ with linear interpolation. Use the domain of [ScaleError, (2)](ScaleError.md):
$$
 |a|\le10+3(h-j),\quad 0\le t\le N,\quad
 |X|\le100h(N+1),\qquad |w_i-x_i|+|x_{i+1}-x_i|\le40hb .             \tag{4}
$$
The increment bounds will be applied to ordered envelopes, as in [DigitScales, Section 5](DigitScales.md).

The statement on $N$ complete periods starting at zero is
$$
 \begin{split}
 X(N)-X(0)&\ge N f_{j-1}(a+\eta_j)-2 &&\text{for the lower rule},\\
 X(N)-X(0)&\le N f_{j-1,-}(a-\eta_j)+2 &&\text{for the upper rule}.
 \end{split}                                                       \tag{5}
$$
For a cell $I$ inside one time period let $Z(t)=\{t\}+a-X(t)$, with the fractional time taken from within the period at endpoints. Let $m_i=\lfloor w_i/b^j\rfloor$, replacing $w_i$ by $x_i$ at $j=2$. The local estimates are
$$
 \begin{split}
  \Delta_I X&\ge |I| f_{j-2}(\sup_I Z+\max_I m_i+e_j)-e(I),\\
  \Delta_I X&\le |I| f_{j-2,-}(\inf_I Z+\min_I m_i-e_j)+e(I),
 \end{split}                                                       \tag{6}
$$
respectively. Integer extrema in (6) use only cell inputs. On **any** subinterval of one period the sum of the errors including omitted pieces is bounded by
$$
            E_2=b^{-1/2+\alpha+o(1)},\qquad
            E_j=b^{-1/2+o(1)}\quad(j>2).                            \tag{7}
$$
Omitted pieces include their displacement and the integral there of any bounded function of size at most $100h$.

**First scale.** At $j=2$ use cells of $\lfloor b\tau/(h+1)^2\rfloor$ inputs, shortening cells at endpoints, including at the endpoints of a requested subinterval. The scaled oscillation of $Z$ is $o(\tau)$, and there are $b^{\alpha+o(1)}$ cells per period. On a units block write $i=qb+u$, $A=\delta+q$, $x_i=u+A+d_i+Dn_i$. The map $x+S_2(x)$ is nondecreasing on a progression of step $D$. Thus use $x_i$ at the input. With the old coordinates at the output, the count increment is bounded below or above by
$$
        \lfloor2d_i/D\rfloor-
        \left\lfloor (u+A-n_i+d_i)/b\right\rfloor-m_i .
$$
Indeed this is the count identity in [DigitScales, Section 2](DigitScales.md). The argument of the combined floor equals $Z(t)+m_i+d_i/D+O(h(N+1)/b)$. This follows by solving for $n_i/b$ and using $q\le N$. The error is $o(\tau)$. Round up or down using the extrema and slack in (6). The finite sum estimate [RotationMargins, (3)](RotationMargins.md) gives error $b^{1/2+o(1)}$ in the count on every cell, using the actual cycle distribution. Here the estimate for each fixed positive exponent loss suffices. On division by $b$, the normalized error is $b^{-1/2+o(1)}$ per cell. Converting the count to $X$ uses multiplier $D/b^2$ and an endpoint error $O(1/b)$ on a cell, with cost $O(h/b)$ at most for replacing $D/b^2$ by $1/b$ in the main term. The two final interpolations cost $O(h/b)$. This proves (6)–(7) at level two.

**Higher scales.** Assume (5) at $j-1$. Use cells of exactly $N b^{j-2}$ inputs. On translating the starting height by $J_0 b^{j-1}$ with $J_0=\lfloor x_{\rm start}/b^{j-1}\rfloor$ and the starting clock by $Q b^{j-2}$, the cost becomes
$$
                  \delta-J_0+Q+D(m_i-\lfloor t\rfloor).
$$
This is the signed identity of DigitScales, (1), in both coordinates. On the cell take the maximum of the $m_i$ for the lower rule or minimum for the upper one. The phase condition is preserved since the cost differences are multiples of $D$ and time translation rotates the cycle. The translated normalized cost equals $Z(t_{\rm start})$ plus the chosen integer up to $O(h(N+1)/b)=o(\tau)$. It differs from $a$ by at most three for large $b$. The new starting height is in $[0,1)$ in units of $b^{j-1}$, so (4) at $j-1$ follows by summing the increments. Apply (5) there, using $\eta_{j-1}+\tau<e_j$. This gives (6) with $e(I)=2/b$. At most $b/N$ whole cells occur, and the omitted portions have total length at most $3N/b$ with costs $O(h)$ per unit length, giving (7).

## 3. A comparison through all $N$ periods

To complete the induction, deduce (5) at each level from (6) there. Let $Y$ solve the rotation rule with input $f=f_{j-2}$ from $Y(0)=X(0)$. Use parameter $A=a+\eta_j$ in the lower case and $A=a-\eta_j$ in the upper case. It satisfies $|A|<20h-4$ and both curves have Lipschitz bound $O(h)$. Put $B_+=Y-X$ in the lower case and $B_-=X-Y$ in the upper case.

On an interval with $\tau\le B_\pm\le2\tau$, every cell used in (6) has oscillation $o(\tau)$ in $Z$ and $Y$. The argument adjustment in (4) is $o(\tau)$ in scaled height too. Thus, throughout the cell, in the lower case
$$
 \max_I m_i\le\lfloor Y(t)-\tau/2\rfloor,\quad
       \sup_I Z+e_j\le\{t\}+A-Y(t)-\tau ,
$$
and in the upper case
$$
 \min_I m_i\ge\lfloor Y(t)+\tau/2\rfloor,\quad
       \inf_I Z-e_j\ge\{t\}+A-Y(t)+\tau .
$$
Here $\eta_j-e_j=4\tau$ pays for the $2\tau$ gap and local variations. Apply monotonicity in (6), using the upper velocity of $Y$ in the first case and its lower velocity in the second. We obtain exactly (4) of FourPeriods for any such interval inside a period, with $E=E_j$. In particular the omitted pieces cost at most the allowance in (7), since the velocities and integrands have size $O(h)$.

The crucial comparison of exponents is
$$
     \max_j E_j\le b^{-1/2+\alpha+o(1)}
             =o(c\tau^2/V),\qquad 3\alpha<1/2 .                    \tag{8}
$$
Hence Section 3 of FourPeriods keeps $B_\pm<2\tau$ throughout. The finite displacement inequalities for $Y$ over $N$ periods give (5) as $1+2\tau<2$. This proves the induction. The total $N E_j$ is never used.


## 4. Short initial segments and the two ends of a period

We spell out how to use the result on incomplete periods. In particular one must not require $E_2=o(G\varepsilon)$, which does not follow from (8). The bounds we have are
$$
 \begin{gathered}
       \max_j E_j=o(G),\qquad
       E_h=o(G\varepsilon),\qquad b^{-1/3}=o(G),\\
       h^2\tau=o(\varepsilon),\qquad
       1/(G\varepsilon)=o(N),\qquad
       1/(G\varepsilon)=o(b\varepsilon).
 \end{gathered}                                                     \tag{9}
$$
These follow from $G=b^{-2\alpha-o(1)}$, (7) and $3\alpha<1/2$.

For a path confined to a single strip $x_i,w_i\in[0,b^j)$ at the inputs, $m_i=0$ in (6). On every subinterval $[s,t]$ of a period its lower displacement is at least
$$
 \int_s^t f_{j-2}(\{v\}+a-X(v)+e_j+\tau)\,dv-E_j .                   \tag{10}
$$
This uses the oscillation $o(\tau)$ on a cell. At an upper comparison take the left limit, subtract $e_j+\tau$ in the argument and add $E_j$. A final step leaving the strip is included.

When $a\le\lambda-\varepsilon/2$ use $Y$ from [LinearMargins, (10)](LinearMargins.md) at $r=\varepsilon/4$ and index $j-2$. It is concave by the inverse-time construction, or is the line $Y(t)=t$. It has $0\le Y(t)\le t$ and
$$
       Y(t)\ge Gt,\qquad
       Y(t)\ge 4G\quad(\varepsilon/16\le t\le1).                    \tag{11}
$$
Indeed at $1$ its height is at least $\varepsilon^2/(32768\cdot2^h)$. Through $\varepsilon/16$ its argument in the inverse-time construction is at most $\lambda-3\varepsilon/16$, so its speed is at least $3\varepsilon/(8192\cdot2^h)$ almost everywhere by LinearMargins. The straight line case also satisfies the bound. This proves the second inequality by the two endpoints and concavity.

On a portion beginning at local time $t_0\le b^{-1/3}$, (10) gives
$$
          X(t)\ge X(t_0)+Y(t)-t_0-E_j.                             \tag{12}
$$
In fact when $0\le X(t_0)+Y(t)-X(t)\le\tau$, the argument in (10) is strictly below that for the reference since $X(t_0)\ge0$ and $e_j+2\tau=o(\varepsilon)$. Integrate from the last zero of the difference, or from $t_0$ if there is none, where the initial difference is at most $t_0$. This excludes a first gap of $\tau$ and proves (12). Equations (11)–(12) give both the one-period gain and protection from $\varepsilon/16$ through the end of the first period with only $E_j=o(G)$.

At the **top level** $h$ the remaining two conclusions of ScaleError, Section 5, follow directly from (3), (6) and (9). For a signed lower portion at $a\le\lambda-\varepsilon/2$ the argument in (6) is at most $\sup_I\{t\}+a+o(\varepsilon)$, since $m_i\le X(t_i)+o(\tau)$. It is below $q_{h-2}$, so a partial period loses at most $E_h$. The first $\varepsilon/8$ gives speed at least $G$ in (6), up to that error. For an upper path at $a\ge\lambda+\varepsilon/2$ confined to $[0,\varepsilon/8]$ in scaled height with nonnegative strip inputs use (10) with the opposite sign. The argument stays above $p_{h-2}$ and on the last $\varepsilon/8$ it exceeds $\lambda+1+\varepsilon/64$. The gain is at most $E_h$ and on the final part the decrease is at least $G$ times its duration minus $E_h$. The same applies through a first attempted exit by the one-step bound.

## 5. Arbitrary powers and floors

We now apply the elementary continuation argument of [ShrinkingMargin, Sections 2–4](ShrinkingMargin.md). The following checks identify all uses of the changed parameters.

* Use the ordered envelopes of DigitScales, Section 5. On a signed interval of order at most $h$, a minimizing or maximizing argument can differ from the input by at most $Dh+1$. The update costs are $O(hb)$ with (4) on the portions in question. A new period can be translated to clock zero with the corresponding prefix cost.
* Up to target order $h$ use intermediate relative gaps beginning at $\varepsilon/32$ and halved at most $h$ times. Their minimum is $b^{-\alpha-o(1)}$, larger than the errors and the endpoint overshoots $40h/b^{j-2}$ at the preceding scale when $j>2$. Through the first $\lceil4/G\rceil$ periods the prefix adds $o(b\varepsilon)$ to the cost. By (11)–(12) a first negative output is excluded at local time at least $\varepsilon/16$ of the first period and at all later periods, since a completed period gains at least $G/2$ and an initial omission is at most $b^{-1/2}$. For the earlier part use the single-digit count at level two of ShrinkingMargin. For $j>2$ the preceding scale reaches its intermediate target within $\lceil4/G\rceil b^{j-2}=o(\varepsilon b^{j-1})$ clocks. A fall across its protective strip is impossible by (3) and (10) at the preceding scale. The two incomplete periods cost at most $2E_{j-1}$ and every complete one gains. This is the induction of Section 2 there with (11) in place of the old small-time gain. For targets that are single digits times a power use $bG/2>\lceil4/G\rceil$ for large $b$, by $4\alpha<1$.
* For higher orders put $B=b^h$, $M=b^{h-1}$ and $\rho=\varepsilon/32$. The reflected comparison at the last $\lfloor\rho b\rfloor M$ inputs has cost at most $\lambda-\varepsilon/2$ in normalized units. The top-level signed estimates of Section 4 give its partial and full period bounds with $E_h=o(G\varepsilon)$. The larger-entry induction and the carry argument of ShrinkingMargin, Section 3, require $(100h+5)b<\rho B/4$ and $O(\rho^{-1}b^3)=o(b^{-1/3}M)$, both true since $h\to\infty$. Also $\lfloor v/2\rfloor\ge2\max(h,\lceil\log_b((v+5)b)\rceil)+10$ for $v>100h$. The omitted start of a signed period fits $b^{-1/3}$, and the first $\lceil64/(G\varepsilon)\rceil$ periods still have the required prefix slack by (9). Each gains at least $G\varepsilon/16$ unless the next level has been hit. These facts justify the same restart after every high carry, with no upper bound on its order.
* For the upper comparison, reducing the effective cost modulo $D$ into $[\delta,\delta+D)$ on aligned $M$-clock blocks gives the top-level upper estimates above. They keep the height below $\varepsilon B/8$ and restore the floor $\varepsilon B/32$ at a full period end. Fresh entries up to $(100h+4)b$ at arbitrary times fit by the partial-period bound. The larger-floor induction of ShrinkingMargin, Section 4, uses the same elementary inequality for $v>100h$. This proves the asserted peak and return.

This proves the theorem. $\square$

## 6. Consequences and scope

In particular on any nonzero stable doubling cycle let $c_i$ denote the exact finite-peak thresholds of [ExactFloor](ExactFloor.md) on its minimal rotation orbits. Uniformly in those orbits,
$$
                         |c_i+b\lambda|\le b^{1-\alpha}+2 .         \tag{13}
$$
Here is the linear peak bound needed on the upper side. For a large floor $H$ take $P=b^n$ the first power above $H+(1+\log H)^{16}$. A crossing of $P$ enters its excess at height $O_b(n)$ no earlier than clock $\gg_b n^{15}$, by the one-step bound below $P$. Take $r=\max(h,\lceil\log_b(C_b n)\rceil)$ covering all these entries. In every block of length $b^{6r+4}$ meeting a nonnegative excess the time prefix is nonzero, since $b^{6r+4}=O_b(n^6)$ at fixed $b$. Its digit cost pays for the spatial unit of $P$ by subadditivity, preserving the phase condition at the translated coefficient. The upper result therefore bounds the excess by $b^{3r}=O_b(n^3)$ with return to $b^r$ at each aligned block end. This gives peak $O_b(H)$, and monotonicity in the floor covers bounded $H$. The lower comparison at clock zero with a fixed compatible input of nonnegative count reaches arbitrarily high powers. Round the two costs towards the respective guaranteed sides and use $a=1-\delta$.

In [SublinearExponent](../rivers/SublinearExponent.md) the bound on represented meeting classes is consequently $O_b(H_X^{2b^{1-\alpha}+5})$ with its notation. In [BroadRows](../rivers/BroadRows.md) one can use right width at least the fraction $1-8b^{-\alpha}$ for a prescribed label, up to integer endpoints, by the same substitutions as [ShrinkingMargin, Section 5](ShrinkingMargin.md). These changes concern the width and the comparisons. Neither an explicit first base for merger nor a merger at every smaller base follows.

The [checks](verify_power_margin.py) test the signed cell translation, the count equation, the choice of sign at a strip and the exponent margins. They do not use a table of the nonzero labels.
