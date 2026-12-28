# An exact change of cost between digit scales

**Status.** Hand comparison lemma. The coordinate identity holds in every base, and the scalar form of the period estimate assumes $b\ge2^{40}$. The period estimates below have no prescribed upper limit on the number of periods. Their hypothesis is a bound on a moving cost throughout the interval. We give the changes of variables, the error estimates and a [check](verify_transport_cost.py) of both integer identities and the scalar budgets.

## 1. The identity

Use $D=b-1$, $S_j(x)=s_b(x\bmod b^j)+\lfloor x/b^j\rfloor$ on signed integers and the two rules of [EffectiveScales, Section 2](EffectiveScales.md). At index $j\ge2$ the lower rule is
$$
 x_{i+1}\ge w_i+S_j(w_i)+1-\delta-S_{j-1}(i),\quad w_i\ge x_i,\quad
 x_i\equiv w_i\equiv i+\delta+d_i\pmod D .
$$
Here $d_i$ is a stable doubling cycle in the prescribed rotation, and $\delta$ is an integer. The upper rule reverses the two inequalities. Assume $|x_{i+1}-x_i|\le11b$ and $|w_i-x_i|\le9b$. Put $t=i/b^{j-1}$ and linearly interpolate $X(t)=x_i/b^j$. Define the cost
$$
                   \boxed{\quad H(t)=\frac{\delta+t-X(t)}{D}.\quad} \tag{1}
$$
We use it only at input times. In the original application over one period starting at zero with $|X|\le1$ and $|\delta|\le2b$, it differs from $\delta/b$ by at most $4/D$.

For $j\ge3$ work within a time period of index $n=\lfloor t\rfloor$. A consecutive group of whole blocks of length $b^{j-2}$ begins at clock $Qb^{j-2}$. Translate heights by subtracting $Jb^{j-1}$ with $J$ any fixed integer, and time by subtracting the initial clock. Use any integer $m$ at least $\lfloor w_i/b^j\rfloor$ on the group in the lower rule, or at most that floor in the upper rule. Then the preceding-scale rule holds with
$$
       \delta'=\delta-J+Q+D(m-n),\qquad t'=bt-Q,\qquad X'=bX-J .
$$
This follows by expanding the two signed digit sums as in [PowerMargin, Section 2](PowerMargin.md). The cost change has exactly the required residue modulo $D$, and the phase is the original cycle beginning at the clock $Qb^{j-2}$. In particular
$$
               \boxed{\quad H'(t')=H(t)+\{t\}-X(t)+m.\quad}         \tag{2}
$$
The entire variation of the next cost is visible at the present scale.

At $j=2$ write $x_i=i+\delta+d_i+Dk_i$, $\alpha_i=d_i/D$, $\epsilon_i=\lfloor 2\alpha_i\rfloor$ and $m_i=\lfloor x_i/b^2\rfloor$. The combined floor in the count formula of [TriangularClock, (4)](TriangularClock.md) is exact:
$$
 \frac{i+\delta-k_i+d_i}{b}=t-X(t)+H(t)+\alpha_i .
$$
Thus the lower rule gives
$$
 k_{i+1}-k_i\ \ge\
       \epsilon_i-\lfloor\{t\}-X(t)+H(t)+\alpha_i\rfloor-m_i .      \tag{3}
$$
Use the opposite inequality for the upper rule. As there, the monotonicity of $x+S_2(x)$ on progressions of step $D$ permits the use of $x_i$ in both floors. No approximation to $k_i/b$ is needed.

## 2. Period estimates

Here and below take $b\ge2^{40}$. Use the actual cycle velocities $f_i$ of [RotationIteration](RotationIteration.md), beginning with
$f_0(z)=\operatorname{avg}_i(\alpha_i-\lfloor z+\alpha_i\rfloor)$.
For a prescribed real $A$ and a tolerance $\eta_j$, the two assertions at level $j$ are
$$
 \begin{array}{lll}
 H\le A-\eta_j &\Longrightarrow&
           X(N)-X(0)\ge N f_{j-1}(A)-1.001 ,\\
 H\ge A+\eta_j &\Longrightarrow&
           X(N)-X(0)\le N f_{j-1,-}(A)+1.001 .
 \end{array}                                                       \tag{4}
$$
Here $N$ is **any** positive integer. The lower hypothesis concerns all inputs of the lower rule, and the upper one all inputs of the upper rule. Neither an initial height restriction nor an upper bound on $|\delta|$ is imposed.

For either assertion take a reference $Y$ at $A$ with input $f=f_{j-2}$ and $Y(0)=X(0)$, and let $\xi=\{t\}+A-Y$. Use the adverse gap $B=Y-X$ for the lower assertion and $B=X-Y$ for the upper. Use $S_\pm$ from [IntegratedDrop, (1)](IntegratedDrop.md), respectively. We will have on each subinterval $[s,t]$ of one period contained in a specified gap interval
$$
             B(t)-B(s)\le E-\int_s^t S_\pm(v)\,dv .                 \tag{5}
$$
A barrier below $0.001$ for $B$ implies (4) by the finite displacement inequalities of [UnitDrop](UnitDrop.md).

Let $V\le8$ bound the two Lipschitz constants of $Y$ and $t-Y$ and the oscillation of $f$ on $[A-1-2\theta,A+1+2\theta]$, including one-sided limits. Throughout we take $|A|\le6$. In the applications to (5), $V$ may be taken to be $\max(3.01,2.01+|A|)$ for $\theta\le0.0004$, by [GeometricThreshold, (2)](GeometricThreshold.md). In particular the velocities are bounded even for large integer translates of $Y$.

## 3. Passing from $j-1$ to $j\ge3$

Assume (4) at $j-1$ for every cost in $[A-1-2\theta,A+1+2\theta]$. Choose
$$
 \begin{gathered}
 r=\theta+20/b,\quad W=1.02\theta,\quad r+W<0.001,\qquad
                10000/b\le h\le1/20,\\
 \eta_j\ge\eta_{j-1}+h+3.02\theta+20/b,\qquad
 E=(1.002 V/h+1000)/b .
 \end{gathered}                                                     \tag{6}
$$
Then (5) holds on $[r,r+W]$.

Here is the proof. In one period $Y$ is first nondecreasing and then nonincreasing. The time translation proof of [MovingArgument, Section 5](MovingArgument.md) applies to every input $f$. Indeed a strictly negative derivative makes each sufficiently small positive time translate lower at that point. It stays weakly lower by ordering at separated costs, ruling out later positive derivatives. The total variation of $Y$ is at most $V$, so $\lfloor Y\mp\theta\rfloor$ can change at most $V+2$ times, counting a one-point visit on both sides.

Take aligned blocks of time length $1/b$. Omit the two partial ends and any blocks meeting a change of this floor, including either adjacent block at an endpoint. On each remaining run group at most $\lfloor bh/V\rfloor$ consecutive blocks, filling each group except the last. The chosen floor $m$ is constant on the group, and $\operatorname{osc}\xi\le h$. By the gap condition and the bound on $w_i-x_i$ this $m$ is at least the actual input floor on the lower side, at most that floor on the upper.

On the lower side (2) gives $H'\le \xi-\theta+m-h-\eta_{j-1}$. Apply (4) to the group with cost $\inf(\xi-\theta+m)$. The supplied displacement, in the current units, is at least
$$
                  \int_{\rm group}f(\xi-\theta+m)-1.001/b .
$$
On the upper side $H'\ge\xi+\theta+m+h+\eta_{j-1}$. Use $\sup(\xi+\theta+m)$ and the left limit of $f$. Both costs are in the required interval. Subtracting the corresponding velocity bound for $Y$ gives (5). This calculation allows all integer contacts of positive duration.

Indeed the number of omitted blocks is at most 22 and there are at most 23 remaining runs. Each omitted block costs at most $30/b$ including the desired integrand and the displacement. The group count is at most $b/\lfloor bh/V\rfloor+23$. These errors sum to at most $E$ in (6).

Suppose further that
$$
   f(z)-f_-(z+1+\theta/16)\ge1/K,\qquad
                E\le7\theta/(8VK),\qquad E<0.02\theta .             \tag{7}
$$
The first bound is needed only on the arguments at the right of an integer time boundary in Section 2 of IntegratedDrop. They lie in $[A-1-2\theta,A+2\theta]$. That proof with the shift $\theta/16$ gives $7\theta/(8K)$ at each such boundary. An excursion across the gap interval would have increase at most $E+\theta<W$ by (5). This proves (4).

## 4. Starting the induction from one period of phase estimates

Within one period, suppose a reference argument $z=\xi+\mathrm{constant}$ has the following property on every consecutive list of whole steps. With an upper bound $z(t_i)$ on the actual argument $\{t_i\}-X(t_i)+H(t_i)$, the displacement is at least
$$
               \int (f_0(z+s)-m_i)\,dt-E,                           \tag{8}
$$
and with a lower bound it is at most the corresponding integral of $f_{0,-}(z-s)-m_i$ plus $E$. Here $s\ge0$ is an allowance, the integral uses the same step intervals, and $E$ also reserves the rounding of the two partial ends of a requested interval. The applications only require references with combined arguments $z\pm s+m_i$ of magnitude below ten.

One option at every period length $\ell$ of the cycle is
$$
                 P=b/\ell,\qquad s=V/P,\qquad E=1/(4P)+200/b .      \tag{9}
$$
Indeed use groups of $\ell$ steps and one shorter group in (3), with the extrema of $z$ in each group. Its oscillation is at most $s$. The incomplete sum of the fractional parts differs from the corresponding full mean times its length by at most $\ell/4$, using the two complementary means as in TriangularClock. The terms $\epsilon_i-\alpha_i$ telescope. To convert (3) to displacement first sum the comparison, then multiply by $D/b$ in scaled integration units. The cost of replacing this multiplier by one on the final bounded integral is at most $12/b$, the remaining endpoint terms from $i+d_i$ and telescoping cost at most $4/b$, and the two partial steps cost at most $60/b$. Alternatively one may use (1) of [MovingFrequency](MovingFrequency.md) whenever applicable, adding $V/b$ to its argument allowance for variation within a step and $200/b$ to its error.

For the induction, let $O$ be the oscillation bound in Section 2, possibly smaller than $V$. Set
$$
 \theta=VE,\quad r=\theta+20/b,\quad W=(O+1.01)E,\quad
             \eta_2\ge s+2\theta+W+20/b .
$$
Assume $r+W<0.001$. On the gap interval $[r,r+W]$ use $z=\xi-\theta-s$ on the lower side, or $\xi+\theta+s$ on the upper. The floor ordering holds throughout the individual steps by $r-\theta=20/b$. The exact integer shift of $f_0$ therefore gives (5). At every time seam the potential in IntegratedDrop jumps by exactly $\theta$ and its oscillation is bounded by $O\theta$. The possible increase over an excursion is at most $E+O\theta/V<W$, proving (4). For instance $V\le6.25$, $O\le V$, $P\ge2^{14}$ and (9) allow $\eta_2=12/P+20000/b$.

There is a second option when $Y$ is monotone with Lipschitz constant $V_y$ and moves by at least $cT-d$ on every interval of duration $T$, for $c>0$, $d\ge0$. Take
$$
 r=(V_y/c)E+20/b,\qquad
 W=(2.01+(1+d)/c)E,\qquad
               \eta_2\ge s+r+W+10/b .
$$
Again require $r+W<0.001$. Apply (8) with $z=\xi\mp(s+10/b)$. The floor difference gives surplus at least one on the part of each unit of height of length $r-20/b$ directly above an integer for the lower comparison, or directly below one for the upper comparison. For this assertion $V_y\le8$ suffices. A monotone traversal of distance $l$ spends at least $(r-20/b)(l-1)/V_y$ time on these parts, by periodicity and the Lipschitz bound. The total excess of the adverse gap on the excursion is at most
$$
             (T+2)E-(r-20/b)(cT-d-1)/V_y<W .
$$
This proves (4) also with this choice.

## 5. Integrating over the active part of a single period

The following direct consequence of (2) will be used at the final scale. Let $z$ be continuous, nondecreasing and $V$-Lipschitz on a subinterval of one period, $V\le8$, with values in an interval of allowed costs for (4) at $j-1$. Use a constant integer $m$ bounding the actual input floors in the required direction. Suppose on this interval the right side of (2) is at most $z(t)-\eta_{j-1}-h$ on the lower side or at least $z(t)+\eta_{j-1}+h$ on the upper, with $h>V/b$. Then the lower bound is $\int f_{j-2}(z)$ minus an error, or the upper bound is $\int f_{j-2,-}(z)$ plus that error. With $|z|\le6$, both errors can be taken to be
$$
           \boxed{\quad E_*=\frac{1.001\,L/(h-V/b)+150}{b},\quad}   \tag{10}
$$
where $L$ is the length of the range of $z$ outside the **open** zero interval of $f_{j-2}$.

Indeed discard the partial end blocks. On the part of the range in the open zero interval take one group. On the lower side its infimum may be used even at the left endpoint by right continuity, and on the upper side the supremum at the right endpoint by the left limit. Elsewhere take maximal groups of whole blocks with argument oscillation at most $h$. Apart from the last group of each of these two parts they span more than $h-V/b$ in argument. This gives the count in (10), including three final groups. At a boundary of the open zero interval restrict the middle group to blocks whose entire range lies in the closed zero interval and whose **interior** values lie in the open interval. A block straddling each boundary can be included in the adjacent outer run, enlarging the total range to be divided by at most $2V/b$. Alternatively discard those two blocks. The latter convention costs at most $4\cdot30/b$ including the partial ends, and the bound follows. Use this latter convention in (10). If $z$ is constant at an endpoint for positive time include that value in its outer run. When the argument is constant on the whole interval, a single group and the two partial ends suffice.

This use of a long central group is possible because (4) applies at arbitrary duration. In particular no error term proportional to the duration divided by $b$ has to be added to (10). $\square$
