# A periodic profile retaining all the digit levels

**Status.** Hand proof with scalar certificates. This is a finite-radix comparison. The phase is averaged once, at the lowest level. Every higher fractional part remains in the differential equation. The integer transfer is a separate step.

Put $D=b-1$. Let $\mu$ be the distribution on the fractions of a nonzero stable doubling cycle and define
$$
 f(z)=\int(\alpha-\lfloor z+\alpha\rfloor)\,d\mu(\alpha),\qquad
 U=\sup_s\int\{s+\alpha\}\,d\mu(\alpha),\qquad \lambda=1-U .
$$
Thus $-z\le f(z)\le U-z$ and $f(z+1)=f(z)-1$. The symbol $f_-$ denotes the left limit. Write $p_0$ for the first nonpositive argument of $f$. Let $p_1,q_1,d_1=1+p_1-q_1$ be the first thresholds and width of [RotationIteration](RotationIteration.md). The higher thresholds of that iteration will not be used here.

## 1. The two equations

For $j\ge1$ put
$$
 S_j(t)=\sum_{l=0}^{j-1}\{b^l t\},\qquad
 C_j(t)=t+\sum_{l=1}^{j-1}\{b^l t\}.
$$
These are real functions, distinct from the signed digit sums in [TransportCost](TransportCost.md). On one time period take $C_j(t)$ as the clock, with its value from the interior at the right endpoint. In the **periodic** equation use $S_j$ in both coordinates. In the **unwrapped** equation on $0\le t\le1$ use $C_j$ in both. In either notation $L=S_j$ or $C_j$ the rule at cost $a$ is
$$
    f(a+L(t)-L(y))\le y'\le f_-(a+L(t)-L_-(y))\quad\text{a.e.}       \tag{1}
$$
The unwrapped equation on the open strip $0<y<1$ coincides with the periodic one within the time period. At $y=0$ the lower bounds coincide. Within a time period the equation for $j+1$ in the unwrapped case is exactly the periodic equation for $j$ in the coordinates $bt,by$, with varying cost
$$
                              a+t-y .                              \tag{2}
$$

Both equations have solutions from every initial state. Two paths at strictly separated costs are ordered if the lower-cost path begins no lower. This includes a lower inequality alone for that path and the upper inequality alone for the other. Indeed if the adverse gap is positive and less than the cost separation divided by $1+b+\cdots+b^{j-1}$, the spatial jumps of $L$ can only help the comparison. Integration on the gap proves ordering. The same argument applies locally when a strict separation is known at a possible contact.

For existence and closure use [RotationIteration, Section 1](RotationIteration.md). The graph in (1) is closed away from the finite set of clock jumps on compact intervals, since all spatial jumps of $L$ are downward and $f$ is nonincreasing. The periodic speeds are bounded at bounded costs. For the unwrapped equation a bound linear in $|y|$ suffices. In particular, for the unwrapped equation the final values obtained by varying $a$ in a compact interval and starting at zero cannot skip a value between the two endpoint outcomes if the ordering of the outcomes is strict for **all** solutions at the two costs. To see this, smooth the two real graphs $C_j$ and $f$ by convolution on their arguments with smooth nonnegative kernels of shrinking support. The smooth equations have unique solutions continuous in the parameter, with uniform bounds by the same linear growth estimate. Any uniform limit at converging parameters satisfies (1). At a point off the clock jumps the limiting lower and upper velocity bounds follow by using the two spatial limits and the one-sided limits of $f$, then integrating on shrinking neighborhoods. Thus a desired intermediate endpoint follows by the intermediate value theorem and compactness. If one endpoint already gives the required outcome no strict separation is needed there.

For the periodic equation let $v_j$ be the right-continuous velocity defined by the extreme displacements as in RotationIteration. On $N$ whole periods the displacement from any starting height lies in
$$
                   [N v_j(a)-1,\ N v_{j,-}(a)+1] .                 \tag{3}
$$
This follows by integer translation, subadditivity and ordering at separated costs, just as for a single fractional part. Also $v_j(a)\ge-(a)_+$. Indeed $f(z)\ge-\exp(\beta z-1)/\beta$ for $\beta>0$. Multiply the lower bound by $\exp(\beta S_j(y))$ and integrate over whole periods as in [GeometricThreshold](GeometricThreshold.md). The same period mean of the exponential occurs in both coordinates. Optimization in $\beta$ proves the bound.

## 2. Where a minimum can occur

**Minimum principle.** A solution of either equation on any aligned subinterval $[i/b^l,(i+1)/b^l]$ within the time period, $0\le l\le j-1$, has its minimum at an endpoint. The same is true for a string of consecutive children of one such interval.

On the smallest intervals the clock is strictly increasing affine. As soon as a negative derivative occurs, every sufficiently small positive time translate starts lower at that point and has higher cost for the rest of the interval of comparison. It stays no higher by ordering. All subsequent derivatives are nonpositive where they exist. The minimum is therefore at an endpoint.

For the induction, translation of time by the child length $b^{-l-1}$ adds the same positive constant to $L(t)$ everywhere in the parent where the two times lie in its interior, apart from finitely many seams. Indeed the fractional parts with index at most $l$ increase affinely and the others repeat. Consequently if a value at a child boundary is smaller than the preceding one, the remaining boundary values cannot increase. This implies the endpoint minimum for every consecutive string, by the result on individual children. This proves the principle.

In particular a solution of the unwrapped equation beginning and ending at zero is nonnegative throughout. If $a>-\lambda$, any such solution from zero, regardless of its endpoint, has $y(t)\le t$ in the unwrapped equation. The line $y=t$ is an upper comparison at a slightly smaller parameter because $f_-(a)\le U-a<1$. In the periodic equation at $a<p_0$, no integer height once reached can be crossed downwards. Just below such an integer the spatial sum tends to $j$, so the argument is at most $a$ plus an arbitrarily small positive number.

## 3. Return profiles and advance by translation

We construct costs $a_j$ and unwrapped paths $Y_j$ with
$$
 Y_j(0)=Y_j(1)=0,\quad 0\le Y_j(t)\le t,\qquad
 h_j=\max Y_j,\quad w_j=\lceil b h_j\rceil/b,\quad Q_j=a_j+1-w_j .
                                                                    \tag{4}
$$
At index one take $a_1=p_1$ and $w_1=h_1=d_1$, with no rounding. The inverse-time profile of RotationIteration gives this case. We always use $h_j<1$. Repetition of the profile is a periodic solution at $a_j$, and repetition of $Y_j+1-w_j$ is one at $Q_j$. Indeed the translation is a multiple of $1/b$ at $j\ge2$, and preserves all but the first fractional part. At any contact with zero or one use the allowed one-sided bounds, which include the value from within the strip. Thus $v_j\ge0$ below $Q_j$ and $v_j\le0$ above $a_j$.

Here is a quantitative induction using only positive motion. For $s>0$ let $N_j(s)$ be an upper bound on the number of whole periods required to reach the next integer starting from an integer at time zero in the periodic equation at cost at most $a_j-s$. It is also valid from any higher start at an integer time when the comparison in cost is strict. We will use the following two facts.

**A. Producing a return.** Suppose $s+n/b<r$ for some $s>0$ and $n=N_j(s)$. If $a_j-w_j-r>-\lambda$, there is a profile at the next index with
$$
                     a_j-w_j-r\le a_{j+1}\le a_j .                 \tag{5}
$$
The construction also assumes $w_j<1$. At the lower parameter in (5), during $n$ periods of length $1/b$, (2) is below $a_j-s$ as long as $y\ge0$. Starting at zero we therefore reach $1/b$ and cannot recross it downwards up to $n/b$. In detail, compare from zero to the periodic rule at $a_j-s$ in the smaller units. That path stays nonnegative by $a_j\le p_1\le p_0$. Strict slack persists in a small neighborhood of any contact, so this comparison also proves nonnegativity of the path under test. After $n/b$, compare from below with
$$
                       (Y_j(\{bt\})+1-w_j)/b .
$$
The cost (2) at any contact is at most $Q_j-r$. This gives a strictly positive final value. At any parameter above $a_j$, comparison from above with $Y_j(\{bt\})/b$ gives final value at most zero. Indeed this reference is at most $t$, and (2) at contact is strictly above $a_j$. The continuity argument of Section 1, followed by a decreasing limit of the upper parameter, gives a path returning to zero. Section 2 gives its bounds in (4). The bound $h_{j+1}<1$ follows also from continuity, $Y_{j+1}\le t$ and the zero endpoint.

**B. Using the return.** Suppose $a_{j+1}\le a_j$ and we have the return at index $j+1$. Start a period at fractional height $x$, put $m=\lfloor bx\rfloor$, and use cost at most $a_{j+1}-r$. Choose any $s>0$ and positive integer $q$ such that
$$
        n=q N_j(s),\qquad n/b+s<r+m/b,\qquad n<b .                  \tag{6}
$$
Unless the next integer is reached, after this period the integer part in units $1/b$ has increased by at least $q$. In fact from local time $n/b$ on the height is at least $(m+q)/b$.

Indeed through $n/b$ use (2) from initial lower height $m/b$ at cost $a_j-s$ as in part A. For successive unit hits one can begin a new comparison at each multiple of $N_j(s)$ in the smaller units, since attained integers are protected there. At time $n/b$ compare from below with
$$
                    (m+q)/b+Y_{j+1}(t-n/b).                        \tag{7}
$$
This reference solves the unwrapped equation at parameter $a_{j+1}+(m+q-n)/b$, strictly above the actual cost by (6). It starts at $(m+q)/b$ and is never below it. The comparison holds until the desired hit. In the periodic equation such a hit cannot be lost. The argument applies also to the unwrapped equation from zero until time one if the parameter is greater than $-\lambda$, since the straight upper line keeps this solution below one for $t<1$.

At $j=1$ the start of the counting induction is the one-period lower gain $v/(2+v)$ with $v=\min(r+x,1/3)$, unless an integer is reached. This is [VelocityBounds, Section 1](VelocityBounds.md) with the individual endpoint as in [PeriodBarrier, Section 1](PeriodBarrier.md). These estimates give $N_j$ by iterating the increases in part B. Section 6 gives exact counting conventions.

[ReturnGrowth, Sections 1–2](ReturnGrowth.md) gives a shorter alternative. It estimates the first hitting time at level one by an integral and uses (6) directly in integer units $1/b$ at every later level.

## 4. Descent, with an error independent of the duration

It remains to bound $h_j$ and ensure the lower cost in (5) stays above $-\lambda$. We work up to index six. Let $M_j(u)$ be a nonnegative nondecreasing upper bound, on $0<u\le1$, for the magnitude of negative velocity at cost $Q_j+u$. The bound $M_j(u)=7/6+u$ is always available since $Q_j\le7/6$ and (3) holds. Use step bounds on a grid of $d$ cells as below and write
$$
 G_j(z)=\int_0^z\frac{dv}{1+M_j(v)}\quad (0\le z\le1),\qquad
 G_j(z)=z\quad (z<0),\qquad
             E=\frac{20(d+2)}{B},\qquad B\le b .                    \tag{8}
$$
The bound used on each cell includes its right endpoint.

Within one time period and one unwrapped spatial strip at the next index set
$$
                        z=a+t-y-Q_j
$$
in local time. If $z$ stays at most $u$ for $u\in(0,1]$ during a subinterval of length $T$, the displacement on it is at least $-T M_j(u)-20/b$. Use (2) and (3) on the aligned periods in the smaller coordinates. To handle equality with the cost bound one may begin at a parameter strictly above $Q_j+u$ and take the right limit. On the two partial ends, the downward speed is bounded by $Q_j+u+j\le 7/6+1+j$ by $f(s)\ge-s$, sufficient for the allowance. Where $z<0$ use zero in place of $M_j(u)$ with the same error by comparison at a cost strictly below $Q_j$ on inner compact subintervals. For possible equality at zero apply this last estimate only up to the **first** attainment of zero.

Consequently an increase in $z$ from $z_0$ to $z_1\le1$ takes time at least
$$
                         G_j(z_1)-G_j(z_0)-E .                      \tag{9}
$$
Cut at the first successive attained grid boundaries and at zero. Each part stays below its upper boundary and takes time at least the traversed length divided by $1+M_j$ on that grid cell, minus $20/b$. On a part below zero use the first-attainment convention above. If the final value is below zero, stop at its first attainment. This argument does not require monotone motion. For $z_1\le z_0$ the same lower time inequality is trivial.

Apply (9) from a point of maximum of $Y_{j+1}$ to its final zero. Write $u=a_{j+1}+1-Q_j\le w_j$ and let $T$ be the duration of this part. The initial argument is $u-T-h_{j+1}$ and the final one is $u$. Since $G_j(z)\le z$, we obtain
$$
 \begin{split}
     h_{j+1}&\le u-G_j(u)+E\le w_j-G_j(w_j)+E,\\
     Q_{j+1}&\ge Q_j-r-E-1/B .                                    \tag{10}
 \end{split}
$$
The second bound uses $u\ge-r$ from (5) and $G_j(u)\ge\min(0,u)$.

## 5. Updating the velocity bound

Suppose $w_j\le W_j$. Define $F(z)=\max(0,G_j(z)-E)$ on $[0,1]$. For $s>0$ and integer $n\ge1$ the following implication holds:
$$
               F^n(1)>W_j+s\quad\Longrightarrow\quad
                              M_{j+1}(s)=1/n\ \text{is valid}.      \tag{11}
$$
Here one can take the smaller of this bound and the previous geometric estimate $7/6+s$. Use parameter $a=Q_j+W_j+s$ at the new order, which is at least $Q_{j+1}+s$ by (5). Write $\delta=W_j+s<1$. On a descent from one integer to the next below, translate the former to one and take the open part after its last departure. Follow $v=\delta+1-y$ from $\delta$ until first attainment of one. Then $z=t+v-1$ in local time and $z\le1$ throughout. On a part of a single period take endpoints $t_0,t_1$ and corresponding $v_0,v_1$. Since $G_j$ is one-Lipschitz and bounded above by the identity, (9) gives
$$
     G_j(v_1)\le G_j(t_1+v_1-1)+1-t_1
                     \le G_j(t_0+v_0-1)+1-t_0+E\le v_0+E .
$$
Thus $F(v_1)\le v_0$. The test in (11) requires more than $n$ parts and therefore at least $n$ interior time seams. Net descent through successive units requires disjoint such intervals. This proves the rate bound on taking long-time displacements. The strict test persists for parameters a little larger by increasing $s$ in the test, so gives the bound also for the right-continuous velocity. This completes the induction.

## 6. Scalar implementation

The [certificate](verify_digit_profile.py) uses integer arithmetic. The following are useful parameters. All entries in the last three columns are in millionths. The first column is the lower bound on $b$ used in the computation. The parameter $r$ works for all indices through $J$ in (5), and the test (6) works with $q=2$ at $m=0$ and already at radius $r-2/D$ for the steps up to $J$.
$$
 \begin{array}{c|c|r|r|r}
 B&J&10^6 r&10^6 W_J\ (d_1\le0.04)&10^6 W_J\ (d_1\le13/72)\\\hline
 2^{28}&5&170&38&\\
 2^{28}&6&700&&318\\
 2^{30}&5&90&31&\\
 2^{30}&6&260&&310
 \end{array}                                                       \tag{12}
$$
One must still check $a_j-w_j-r>-\lambda$ in the application. This follows whenever $\lambda+Q_1-1>J(r+E+1/B)$, by (10).

For (8) split each dyadic interval $[2^{-l},2^{1-l}]$ for $1\le l\le16$ into eight equal subintervals, adjoining zero. There are 129 cells. The implementation of [EightRotations](EightRotations.md) gives a nondecreasing lower rounding of $G_j$ at multiples of $2^{-112}$. Start with $W_1$ rounded up. At each step use the first bound of (10) at $W_j$, adding $1/B$ for the rounding of $h_{j+1}$. Test (11) at each right endpoint with the rounded function, keeping a separate table for the new slopes. The test may stop at any successful count. The rounding only decreases the left side.

For the positive counts use units $1/B$. The grid runs over the same dyadic intervals down to $2^{-24}$ with eight parts per interval, omitting zero. At any node $x/B\le r+m/b$, a previous radius $s/B$ with known time $N$ gives
$$
        M=\left\lfloor\frac{x-s-1}{N}\right\rfloor .
$$
If $M\ge1$ choose the largest positive $q$ with $qN/b<(x-s)/B$. Then $q\ge M$, $qN<b$ and
$$
              q/b\ge\frac{M}{M+1}\frac{x-s}{BN}.
$$
Use the floor of this last bound in grid units as an increase. At the first level round the gain in Section 3 down in those same units. For each starting radius count upward through one full unit, using the gain of the last reached grid node, capped at the final node. A constant gain up to the next node uses ceiling division and retains overshoot. The algorithm includes a spare period and may use any earlier successful time at a larger radius. A node without a positive certified gain is not used for the next bound. The displayed gain inequality permits $b$ to be any integer at least $B$.

For a final launch at $a_J-r$ write $Z$ for an unwrapped solution from zero. With $a_J-r>-\lambda$, (6)–(7) and the certificates give
$$
 Z(t)\ge 2/b\quad (1/10\le t\le1),\qquad
        b^{J-1}Z(t)\ge r/10\quad (1/(4b^{J-1})\le t\le1).           \tag{13}
$$
For the first bound take the certified $n=2N$ with $n/b<1/10$. For the second, on a prefix $[0,b^{l-J}]$, $1\le l<J$, rescale to one period at level $l$. All extra clock parts together cost at most $1/D$, and the extra spatial parts are nonnegative. Indeed $0\le Z(t)\le t$, by the first comparison in part B followed by (7), and the straight upper line. Thus in the new units the trajectory dominates the unwrapped launch at $a_l-(r-2/D)$ by separated-cost ordering and (5). For $l\ge2$ this lower trajectory ends at least at $2/b$ by the same two-hit test. At level one the end gain is at least $(r-2/D)/(2+r-2/D)$ by Section 3 and its initial-segment version gives at least one quarter of this amount from the first quarter on. This exceeds $r/10$ in the stated ranges. In the original units the endpoints of all longer prefixes are therefore at least $r/(10b^{J-1})$. Apply the minimum principle between consecutive prefix endpoints to fill the remaining times. $\square$
