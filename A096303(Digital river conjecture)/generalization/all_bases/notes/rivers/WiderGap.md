# A wider admissible gap between the unit and fast comparisons

**Status.** Conditional hand argument for a fixed integer $b\ge10000$. This extends the gap allowance in [VariableHeights](VariableHeights.md) from $0.60b$ to $0.68b$. The new allowance exceeds $2b/3$, so the elementary one-sided bounds for the two limiting costs will suffice. This starting base is for the implication below, not an unconditional cutoff for the conjecture.

Use $D=b-1=2^\alpha m$, $m$ odd, and fix a nonzero label of $x+e\bmod m$ for $T_e(x)=x+s_b(x)+e$. Use the negative stable cycle and its rotation orbits in doubling order, with exact finite-peak thresholds $c_i$ and first fast coefficients $g_i$. Put $c=\min_i c_i$, $g_*=\min_i g_i$. Let $\ell$ be the period, $G$ its largest divisor supported on the primes of $b$ and $R=\lceil\log_2 D\rceil$. Use $N$ from [CircularReturns, (2)](CircularReturns.md), including the minimum with $G$.

**Theorem.** Suppose $\max c_i\le C\le\lceil b/3\rceil$ with the common early exit of [WeightedBridge, Section 1](WeightedBridge.md) at $C$, and
$$
 \begin{gathered}
     g_i-c\le0.68 b\quad\text{for all }i,\qquad
                    c+D-1\ge\lceil b/2\rceil+8,\\
   \Delta=C-c,\quad U=\Delta+N+1,\quad W=\Delta+2,\qquad
                          U+W+2\le b,\\
       0<r<1,\qquad L_r r^{g_*-c}\le1,\qquad r^{-U}+r^b<1+r^W,
               \qquad L_z=\sum_{a=0}^D z^a .                        \tag{1}
 \end{gathered}
$$
Then for every $e\ge0$ all starts on this label meet, allowing different numbers of steps.

We check the uses of the gap in the fixed-base reduction. All earlier bounds on a single orbit that assume $g_i-c_i\le0.68b$ apply since $c_i\ge c$. In Sections 1 and 2 use $g,c_0$ for the fast and finite-peak coefficients on that orbit.

## 1. Reducing the output after a delayed entry

Use the notation of [FastDelay](../comparison/FastDelay.md), including $S=b^n$, $B=bS$. In (3) of that note keep the initial allowance $0.30B$ but replace the terminal bound by $0.20bB$. The consequent delayed bound and the small alternative in (4) use the same terminal factor.

Here are the changes to Section 3 there. Put $k=\lceil0.04b\rceil$. For $0\le i<k$ use coefficient $g-k+i$ and peak bound $(0.12b+2i)B$ through $bS$. At $i=0$ use $z=\exp(-10/b)$. Its parameter is allowed in (5) of FastDelay since
$$
      L_z\ge b(1-e^{-10})/10>999>e^{6.8},\qquad
                    \log L_z\le\log b .
$$
In normalized units the required strict inequality is
$$
      1/999+e^{-0.4}<1-e^{-10(0.12-1/10000)}.
$$
Indeed the entry mass is at most $1/L_z$ and the increase is at most $z^k$. The same first two cell caps as there delay a crossing of $2B$. Subtracting a nonzero clock prefix then uses the preceding coefficient on each successive power interval. This induction fits because $0.12b+2(k-1)<0.20b<0.30b$. A first input at or after $S$ at $g$ permits the same removal. For a delayed entry at a smaller order the improved output still fits the original entry allowance at the next order. This proves the asserted substitution. It applies also to the small-peak implication at the beginning of [LastReset, Section 3](../comparison/LastReset.md), where the translated portion may stop on its first hit.

For the weak weight $\exp(-\lambda)$ with parameter $0.95b^2$, we have
$$
               \exp(\lambda b)\le\exp(\log b/(0.95b))<1.002 .
$$
Consequently the positive-entry cap at $g+1$ in [NextFastTable, Section 3](../comparison/NextFastTable.md) holds since $1.002(0.30+0.68+5/b)<1$. The cap at $g+4$ in LastReset, Section 2, uses $1.002(0.25+0.68+8/b)<1$. The positive power of the weight lost in the raised coefficient is included by using the same factor for both the entry and elapsed mass, as $L_{\exp(-\lambda)}\ge b e^{-\lambda(b-1)}$ and the elapsed mass uses at most the indicated number of whole digits. More explicitly one may use the larger factor $\exp(\lambda(b+4))<1.002$ in both tests.

## 2. The two fast lists and the choice of inner heights

The two lists needed in [BackwardPhases, Section 1](BackwardPhases.md) are at $g,g+1$. A miss on the first list already gives success at its parameter. If a hit occurs, use NextFastTable with the cap just checked. When a zero lead is excluded at one tag on each list, possibly different tags, each list has multiplicity one at every tag. Neither the mesh comparison nor the signed permutation uses the stronger $0.60b$ bound. Recall also that [WideFast](../comparison/WideFast.md) and [FastChains](../comparison/FastChains.md) allow $0.68b$.

For the application of [WrapWindows](WrapWindows.md) change only the inner interval (3) to
$$
     3\le d\le\lfloor0.18b\rfloor,\qquad
            0.003M\le L\le(0.28-d/b)M,\qquad L\equiv2(b-d)\bmod D .
                                                                    \tag{2}
$$
With $k=b-d$ and word index $q$, the inequality after a late reset is now
$$
                   g+q+\lceil L/Q\rceil-\lfloor k-0.032b\rfloor<c_0.
$$
For (2) the difference from $c_0$ is at most $(0.68+0.28-1+0.032)b+9<0$. On the outer interval (4) of WrapWindows the difference is at most $(0.68+0.22-1+0.032)b+8<0$. The outputs remain in the same small range. For its stronger weight $z=\exp(-6.55/b)$ use $L_z\ge b(1-e^{-6.55})/6.55>e^{6.55\cdot0.68}$. The first-hit tests, the two consecutive hits that a failure requires, and the terminal component charges are unchanged. In particular the inner good heights have positive lower density and the outer upper density of exceptions at a fixed final phase is at most (11) there, now less than $0.01$ by
$$
 \frac{0.83b(2+0.13\log b)}{(0.46b-1)(0.11b-3)}<0.01 .
$$

In [FixedFastTransfer, Section 1](FixedFastTransfer.md) use the new inner interval (2) to select heights. Its width in units of the inner power is $0.277-d/b$. The integral over $[0,0.18]$ is $0.03366$, and the rounding and missing first digits cost at most $4\cdot0.28/b$. After the same division by $D$ and multiplication by the inner power there are more than $0.03$ times that power in usable heights. Thus the two sets still overlap. The subsequent signed translations require only the same positive lower bound $0.003M$ on the inner reset. The first-hit time $0.95$ of the outer duration in Section 2 still suffices to reduce the excess coefficient below $c_0$ since $0.68b+1<\lfloor0.95b\rfloor$. The contradiction with a successful launch at the next large power uses the original terminal bound $0.30$ or its improvement.

For the needed positivity from large starts use [FourUnitSurvival](../comparison/FourUnitSurvival.md) as in [FixedBaseWindows](FixedBaseWindows.md). If $\Delta=0$ the result follows already from [LaunchRectangles](LaunchRectangles.md). Otherwise (1) implies $U<0.139b$, $g_*-c>2U$ and $g_*-C\ge6$ by the weight calculation in VariableHeights, Section 1. That calculation works with $0.68b$ as well, since $b(1-e^{-5})/5>e^{5\cdot0.68}$ at these bases. In particular the four-unit condition holds on all orbits. We conclude that a failed fast test still gives the two-coefficient necessary condition in BackwardPhases, Section 1.

## 3. The last reset and the physical blocks

In [LastReset](../comparison/LastReset.md) take $p_*=\lfloor0.68b\rfloor$. Its word index $d$ still ends at most at $p_*-4$. The inner four words use the cap in Section 1 here. The shorter signed comparison takes a fixed clock prefix with prescribed digit sum $\kappa+6+d$ and units digit three, available for each of these indices. The bound after a hit later than $0.78$ of the inner duration holds by
$$
                 0.68b+7+\lceil0.02b\rceil<\lfloor0.78b\rfloor .
$$
The remaining inner estimates can retain their original $0.30$ terminal factor. In the longer words of Section 3 there take $\rho=0.20$ by Section 1 here. The target index $k-d$ exceeds $2+\rho b$ since $k=b-4$. For (8) there the lower endpoint to check is
$$
                        0.959(0.80b-8)>0.68b+3 .
$$
All increments of $d$ from three on increase the slack. After a hit the coefficient on the excess is $g-p_*-1<c_0$. This proves the same bounded-image conclusion across the enlarged range. The last hit still gives the same $2B$ target on the remaining clocks, since $d$ only makes the available time longer.

We detail the use of these changes in [VariableHeights](VariableHeights.md). The lifting estimate of Section 2 uses the digit weight in (1) and the lower gap, unchanged here. In the inner table placement of Section 3 the increase $\lfloor0.90b\rfloor-j$ at $j\le0.20b$ still exceeds $0.68b+4$. In Section 4 the translated index $g-A-4$ is in the enlarged range. At either of the two observations the small alternative now has upper bound $(J+2+0.20b)Q$ with $J=g-A-1$ or $g-A$. Hence the remaining distance is at least
$$
                        (0.12b+A-c-2)Q ,
$$
more than is needed in (10) there. The rest of the physical proof uses only the bounded set of last reset values, the height selection and the weight test (1). It gives a string of $N$ consecutive failed tests. The arithmetic conditions of VariableHeights, (4), follow by [AdjacentFast](../comparison/AdjacentFast.md), since the actual hit transport uses no smaller upper gap and the no-hit alternative uses FastDelay. In particular the closing edge is included if the string covers the circle.

Section 2 supplies the inverse tests on that string, so [CircularReturns](CircularReturns.md) excludes it without listing any individual cycles. This proves the theorem. $\square$

The [rational checks](verify_wider_gap.py) verify the changed mass, density and duration inequalities at their common endpoints.
