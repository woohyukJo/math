# Necessary failures at both speeds on opposite sides of a hold

**Status.** A conditional meeting criterion at a fixed base $b\ge128$. The conclusion concerns the entire nonzero label at every drift, with unequal iteration counts allowed. The hypotheses include a common passage and conditions on the comparison coefficients. This is not an unconditional starting base for the conjecture.

Use [LaunchRectangles](LaunchRectangles.md) and all of its hypotheses. In particular $D=b-1$, $s=s_b$, $F(x)=x+s(x)$, $e\ge0$, and the physical map is $T_e=F+e$. On the negative stable lift of the label let $\sigma$ denote doubling and let $\mathcal P_i$ denote its minimal rotation orbits, indexed so that $\sigma\mathcal P_i=\mathcal P_{i+1}$. At $\mathcal P_i$ let $c_i$ be the exact finite-peak threshold and $g_i$ the first line coefficient at speed $b$. Write $c=\min c_i$, $g=\min g_i$, $\ell$ for the label period. Use the common early coefficient $C$, $v_i=C-c_i$, $\Delta=C-c$ and the rectangle dimensions $N,W$. Impose also
$$
                     \max_i g_i-c\le 17 b/25.                       \tag{1}
$$

For the ordinary rule
$$
        x(t+1)=F(x(t))+a-s(t),\qquad
                  x(t)-t+a-1\equiv2^t p\bmod D                      \tag{2}
$$
mark a phase $p\in\mathcal P_i$ at speed one as in LaunchRectangles. Thus $v_i>0$ and there are arbitrarily large clock-zero launches at $a=c_i$ which fail to stay nonnegative forever with speed one. Independently mark it at speed $b$ if there are arbitrarily large clock-zero launches at $a=g_i$ which fail to stay nonnegative forever with speed $b$. Write $\mathcal B,\mathcal F$ for the respective sets. For both speeds a stabilized miss of the corresponding tag rules out a mark, by LaunchRectangles and [FastDelay](../comparison/FastDelay.md). One may use any known supersets of the marks in the test below.

## 1. A joint phase test

For large $h$ put $P=b^h$, $Q=P/b$, $R=Q/b$, $H=Dh$. Choose any residue $R_0$ attained by $R\bmod\ell$ at arbitrarily large orders and set $Q_0=b R_0\bmod\ell$. Put
$$
     \Psi(p)=\sigma^{v_i Q_0}p\quad(p\in\mathcal P_i),\qquad
            \Phi=\Psi\,\sigma^{1+DQ_0}\,\Psi^{-1}.
$$
For $p\in\mathcal P_i$ with $v_i>0$ set
$$
          J_i=g_{i-1}-c_i-2,\qquad
             K_i=\lceil0.70 b-J_i-4\rceil .                         \tag{3}
$$
Here $J_i\ge1$ since $g-c>\Delta+N+1$ by LaunchRectangles and $c_i<C$. Also $J_i\le0.68 b-2$, so $K_i\ge1$ including at $b=128$.

There is a residual alternative only on orbits with $v_i\ge2$. To define it, for $3\le j\le N+2$ put $q=j+v_i$ and $d=b-q+1$. At coefficient $a=c_i+1$ start at clock zero with signed depth
$$
              -\lfloor5H/4\rfloor\le z(0)<(v_i-1)Q .
$$
Use (2) at nonnegative inputs, and use
$$
             z(t+1)=z(t)+H+a-s(t+1)-s(-1-z(t))                    \tag{4}
$$
at negative inputs, with parameter in $\mathcal P_i$. Require a nonnegative input on the last clock. The residual event is a path in $[-2H,P)$ through $dQ$ with
$$
                              z(dQ)<(d-2)Q .                       \tag{5}
$$
Only its occurrence at arbitrarily high orders of the selected residue matters. The event is excluded, for example, by the early condition of WeightedBridge at $c_i+1$ on this orbit, using its signed recovery and the waiting argument on consecutive $Q$-cells. A lower estimate only within $2Q$ of the target also suffices.

**Theorem.** If the label has two disjoint physical trajectories for some $e$, then on **each** choice of $R_0$ one of the following holds.

* The residual event occurs at unbounded orders for some $i,j$ as above.
* There is a phase $\pi$ such that for every $0\le l<N$, writing $p=\Phi^l\pi\in\mathcal P_i$, we have $v_i>0$ and
$$
 \boxed{\quad
   \begin{aligned}
     \sigma^{kQ_0}p&\in\mathcal B
                          &&(0\le k<W),\\
     \sigma^{\,kR_0-2Q_0-1}p&\in\mathcal F
                          &&(0\le k<K_i).
   \end{aligned}\quad}                                               \tag{6}
$$
The second row belongs to the **preceding** orbit $\mathcal P_{i-1}$. The tests in (6) are simultaneous at unbounded orders, with all the unsuccessful fast launches exceeding $Q/20$.

In particular if $\Delta\le1$, there is no residual event to test. Failure then requires (6) even for $N=W=1$, which already tests the two speeds. For example if $\Delta=1$ and on each orbit with $c_i<C$ the unit-speed launches all succeed from sufficiently large inputs, or the speed-$b$ launches do so on the preceding orbit, the whole label meets. More generally, exclusion of both alternatives on a single residue class proves the full meeting assertion on that label. The final identification uses the unequal-time construction of [PhaseBridge](PhaseBridge.md), not a count of corrected phases.

## 2. A narrow time interval after release

Use the PhaseBridge placement on the chosen arithmetic progression of heights. For every sufficiently large such height a failure to meet gives a trajectory missing the early table. By LaunchRectangles, Sections 3–4, in each block $j=N+2,\ldots,3$ let $p_j$ be its normalized depth phase after the last hold, $i$ the index of that orbit, $t_*$ the held input clock and $q=j+v_i$. Then
$$
       jQ<t_*<qQ,\qquad
       p=\sigma^{qQ}p_j,\qquad w(qQ)>Q/b^2 .                        \tag{7}
$$
Here $w$ denotes the physical depth. The phases $p$ give the first row of (6), in chronological order under $\Phi$ after restricting to a common subsequence.

If $t_*\le(q-1)Q$ then $v_i\ge2$. In that case (5) is forced as shown below. Otherwise
$$
                        (q-1)Q<t_*<(q-1)Q+R+h^3 .                   \tag{8}
$$
Indeed, if the second inequality fails, remove $(q-1)Q+R$ in time on the last nonnegative portion after the reset through clock $qQ$. The coefficient is exactly $C+j-(q-1)-1=c_i$ and the entry is $O_b(h)$ from the reset or a sign change. All clocks after the removal are at least $h^3$ and the shift preserves the orbit. [ExactFloor, (2)](../comparison/ExactFloor.md) gives $w(qQ)=O_b(h)$, contradicting (7).

## 3. The earlier alternative

If $t_*\le(q-1)Q$, start at $(q-1)Q$ after any hold on that clock. Subtract this prefix in time to obtain the signed rule at $c_i+1$, with $dQ$ clocks left. At a negative last input one would have the physical cost $s(P)$ instead of $q-1+s(dQ)$. Such an input is already excluded on a failing path since the arrival would be small. Thus one may require a nonnegative last input in the residual test. At all earlier inputs the clock digits add exactly. Both signed lower bounds follow from LaunchRectangles.

The input must be below $(v_i-1)Q$. Otherwise remove this additional spatial prefix, giving coefficient $C$. On the portion before the intended target $dQ$ the spatial digits add and the remaining spatial target is $(d-v_i+1)Q$ if positive. The common launch and wait of LaunchRectangles, Section 4, give attainment of $dQ$ by its clock. A target already reached needs no launch. After a hit the reverse estimate gives depth at least $dQ-O_b(h)$ at the deadline. This is an admissible exit, which is impossible. In fact the offset into block $j-1$ exceeds $(\Delta+j+1)Q$ by (9) there, so the actual terminal depth is below $(b-\Delta-j-1)Q\le(d-2)Q$. This proves (5).

## 4. Reading the fast launches before the hold

Work under (8). Let $w_0$ be the depth at $(q-1)Q$ after any hold at that clock, on the path leading to the specified hold. We have
$$
                                w_0>P-2Q .                         \tag{9}
$$
After removing $(q-1)Q$ in time, the coefficient is $c_i+1\le C$. On any last nonnegative portion reaching the tentative hit within $R+h^3+1$ steps use (6) of FastDelay for the orbit of that portion, with parameter $0.95 b^2$. The same upper estimate holds for coefficients below the first fast coefficient. An input at most $P-2Q$ or a fresh crossing gives on taking a limit
$$
       V_r(1)-V_r(1-2/b)\le V_r(1/b),\qquad
                                r^{b-2}(1+r)\le1 .
$$
This is impossible since $-\log r\le\log b/(0.95 b^2)$ and $b\ge128$. In particular there is no intervening hold, and the phase of this portion at clock $t$ in the original block is $\sigma^{t-1}p_j$. It lies on the preceding rotation orbit after normalization.

For every $0\le k<K_i$ take
$$
              T=(q-2)Q+kR,\qquad Z=(J_i+k)Q,\qquad
                                    z=w(T)-Z .
$$
Use the depth after a hold if necessary. At first consider only the last nonnegative portion over $Z$ through the observation (9), after the last earlier hold if one occurs. On subtracting $T$ in time and $Z$ in space, its coefficient is
$$
                   C+j-(q-2)-k+J_i+k=g_{i-1}.
$$
The two prefix sums are exact up to the observation. Its final height at the translated deadline $(b-k)R$ belongs to
$$
          \big((b-J_i-k-2)Q,\ (b-J_i-k)Q\big).                     \tag{10}
$$
By (3) the lower endpoint is greater than $(2+0.30b)Q$. The upper endpoint is at most $(b-k-1)Q$. In particular $b-k\ge3$.

Use FastDelay, (4), on orbit $i-1$, with $S=R$ and $B=Q$. Hypothesis (1) implies its coefficient bound on every orbit. An entry at most $Q/20$ gives either a position below (10) or one above it. This excludes any intervening hold and any new crossing over $Z$, since resets and crossings enter at $O_b(h)$. Thus the actual $z>Q/20$ at the translated clock zero stays on the ordinary comparison all the way to (10). The uniform high estimate in FastDelay excludes success for this launch.

Finally its normalized parameter equals the earlier physical depth phase at $T$, since both prefixes are congruent to their digit sums modulo $D$. It is therefore
$$
                     \sigma^{(q-2)Q+kR-1}p_j
                          =\sigma^{\,kR-2Q-1}p .
$$
This is the second row of (6). Choose a common subsequence with fixed initial phase, possible by finiteness, and use $Q/20\to\infty$ for the mark assertion. This proves the theorem. $\square$

The [checks](verify_both_speeds.py) include the preceding orbit correction, the time translations at the final partial cell and the simultaneous test ranges. The criterion leaves the exceptional launch problem open.
