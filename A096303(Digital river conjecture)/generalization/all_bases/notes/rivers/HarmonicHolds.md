# Repeated holds and the first exit across a whole physical block

Use the hypotheses of [HarmonicRuns](HarmonicRuns.md). Write
$$
       D=b-1,\quad P=b^h,\quad Q=P/b,\quad H=Dh,\quad
       K=(\Xi+\Lambda)b/\log b,\qquad T_d(x)=x+s_b(x)+d .
$$
Take the physical drift $d=P-H-A$ with $A=C+j$, $j\ge0$, where $C$ is the raised coefficient of the full negative stable lift of the label. Start at an integer $0\le x<P$ on this label, with stable phase $x+d\bmod D$. Write
$$
                  y_0=P-1-x,\qquad z=j/K,\qquad u=y_0/(KQ).
$$
A hold is the step on which the depth reaches the end of a row, the clock stays fixed and $P$ is removed from the tentative depth. Let $n_{\rm out}$ be the number of steps up to the first position at least $P^2$ and $x_{\rm out}$ its excess over $P^2$.

First take $u=o(1)$ and
$$
      z=H_k+\frac{\lambda}{k+1},\qquad
             H_k=\sum_{l=1}^k\frac1l,\quad k\ge1,                    \tag{1}
$$
where the integer $k$ stays bounded and $\lambda$ stays in a compact subinterval of $(0,1)$. As throughout this note the error convention is to take the upper limit in the height first at the given base, then send $b$ to infinity.

**Theorem.** The path uses exactly $k$ holds. At the $i$th held input clock $t_i$,
$$
       \frac{t_i}{KQ}=z-H_{k-i}-\frac{\lambda}{k-i+1}+o(1)
                  \quad(1\le i\le k),\qquad H_0=0 .                 \tag{2}
$$
At the exit
$$
             \boxed{\quad n_{\rm out}=P+k,\qquad
                     x_{\rm out}/(KQ)=z-\lambda+o(1).\quad}          \tag{3}
$$
For $u\to\infty$ there is one additional initial hold at clock $o(KQ)$, with the same subsequent normalized times and the same normalized exit. Thus $n_{\rm out}=P+k+1$ in this case. Both conclusions are away from the endpoints in (1).

There is a version covering intermediate positions as well. Let $\Phi$ be (1) of [HarmonicBound](../comparison/HarmonicBound.md). Define
$$
                     \rho=\Phi(z+u),\qquad z'=z-\rho .
$$
For (1) the possible $z'$ are between $H_{k-1}+\lambda/k$ and $H_k+\lambda/(k+1)$. Hence the only harmonic value possible in this interval is $H_k$. Away from it, choose $l=k-1$ or $k$ and $0<\lambda'<1$ by
$$
                        z'=H_l+\lambda'/(l+1).
$$
Then
$$
         n_{\rm out}=P+1+l,\qquad
                    x_{\rm out}/(KQ)=z-\lambda'+o(1) .              \tag{4}
$$
Here and below “away” means separation by a fixed positive amount. Equivalently, the change in the number of holds is confined to a vanishing neighborhood of the single depth
$$
                   u_*(z)=\Phi^{-1}\big(\lambda/(k+1)\big)-z .      \tag{5}
$$
The inverse is on $[1,\infty)$. The smaller depth gives the smaller number of holds. As $\lambda$ is separated from zero and one, $u_*$ is bounded above and away from zero. The claim concerns the true first exit at a single drift. It does not identify the classes of points with different hold counts.

## 1. Starting at a reset

At clock $t$ use the physical position $(t+1)P-1-y$. With $F(y)=y+s_b(y)$ on nonnegative integers the tentative update is
$$
       Y=\begin{cases}
           F(y)+A-s_b(t),& y\ge0,\\
           y+H+A-s_b(t+1)-s_b(-1-y),& y<0 .
          \end{cases}
$$
As in [RaisedCoefficient, (3)](../rivers/RaisedCoefficient.md), take $y'=Y-P$ and keep $t$ on a hold $Y\ge P$, otherwise put $y'=Y$ and advance $t$. The negative formula is used for physical inputs before $P^2$. If necessary it may be continued for the single final comparison step at $t=P-1$, whether or not the physical path has already exited. On all fresh negative portions $-1-y=O_b(h)$ by the reversed bound of RaisedCoefficient and [AnyStride](../comparison/AnyStride.md). A new nonnegative portion starts at $O_b(h)$ unless it is the original input. All normalized phases advance by doubling on every actual step and stay in the prescribed cycle.

Suppose a hold has just occurred at $t=O(KQ)$. Set $m=\lfloor t/Q\rfloor$, so $m=O(K)=o(b)$, and
$$
                         w=z-t/(KQ).
$$
We will use $w$ in a compact subinterval of $(0,\infty)$, separated from one. Remove $mQ$ from time. This gives coefficient $A-m$, including the signed lower rule through the cells before the end, with the usual possible positive boost on negative inputs. There is no change of the nonnegative rule up to the last input. The parameter $(A-m-a_0)/K$ equals $w+o(1)$.

**If $w>1$**, the time to the next hold, measured from $t$, is
$$
                              KQ(\Phi(w)+o(1)).                     \tag{6}
$$
The lower bound on the duration follows by [HarmonicBound](../comparison/HarmonicBound.md) from any nonnegative portion after the reset, with at most $Q$ clocks lost by rounding the origin down. In particular there is no further hold by $(m+1)Q$. For an upper bound start the lower comparison at $(m+1)Q$ with coefficient $A-m-1$. An initial deficit from a fresh fall has magnitude at most $H+o_h(h)$, by complementing the whole clock below $P$ as in RaisedCoefficient. If necessary the signed step at this cut or the next one returns to a nonnegative input, since the gains while negative are $H-O_b(\log h)$. Apply [HarmonicPassage, (7)](../comparison/HarmonicPassage.md) at this new origin. It is valid for arbitrary nonnegative height at clock zero through two. If the target is not reached earlier, the comparison remains within the original time range since the estimate is $O(KQ)=o(P)$. Letting the auxiliary margins in that proof decrease yields the matching bound. The one step from an input to a tentative hit has negligible normalized cost.

**If $w<1$**, suppose also $t\gg KQ$. There is no further hold before the physical exit. In fact in the coordinates from $mQ$, the argument of [HarmonicBound, Section 3](../comparison/HarmonicBound.md) uses levels $1/b$ through $(b-1)/b$ from a fresh polynomial entry. Its proof gives a lower time bound $(b-2)Q-o_h(P)$ at fixed large base, whereas at most $(b-m)Q$ clocks remain and $m\to\infty$ with $b$. The same holds after any fresh entry. This excludes a further hold.

Let $y(P)$ denote the comparison value on the ordinary advance to clock $P$. We have
$$
             P-(m+1)Q-O_b(h)\le y(P)\le P-mQ+O_b(h).                \tag{7}
$$
For the lower bound use the cut at $(m+1)Q$ with its negative recovery as above. The remaining target is $(b-m-1)Q$ in position and time. The coefficient $A-m-1$ is at least $C$ since $w$ is bounded away from zero. The simple-level lower comparison of [FasterMargin](../comparison/FasterMargin.md) applies after the short count initialization in RaisedCoefficient, Section 2. This gives attainment by the stated deadline, or an earlier hold. The chronological comparison here uses $|1-(A-m-1)|\le b/5$ for large bases. A loss from the attained level before the deadline leaves a deficit $O_b(h)$ by complementing position and time below that level as in [LowerTerminal, Section 1](../comparison/LowerTerminal.md). Indeed the true depth is then positive, so no physical boost is needed.

For the upper bound on $y(P)$ use the last nonnegative portion with time origin $mQ$. The coefficient is $A-m$ with increment below $(1-\epsilon)K$ over $a_0$ for some fixed $\epsilon>0$. The first condition for [LogarithmicError, Section 1](../comparison/LogarithmicError.md) at speed one follows from HarmonicRuns, Section 1. For the second condition take a terminal clock fraction $1-b^{-r}$ with $r$ fixed at this base and so large that the excess coefficient $A-m+1-Dr$ is below the first exact macroscopic threshold. This proves the upper bound with entry height $O_b(h)$. The constants can be uniform over the finitely many coefficients at fixed base.

The positive lower bound in (7) also verifies the comparison at the last input. An earlier physical exit at clock $P-1$ with negative depth would have only $O_b(h)$ magnitude and the extended single comparison step would still have magnitude $O_b(h)$. No earlier clock can give a physical exit in the stated chart. Thus the exit is at the advance to $P$, and
$$
                 mQ-O_b(h)\le x_{\rm out}\le(m+1)Q+O_b(h).
$$
The term $-1$ in the physical coordinate is included in the errors.

## 2. Counting the holds

For bounded $u$, the first held input satisfies $t_1/(KQ)=\Phi(z+u)+o(1)$ by HarmonicPassage. The initial signed comparison is admissible also for small $y_0$, and no physical exit can precede this time. For $u\to\infty$ subtract the pivot $\lfloor M K\rfloor Q$ in position for any fixed large $M$. Its excess starts above $Q$, so the ordinary lower comparison at the new coefficient forces a hit in at most $KQ(\Phi(z+M)+o(1))$ clocks. Now let $M\to\infty$. This proves the same formula also when the normalized depth is unbounded, by subsequences.

The identity underlying the subsequent steps is
$$
        w=H_r+\lambda'/(r+1)
            \quad\Longrightarrow\quad
        w-\Phi(w)=H_{r-1}+\lambda'/r
                           \qquad(r\ge1,\quad0<\lambda'<1).         \tag{8}
$$
Thus the normalized coefficient remaining after the first hold is $z'+o(1)$. If $z'$ is separated from $H_k$, then $\lambda'$ stays away from zero and one. Formula (6) and then (8) can be applied $l$ times. Each time the harmonic index decreases by one and the fraction $\lambda'$ stays fixed, up to vanishing errors. The number of uses is bounded. The final value is $\lambda'+o(1)$, and the normalized time then is $z-\lambda'+o(1)$, bounded below by $z-1>0$ with fixed slack. Apply the second case of Section 1 and (7). There are exactly $P$ ordinary advances and $1+l$ holds. This proves (4), including the cases $u=o(1)$ and $u\to\infty$, and gives (2)–(3) by iteration. The separating value (5) follows by strict decrease of $\Phi$ above one. $\square$

## 3. Several successive blocks

In an actual placement with successive coefficients $C+j,C+j-1,\ldots$ the conclusions can be applied repeatedly as long as (1) stays in one closed subinterval of $(H_k,H_{k+1})$. This is possible with a number of blocks proportional to $K$, since $K=o(b)$ and the prefixes in units of $P^2$ can be consecutive without a carry. If the entrance of the first block is away from (5), then the next entrance is $O(KQ)=o(P)$ in the physical position, hence its normalized depth tends to infinity. Every further block in the stretch has **exactly $P+k+1$ steps** with
$$
             x_{\rm out}/(KQ)=z-\lambda+o(1)
                    \quad\text{at its own }z=j/K .
$$
The error here is uniform, not added over the number of blocks. Indeed for $0\le x\le P/2$ the proof for unbounded depth is uniform. Each exit lies again below $P/2$. The incoming shifted phase at an actual boundary is preserved by the local change of drift, so there is no new assumption on the label at each step.

In particular, if a prescribed path fails to enter the left half of the next block anywhere along that stretch, its entrance in **every** preceding block of the stretch satisfies
$$
                         (P-1-x)/(KQ)=u_*(z)+o(1).
$$
An initial offset in $[P,P+H+O_b(1)]$ gives the same case as $u=o(1)$ by the signed calculation. Its initial negative depth recovers within two steps, each gaining at least $H-O_b(1+\log h)$ while still negative. The delayed start fits the allowed 30 clocks of HarmonicPassage. The bounds in this paragraph only need the usual physical entry allowance $P+H+O_b(1)$.

For comparison, in [HarmonicRuns](HarmonicRuns.md) at $0<z<1$ the exceptional depth is $\Phi^{-1}(z)-z$. In each higher interval $(H_k,H_{k+1})$ formula (5) replaces $z$ inside the inverse by $z-H_k$. These are necessary conditions for persistence. No separation of actual trajectories at the transition itself is asserted.

The [rational checks](verify_harmonic_holds.py) test the preservation of $\lambda$ across all the segments, the separating depths on both sides, and the conversion from clock increments to ordinary steps.
