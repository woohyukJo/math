# Lifting a launch by a power at every scale

Let $b$ be sufficiently large, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$. Fix a minimal rotation orbit $\mathcal P$ of a nonzero stable doubling cycle modulo $D$ as in [FirstUnitCoefficient](FirstUnitCoefficient.md). Use its first exact unit coefficient $c$. At coefficient $a$ a launch at clock $i$ and position $v$ has the rule
$$
        x'=F(x)+a-s(t),\qquad x(i)=v,\qquad
                     x(t)-t+a-1\equiv2^t p\pmod D,\quad p\in\mathcal P .
$$
An ordinary launch uses nonnegative inputs and stops on a negative output. Call an ordinary launch at $c$ successful if it continues forever and $x(t)/t\to1$. At the fixed base, negligible sets are as in [LocalLaunches](LocalLaunches.md). In particular on every sequence of intervals of length $L\to\infty$ with $\log(2+\max I)=o(L)$ they have size $o(L)$.

**Theorem (hand proof).** Fix the starting clock $i$ and phase parameter $p$. Apart from a negligible set of permitted positions $v$ at $a=c+1$, the ordinary launch continues forever. There is a fixed $C_i$ such that at **every** power $Q=b^n\ge C_i(1+v)$, simultaneously,
$$
 \begin{split}
       x(t)&\ge t-Q-O_b(n^3) \qquad (Q\le t\le bQ),\\
       x(dQ)&\ge(d-1)Q-O_b(n^3)\qquad(2\le d\le b).
 \end{split}                                                       \tag{1}
$$
In this note constants may also depend on the fixed starting clock. In particular
$$
 \boxed{\quad
     \liminf_{n\to\infty}\frac{x(b^n)}{b^n}\ge1-\frac1b,\qquad
     \liminf_{t\to\infty}\frac{x(t)}{t}\ge\frac{b-1}{2b-1}.
       \quad}                                                      \tag{2}
$$
The exceptional set is taken **once**, over starting heights. These are lower bounds. They neither give an error $o(t)$ at fixed base nor assert unit speed at $c+1$. The result needs no tracked path at $c+1$ and allows all the tags at $c$ to have early hits.

## 1. Simultaneous successful starts at the lower coefficient

More generally fix an integer $k\ge1$. For all but negligible $v$ in the indicated progression at $c+k$, **every** prefix $Y$ of the following form gives a successful launch at $c$ from $Y+v$ at clock $i$:
$$
       Y=zQ,\qquad Q\text{ a power of }b,\quad
                    s(z)=k,\qquad Q\ge C_{i,k}(1+v).                \tag{3}
$$
The shifts preserve the parameter $p$ since $Y\equiv k\bmod D$. No upper bound on the length of $z$ is needed.

Here are details extending the moving prefix argument of [OneGapSparse, Section 2](OneGapSparse.md). For a fixed number of ordinary steps on positive offsets $v$ tending to infinity, the offsets above $Y$ evolve by $F(v)+k+c-s(t)$, independently of the prefix whenever $Q\ge 3(1+v)$. The changes over these steps are $O_{b,k}(1+\log(2+v))$ with a constant also depending on the number of steps.

First work at clock two. For a miss tag $p$, the entire tail of the required progression at clock one succeeds by [RecordLaunches, Section 2](RecordLaunches.md). Its images from one update provide successful offsets at clock two. For an early record $(\tau,w)$ at $p$, let $X$ increase through the positive integers $X\equiv-k\bmod D$. Use RecordLaunches, Section 3, at signed order $(Y+X)/D$. For $Q\ge3(1+X)$ and large $X$, on removing $Y$ from the ordinary positive deficits there the calculation is
$$
 \begin{gathered}
       V_0=X-2-c-F(w)-s(\tau-1),\\
       V_{j+1}=F(V_j)+k-c-s(\tau-2-j)\quad(0\le j<\tau-1),\qquad
                            V_\tau=F(V_{\tau-1})+k,\\
       R=V_\tau-X+1-c,\qquad
             \Phi(X)=X+c-3-F(\max(0,R)).
 \end{gathered}                                                     \tag{4}
$$
Every $V_j$ is $X+O_b(1+\log X)$ with the fixed data understood. The digit computations are thus independent of $Y$, since the prefix adds exactly $k$ to each digit sum. For $R\ge0$ the actual input at clock two is $Y+\Phi(X)$ and is successful by that note. The signed order is large enough simultaneously in (3), and $\log X=O(\log(Y+X))$ gives the required error bound in its (3). The discarded sign condition fails on a negligible set by LocalLaunches, Section 1. The congruence of $X$ in this calculation is necessary even for $k=1$.

Both families of successful offsets are of the types in (2) of LocalLaunches. They are in the required phase progression by the transfer identity. For clarity, the rule for a negative $R$ in (4) can be replaced by subtracting $F_+(R)$ there, because those inputs are discarded. By the image-gap statement of that note, as the fixed distance allowance tends to infinity, the upper fraction of offsets farther than this distance from all marked successful values tends to zero. Large $v$ within a fixed distance of an image use $X\le 2v$. Enlarge $C_{2,k}$ so that all their successful prefixes include those in (3).

For each fixed distance, the nearby-start argument in LocalLaunches gives agreement with every such nearby offset in the same progression, outside an upper fraction tending to zero with the allowed number of steps. This uses the local digit law of [LocalDigits](../rivers/LocalDigits.md) on the offsets alone, with the prescribed additive terms. The same finite computation works for all prefixes in (3). We take the interval length limit first, then increase the number of steps and then the distance. This proves (3) at clock two. For earlier fixed clocks use preimages under the finite updates, and for later ones use one-step images, the gap estimate and nearby starts successively. Each change of clock requires at most a fixed increase of $C_{i,k}$, by the offset size estimate above. The proof applies separately on both kinds of interval in LocalLaunches.

## 2. A lower bound uniform in the start of a successful path

If $y$ is successful at $c$, already present at a large clock $t$, then
$$
                       y(t)\ge t-O_b((1+\log t)^3).                 \tag{5}
$$
In particular the constant is independent of the initial height and clock. We only need a one-sided estimate. [AlignedDeficits](AlignedDeficits.md) gives a smaller two-sided error for fixed continuing paths.

We first prove the bound at powers $B=b^j$ already in the path. A gap $B-y(B)\ge K j^3$ with $K$ sufficiently large delays any crossing of $B$ on $[B,bB]$ by at least $K j^2/C_b$ and gives a fresh excess of size at most $C_b j$. These follow from the one-step bound below $B$. The nonnegative portions above $B$, with both origins moved by $B$, have the exact rule at $c$ while the position is below $bB$. The phase rotation preserves $\mathcal P$. Apply [FirstUnitCoefficient, (5)](FirstUnitCoefficient.md) with exponent $j$ and $K$ larger than the required constant times $C_b^3$. Each such peak is at most
$$
                       3(c-a_0) B+O_b(j),
$$
where $a_0$ is the ordered threshold of the full cycle and $3(c-a_0)=o_b(b)$. This prevents the hit of $bB$ and leaves a gap at least $bB/2$ at that clock. Repeating contradicts success. This proves the bound at powers.

For the other clocks use a mesh $S=b^r$, the least power at least $K'j^3$ for a sufficiently large constant $K'$. Consider aligned points $I=qS$ in $[B,bB]$ from which the path is present. A gap of at least $S/2$ at any such point propagates to the next point through $bB$. Indeed a crossing of $I$ is delayed by at least $S/(2C_b j)$ and has height at most $C_b j$ above it. On excesses over $I$ in this next cell the local coefficient is again $c$, since both prefixes $q$ add without carry up to the next target. FirstUnitCoefficient, (5), now at exponent $r-1$, bounds these excesses by $3(c-a_0) S/b+O_b(j)<S/2$, since $K'$ can be chosen sufficiently large. The bound at $bB$ precludes such a gap by taking $K'$ also larger than $4K$.

Finally suppose $B\le t<bB$ and $y(t)<t-2S$. Set $I_0=S\lfloor t/S\rfloor$. The gap to $I_0$ at time $t$ exceeds $S$, even if the path only starts inside this cell. Any crossing between $t$ and $I_0+S$ thus has excess at most $C_b j$ and local clock at least $S/(C_b j)$. The same delayed estimate puts the excess at $I_0+S$ below $S/2$, giving the forbidden gap there. This proves (5).

## 3. Back to the raised coefficient

Take a position $v$ given by (3) at $k=1$, and a power $Q$ allowed there. From the given clock $i$ up to the first attainment of $(b-1)Q$, as long as $x$ remains nonnegative the solution at $c$ launched from $Q+v$ is exactly
$$
                                  y(t)=Q+x(t).                      \tag{6}
$$
This is because $s(Q+x)=1+s(x)$ for $0\le x<(b-1)Q$. It follows also at the first output outside that interval. Until attainment, (5) gives the first line of (1).

Here is a retention bound used at and beyond an attainment. At the fixed base a trajectory starting at or above an integer $Z$ of order $Q$ cannot lose a fixed positive fraction of $Q$ below $Z$ through clocks $O_b(Q)$. Indeed choose a power $W$ larger than the horizon and $2Z+2$, of order $Q$. While the position is below $W$ use the complement $W-1-x$ with decreasing clock $W-1-t$ and coefficient $-c-1$. If the position falls below $W$ from above, the new deficit is $O_b(\log Q)$ by the clock cost. [AnyStride, (2)](AnyStride.md) gives the assertion by first crossing. At $Z=(b-1)Q$ and horizon $bQ$ the error can be reduced to $O_b(n)$. On a fall the deficit $Z-1-x$ is at most $Dn+O_b(1)$. While this deficit is below $Q$, the digit sums of $Z-1$ and $bQ-1$ differ by one and both complements are exact. The reversed coefficient is $-c$, so AnyStride gives the sharper bound. This proves (1) after attainment too.

There is no loss of sign. For large $v$ take the first allowed power $Q_0=O_b(v)$ and use the first retention bound with $Z=v$ through $bQ_0$. This also gives $x(bQ_0)\ge(b-1)Q_0-O_b((\log Q_0)^3)$ by the preceding argument. Induct over subsequent allowed powers. At $Q$ the preceding power has supplied $x(Q)\ge(1-1/b)Q-O_b(n^3)$, so the same retention argument prevents a first negative output through $bQ$. We can discard bounded $v$ throughout. This proves (1) and the power bound of (2).

On $[Q,bQ]$ the last argument and (1) together give
$$
                x(t)\ge\max\{(1-1/b)Q,t-Q\}-o(Q).
$$
The smallest ratio of this maximum to $t$ occurs at $t=(2-1/b)Q$. This proves the last assertion. $\square$

[The checks](verify_power_lift.py) compare the two recursions through first passage, the complement signs, the uniform prefix formula and the minimization. The exclusion of short deficits in an actual terminal chain uses the same lift in [TerminalLaunches](TerminalLaunches.md).
