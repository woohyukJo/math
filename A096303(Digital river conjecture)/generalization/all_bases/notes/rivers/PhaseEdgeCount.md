# A phase-dependent upper bound from the last phase below one half

Take a sufficiently large base $b$, $D=b-1=2^\alpha m$, $m$ odd. Let $\mathcal R$ be a nonzero label of length $\ell$ and consider the uniform measure $\mu$ on the negative stable lift divided by $D$. Define
$$
 \lambda=\max\{x<1/2:x\in\operatorname{supp}\mu\},\qquad
 U=\sup_z\int\{z+x\}\,d\mu(x),\qquad
 \delta_0=U+\lambda-1,\quad
 \delta=\delta_0+\frac{\log(2\gcd(b,\ell))+\log\log b}{\log b}.
$$
We have $1/4\le\lambda<1/2$ and $\delta_0\ge0$ as in [GapRows](GapRows.md). The $\lambda$ in this note is a single phase, distinct from the all-depth threshold $\Lambda(\mu)$.

**Theorem.** For every $\delta$ below an absolute positive constant, at every nonnegative drift $e$,
$$
 N_e(\mathcal R)\le\ell(1+O(\delta)).
$$
For every fixed $0<\gamma<1$, at all sufficiently large $k$ depending on $b,\gamma$, the number of first exit positions at $b^k$ from all starts below $b^{k-1}$ on this label satisfies
$$
             B_{e,k}(\mathcal R)\le
                \ell\left(1+O\left(\frac{\delta}{1-\gamma}\right)\right)
                    \qquad (0\le e\le k^\gamma).
$$
The constants in the two bounds are absolute. These are **unconditional** estimates on the specified parameter range. In particular for fixed cycle data with $\delta_0=0$, each bound eventually gives at most $\ell$ by integrality, even for a nonuniform cycle. This does not imply one class on the label.

## 1. The changed entrance bound

We use the construction of [NearPhaseCount](NearPhaseCount.md) with [WitnessTransport](../comparison/WitnessTransport.md). Its earlier parameter uses $1/2$ instead of $\lambda$ in $\delta_0$. The only need for this particular endpoint in the entrance argument is the coefficient sufficient for a crossing near speed $b$ in the following block. We replace it using Section 2 of [TwoStates](../comparison/TwoStates.md), which requires no gap hypothesis in that section.

Use the same notation $a_0,C,\Delta$ as in [RaisedCoefficient](RaisedCoefficient.md). Write $L=\log b$, $d=\gcd(b,\ell)$, $\omega=1-U-a_0/b$. For small $\delta$ we have
$$
              \omega\ge1/4-\delta-1/5>1/25
$$
by $|a_0|\le b/5$. If no orbit is active the exceptional blocks are excluded as in LinearExits. Otherwise take the reference $A$ of WitnessTransport, Section 3, so $a_0\le A\le C$ and for every orbit used by an exceptional repetition
$$
               0\le v_j=A-c_j\le 2+(d-1)\lceil\log_2 b\rceil .
$$
In particular the repetition in block three must be strictly after $3Q$ and before $(5+(d-1)\lceil\log_2 b\rceil)Q$, with $P=b^h$, $Q=P/b$.

Set $\beta=\lambda-A/b$, $\epsilon=100\delta$, taking $\delta<10^{-6}$ for definiteness. In a failure use $w$ for the terminal depth of block four, hence the initial depth in block three. We claim
$$
                            |w/P-\beta|\le\epsilon . \tag{1}
$$
For the lower bound the exclusion parameter at height fraction $\beta-\epsilon$ in block three is
$$
                1-U-(A+3)/b-\beta+\epsilon
                        =\epsilon-\delta_0-3/b\ge\epsilon/2.
$$
By [SpeedEnvelope, (9)](../comparison/SpeedEnvelope.md) the time exclusion in units of $Q$ exceeds $5+(d-1)\lceil\log_2 b\rceil$, since $\lambda_0\ge L/2$ there and $\delta L\ge\log(2d)+\log L$. This proves the lower bound just as in NearPhaseCount.

For the upper bound, put $l=D\lambda$ and $j=l+30-(A+3)$. Here $\beta\in[1/20,7/10]$ so $1\le j<b$ and $j=\beta b+O(1)$. If $w/P\ge\beta+\epsilon$, start above $jQ$ and subtract this spatial pivot. Through the hit of $P$ the excess has exact coefficient $l+30$ and remains on the same cycle by $jQ\equiv j\bmod D$. By TwoStates, Section 2, the excess cannot go negative before a hit of $(b-j)Q$. At its deadline $(b-j)Q/b$ the deficit is at most $20b$ if there has not been a hit. In that case the next update gains more than $20b$ for sufficiently large $h$, since the position is just below a fixed single-digit multiple of $Q$ and the clock cost at that deadline is at most $D$. Thus the repetition occurs by $(b-j)Q/b+1$, contradicting the required delay past $3Q$. This proves (1).

## 2. Counting

For clarity, the small change in the range of $\beta$ still allows the two estimates of NearPhaseCount, Section 2. At the first low cut $a$ in its second-layer count, if $a\ge(\beta-2\epsilon)b$, the number of preceding high records is at least $b/30$ for large $b$. This exceeds $K+1$ for $K=\lfloor\lfloor b\omega/100\rfloor/20\rfloor$ of [LinearClasses](LinearClasses.md). The upper bound $a\le(\beta+\epsilon)b+3$ is unchanged. Therefore the feasible index count is $O(\epsilon b)$ per such terminating component. If $a<(\beta-2\epsilon)b$, the translated endpoint still has height at least $\epsilon bQ$ and deficit at least $bQ/5$, by $\beta\le7/10$ and $v_j=o(\epsilon b)$. The lower-layer charge across the different horizons thus still costs $O(\epsilon^{-1}Z_1)$. All uses of $K\gg b$ are uniform by $\omega>1/25$.

Consequently the upper mean of the exceptional list size at this label is $O(\ell(\epsilon b+\epsilon^{-1}))=O(\ell\delta b)$. The earlier list of at most $\ell$ positions fits the same bound. Now apply the averaging over at least $b/100$ lengths from [RadixCount](RadixCount.md) with the change of reference from [LowerTerminal](../comparison/LowerTerminal.md). The permanent bound follows as in NearPhaseCount. The band of exponents and the second child argument of [LinearExits, Section 2](LinearExits.md) give the claimed first-exit bound. $\square$

## 3. Testing the zero-error angular condition

Write the support in increasing order, $x_1<\cdots<x_\ell$, and let $x_j=\lambda$. At the translate just before the wrap at $x_i$ the mean fractional part is
$$
                1-x_i+\int x\,d\mu(x)-(\ell-i)/\ell .
$$
The integral equals $(\ell-j)/\ell$ by doubling invariance. Thus $\delta_0=0$ if and only if
$$
                     x_i-\lambda\ \ge\ (i-j)/\ell
                              \qquad (1\le i\le\ell). \tag{2}
$$
For example, the cycle with support $2^i/(2^\ell-1)$ for $0\le i<\ell$ satisfies (2) exactly for $4\le\ell\le7$. Indeed $\lambda=2^{\ell-2}/(2^\ell-1)$. The last point requires $\lambda\ge1/\ell$, which holds precisely from $\ell=4$ onwards. The point just below $\lambda$ requires $\lambda/2\le1/\ell$, which holds through $\ell=7$. That condition also suffices for all the earlier points since each of their gaps is at most $\lambda/2$. These are families of labels as the base ranges over multiples of their denominator plus one, with the negative lift as specified above.

More generally the two integer bounds are at most $\ell$ on every family with $\ell\delta\to0$ at fixed $\gamma$. The [rational checks](../comparison/verify_two_states.py) test (2) and the cost at the spatial pivot.
