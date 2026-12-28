# Reading the last ordinary inputs backwards

**Status.** A necessary test for a fast failure at fixed $b\ge128$. Under the common exit and coefficient assumptions of [BinaryReturns](BinaryReturns.md), this eliminates every exceptional label there. The test uses the order of the phases in the last clocks. It also applies under the wider hypotheses of [VariableHeights](VariableHeights.md).

Write $D=b-1$, $s=s_b$, $F(x)=x+s(x)$. On a nonzero stable doubling cycle modulo $D$ let $\sigma$ denote doubling, $\ell=Gu$ its period with $G\mid b^\infty$ and $(u,b)=1$, and $\mathcal P_j$ the orbits of $\sigma^G$ numbered in doubling order. Use representatives between $1$ and $D-1$. In the physical application the cycle is the negative stable lift. Write $L$ for its largest representative below $D/2$ and $g_i$ for the first speed-$b$ coefficient on orbit $i$. Take the exact finite-peak thresholds $c_i$ of VariableHeights and assume $4\le g_i-c_i\le0.60b$ on the orbits being tested.

## 1. Only two tests per orbit

Fix $j$ and put $\gamma=g_{j+1}$. A zero lead at coefficient $a$ means a first hit **exactly** at the deadline $T=b^h$ of the target $bT$ in
$$
                x(t+1)=F(x(t))+a-s(t),\qquad
                          x(t)-t+a-1\equiv d_t\bmod D .             \tag{1}
$$
The phases obey $d_{t+1}=\sigma d_t$. In the last inputs the rule is ordinary even for a signed start as in [NextFastTable](../comparison/NextFastTable.md). For a fixed number of preceding steps this follows from the one-step bound $O_b(h)$ and the exponential size of the target.

**Lemma.** If the passage test of [LastReset](../comparison/LastReset.md) fails on $\mathcal P_{j+1}$, then for **at least one** of $a=\gamma,\gamma+1$, every $f\in\mathcal P_j$ must admit a zero lead with $d_{T-1}=f$ at arbitrarily high orders. Here it suffices to test the ordinary final equations of (1). The two coefficients may be obstructed at different phases. When applying (4) of VariableHeights or (3) of BinaryReturns we take the actual string of failed tests on $\mathcal P_{j+1}$ in the proof of the indicated assertion.

Indeed if the stabilized fast list at $\gamma$ has no hits then [FastDelay](../comparison/FastDelay.md) gives success for all large launches. Otherwise NextFastTable constructs the signed list at $\gamma+1$. On either list the permutation argument gives constant multiplicity and at most one record per tag among misses and positive leads combined. The representative condition in NextFastTable is used to exclude a zero lead at **one** tag on each list. Its only required consequences are thus obtained if some preceding phase rules out a zero lead at $\gamma$ and some preceding phase does so at $\gamma+1$. Both lists then have one record per tag, and there is a miss or positive lead at $\gamma$. The rest of [FixedBaseWindows](FixedBaseWindows.md) and [FixedFastTransfer](FixedFastTransfer.md) uses these conclusions, including the common observation from the signed list. The certificate in FixedBaseWindows covers all possible orbit sizes, independently of the representative test. This proves the lemma.

## 2. A finite inverse test

For $r=0,1,\ldots,J$ put $v_r=bT-1-x(T-1-r)$, and $f_r=\sigma^{-r} f$ on the cycle. A zero lead requires
$$
 \begin{split}
   v_r&\ge0,\qquad v_r\equiv a-1+r-f_r\bmod D,\\
   F(v_0)&\le D+a-1,\\
   F(v_r)&=v_{r-1}+D+a+s(r)\qquad(1\le r\le J).                    \tag{2}
 \end{split}
$$
In fact $s(bT-1-v_r)=D(h+1)-s(v_r)$ and $s(T-1-r)=Dh-s(r)$. This test is valid for **any fixed** $J$. If the set of possible deficits empties at one of the steps then this preceding phase is excluded. One does not need to know at what order the list stabilizes.

For short runs there is a simpler form. Assume $6\le a\le L+3$ and $J\le\lfloor b/2\rfloor-2$. We have $v_r<b^2$ since
$$
           v_r\le (r+1)(D+a)+r(r+1)/2<b^2 .
$$
Put $x(t)=bt+b-a+d_t+D m_t$, $\epsilon_t=\lfloor2d_t/D\rfloor$. On the preceding $J$ steps both $t$ and the quotient $\lfloor x(t)/b\rfloor$ are in $[T-b,T)$. Thus [TwoStates, (5)](../comparison/TwoStates.md) reads
$$
       m_{t+1}=m_t+\epsilon_t-k_t,\qquad
                  k_t=\lfloor(b+d_t-a-m_t)/b\rfloor .
$$
Reading backwards from $z=a+m_{t+1}$ with $d=d_t$ and $\epsilon=\epsilon_t$ gives $a+m_t=z-\epsilon+k_t$. Put $w=z-\epsilon$. Then
$$
                    0\le b+d-w-(b+1)k_t\le b-1 .
$$
For $-b\le d-w\le b$ this has **no solution at $d=w$**, and otherwise gives $k_t=\mathbf1_{d>w}$. In particular on the range $1\le z\le D-1$ the inverse rule is
$$
\begin{array}{c|ccc}
 &\text{decrease by one}&\text{impossible}&\text{increase by one}\\ \hline
    2d<D & \text{never}& z=d   & z<d\\
    2d>D & z>d+1      & z=d+1 & \text{never}
\end{array}                                                        \tag{3}
$$
and leaves $z$ unchanged in the remaining cases.

At the last input itself $v_0=a-1-f-Dm_{T-1}$. If $f\ge a$, the only possibility is $m_{T-1}=-1$, and even this requires $2f\ge D+a-1$. Indeed the least nonnegative $v_0=D+a-1-f$ is at least $a$, and its next translate by $D$ has $F$-value $D+2v_0>D+a-1$. If $f<a$, one can have $m_{T-1}=0$, and also $-1$ only when $0<2(a-1-f)\le a-1$. This follows by considering the first two representatives and using $F(D)=2D$. Thus (3) starts with $z=a$ or $a-1$ as specified.

## 3. One zero in the binary period

Assume a failed run covers all $G$ orbits, with (4) of VariableHeights. Suppose $D=(2^\ell-1)y$ and the cycle consists of $-2^j y\bmod D$. Its only low representative is $L=(D-y)/2$. Let $H=(D+L)/2$ immediately precede $L$ and write $\gamma$ for the coefficient assigned to $H$ in that run. Then
$$
                            L-G+1\le\gamma\le L+1 .                 \tag{4}
$$
Indeed the representative $L$ requires its own assigned coefficient at least $L$. Moving forward $G-1$ indices gets to the orbit of $H$, with decrease at most one per index. Since $H>L+2$, the bound at $H$ is $2H-D+1=L+1$.

For either $a=\gamma,\gamma+1$ take $f=H$. If $a=L+2$, the last-input test excludes it. Otherwise $L-G\le z=a-1\le L$. A preceding high representative leaves this $z$ unchanged under (3), and each occurrence of $L$ raises it by one until the next such occurrence is impossible. The distance to the first preceding $L$ is $\ell-1$, and later distances increase by $\ell$. The obstruction is reached by
$$
                J=(G+1)\ell-1\le\ell^2+\ell-1
                                      \le\lfloor b/2\rfloor-2 .
$$
For $\ell\le7$ use $b\ge128$, and for larger $\ell$ use $b\ge2^\ell$ and induction. This contradicts Section 1. No estimate of the number of high phases in a generic cycle is used.

## 4. A cycle of signed powers

Take $D=y(2^q+1)$, $y=1,2$, and the cycle containing $y$. It consists of the distinct representatives $\pm 2^j y$ for $0\le j<q$. We have $L=2^{q-1}y$, and the smallest high representative is $H=D-L=L+y$. All other highs are at least $H+2$. Suppose the run includes the orbit of $H$. By (4) of VariableHeights its assigned coefficient satisfies $H\le\gamma\le L+2$, since $2H-D+1=y+1<6$.

Test $f=H$ at $a=\gamma,\gamma+1$. At $a=H$ the last input is impossible. At $H+1$ the only possibility is $z=H+1$, and at $H+2$ it is $z=H+1$ or $H+2$. Every other representative leaves these values unchanged under (3). At the preceding occurrence of $H$, the value $H+1$ is impossible and $H+2$ is decreased to $H+1$. Thus even the latter is excluded by the second return. We have $2\ell=4q\le\lfloor b/2\rfloor-2$ since $b\ge128$ and $2^q<b$. This again contradicts Section 1.

## 5. A criterion without phase exceptions

For $b\ge128$ define $n_b$ by the choices of $N$ in [BinaryReturns, Sections 2 and 5](BinaryReturns.md). In particular for $128\le b<4096$ use the integer returned by its [interval_length](verify_binary_returns.py), for $4096\le b<65536$ use $\lfloor b/(5\lceil\log_2 b\rceil)\rfloor-2$, and for $b\ge65536$ use $\lceil1.5R^2+24R\rceil$, $R=\lceil\log_2 D\rceil$.

**Theorem.** At every fixed $b\ge128$, any nonzero label satisfying
$$
 \begin{gathered}
          c=\min_i c_i,\qquad 0.22 b\le g_i-c\le0.60b
                                   \quad\text{for every }i,\\
          \max_i c_i\le C\le\min(c+1,\lceil b/3\rceil),
                    \qquad\text{common early exit at }C              \tag{5}
 \end{gathered}
$$
has one meeting class for every physical drift $e\ge0$. This is the common test of [WeightedBridge, Section 1](WeightedBridge.md). The same meeting conclusion holds under (1) of VariableHeights with its width requirement whenever $N\ge n_b$, allowing a larger $\Delta=C-c$.

**Proof.** With $C=c$ in (5) the original rectangle theorem suffices. In the other case the proof of BinaryReturns gives a string of $n_b$ successive failures of the passage test. More explicitly [AdjacentFast, Section 3](../comparison/AdjacentFast.md) uses a target $(b-J_i)Q$ before a full $Q$ clocks have passed. In the notation there $J_i=g_{i-1}-c_i-2\ge\lceil0.22 b\rceil-2>1$ on the tested rows. Hence the extra fast cell in the passage test still leaves time before the observation. For the second assertion use the proof of VariableHeights directly and keep any $n_b$ consecutive indices. In either case the coefficients satisfy (4) of VariableHeights, with the closing edge whenever all indices occur. Section 1 applies at every tested index.

For $b\ge4096$ the arithmetic of BinaryReturns leaves only the families of Sections 3–4. For the finite middle range this uses the [integer period screen](verify_binary_returns.c). In either family $\ell\le2\lceil\log_2 b\rceil\le n_b$, so the preceding proofs apply.

For $128\le b<4096$ the [first screen](verify_backward_phases.py) uses the full preliminary test in BinaryReturns on all 57,180 cycles. Of those surviving, all 2,404 cycles with one low bit and nine of the signed-powers cycles have $G\le n_b$. The 42 others have $G=\ell>n_b$. These are exactly the 41 listed in BinaryReturns and the signed-powers cycle of least representative one at $b=258$.

For these last cycles use [the inverse test](verify_backward_phases.c). Each index here contains one representative $f$. From $6\le\gamma\le L+2$ discard values failing $f\le\gamma$ or $2f-D+1\ge\gamma$, read as a disjunction. Also discard a value if **neither** of $a=\gamma,\gamma+1$ permits (2). For each starting index choose the least remaining value at that index. At every subsequent index take the least retained value at least the preceding one minus one. This greedy test is exhaustive by induction, even if the retained values at one index have gaps. A larger choice can only restrict the next index.

Here is the complete inverse step for $j\ge1$. For $y=v_{j-1}+D+a+s(j)$ and $r=[a-1+j-f_j]_D$, enumerate
$$
                        v_j=y-z,\qquad 0\le z\le4D,\quad
                    z\equiv r\bmod D,\quad F(v_j)=y,\quad v_j\ge0 .
$$
Retain all such values. Necessity follows from $z=s(v_j)$, since $j\le40b<b^2$ and $v_j\le D+a-1+40b(3D+a)<b^4$ for these bases. This bound is below $150b^2$ and fits signed 32-bit arithmetic. The list storage is checked before every append. Exhaustion at a shorter horizon persists at every longer one.

| Horizon $J$ | Number still allowing $n_b$ successive failures |
|---:|---:|
| 0, preliminary test only | 42 |
| $6b$ | 5 |
| $20b$ | 1 |
| $40b$ | 0 |

After $6b$ the pairs of base and least representative are $(147,2),(186,1),(186,3),(210,3),(378,1)$. Only $(147,2)$ remains at $20b$. The tests apply the next horizon only to survivors. The maximum number of simultaneous deficits in the computation is 435. Thus no failed string is possible. $\square$

This is a conditional statement at all the indicated bases. The two tests on actual comparison coefficients and the common early exit in (5) have not been established here on arbitrary labels. The finite certificates verify the phase obstruction independently of the numerical values of those coefficients.
