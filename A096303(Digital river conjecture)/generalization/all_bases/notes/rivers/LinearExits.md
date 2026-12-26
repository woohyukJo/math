# A linear bound on the entire finite exit image

Let $D=b-1=2^\alpha m$, $m$ odd, $s=s_b$ and $T_e(x)=x+s(x)+e$ for $e\ge0$, $x\ge0$, $x+e>0$. Use the doubling label $\mathcal R$ of $x+e\bmod m$. At a power $b^k$, let $\mathcal B_{e,k}(\mathcal R)$ be the set of first exit offsets from **all** permitted starts of this label below $b^{k-1}$. An offset is the first value at least $b^k$, minus $b^k$. Put $B_{e,k}(\mathcal R)=|\mathcal B_{e,k}(\mathcal R)|$ and $B_{e,k}=\sum_{\mathcal R}B_{e,k}(\mathcal R)$. The sets are disjoint across labels since the offset has the original label at drift $e+1$.

**Theorem (hand argument).** For every sufficiently large $b$ and every $0<\gamma<1$, for all sufficiently large $k$ depending on $b,\gamma$, uniformly for $0\le e\le k^\gamma$,
$$
 B_{e,k}(\{0\})=1,\qquad
 B_{e,k}(\mathcal R)\ll\frac{\ell}{(1-\gamma)\omega^2}
       \quad(\mathcal R\ne\{0\}),\qquad
                 \boxed{ B_{e,k}\ll\frac{m}{1-\gamma}. } \tag{1}
$$
Here $\ell=|\mathcal R|$ and $\omega=1-U-a_0/b$ as in [LinearClasses](LinearClasses.md) for the negative stable lift. More precisely, with $L=\log b$,
$$
 B_{e,k}\le m\left(1+O\left(\frac1{1-\gamma}
       \left(\frac1{\sqrt{\log(2m)}}+
           \frac{\log(2\gcd(b,\varphi(m)))+\log L}{L}\right)\right)\right) . \tag{2}
$$
All implied constants are absolute. For each fixed $\gamma$ this gives an upper bound $m(1+O_\gamma(1/\sqrt{\log b}))$ on a set of bases of natural density one. These estimates apply also to the natural ranks $R(e,k)$ of [NaturalRanks](NaturalRanks.md) when $e>0$.

A bound on eventual meeting classes would not suffice. Different members of this **finite** image may still meet after the cut. We locate the comparisons inside an auxiliary power block and keep track of the dependence on the range of usable exponents.

## 1. Tests with no outside prefix

For each nonzero label write
$$
 \delta=U-\tfrac12+\frac{\log(2\gcd(b,\ell))+\log L}{L}.
$$
At order $h$ put $P=b^h$, $H=Dh$. We use the following two versions of the list $\mathcal S_h$ of [RadixCount](RadixCount.md), formed before choosing a length. The brackets denote the upper mean over integer $h$ at fixed base. Use $M_h=|\mathcal S_h|$.

* With terminal coefficient $C$ and four blocks, [LinearClasses, Sections 3–4](LinearClasses.md) gives $\langle M\rangle\ll b\ell/\omega^2$. Indeed its fixed-horizon bound is a linear combination of the losses $Z_{1,n},Z_{2,n}$ with bounded upper means at $n=h-1$. The early positions add at most $\ell$.
* For $\delta$ sufficiently small use the five blocks and reference $A$ of [WitnessTransport, Section 3](../comparison/WitnessTransport.md) and [NearPhaseCount](NearPhaseCount.md). We have $\langle M\rangle\ll b\ell\delta$ from Sections 2–3 of the latter with $\epsilon=100\delta$. If there are no active rotation orbits, take $A=C$ and use just the four blocks. In this case the exceptional repetition of block three is impossible at every large height by [RecordRuns](RecordRuns.md) and [RecordLaunches](../comparison/RecordLaunches.md), so $M_h\le\ell$ suffices. We only use the entrance argument of RecordRuns, before its choice of a height for the final mergers.

Write $A=C$ in the first case. Take all consecutive $q$ with
$$
               0.78b\le A_q=A-q+D-1\le0.80b .
$$
They number at least $b/100$ and satisfy $q+6<b$. For each such $q$ choose **local drift and exponent**
$$
                      d_q=P-H-A_q-1,\qquad u=2h+2 .
$$
At prefix $b$ in blocks of size $P^2$ the coefficient is $A_q$. At prefix $b-j$ for $1\le j\le q+5$ it is $A_q+j-D$ since $s(b-j)=b-j$. Hence blocks $A+4,\ldots,A$ or $A+3,\ldots,A$ occur in order, followed by $A-1,\ldots,A-q$ and the block $A_q$.

Every natural input for $(d_q,u)$ lies below $P+H+O_b(1)<P^2$. It reaches the first prescribed block with stable phase and offset at most $P+H+O_b(1)$ by the digit bound on the preceding blocks. The fixed constant in the entrance list can be taken large enough for all $q$. There is a positive number of whole preceding blocks and the step bound is $O_b(P)$, so stabilization is automatic for large $h$.

All possibilities therefore enter the last $q$ comparisons from $\mathcal S_h$, which includes all stable entrances, independent of the choice of $q$. By RadixCount, Sections 2–4, with the indicated change of reference when needed, every member fails the last entrance test at most once. The other paths pass through at most $\ell$ points in the block at prefix $b$, all strictly below $b^u=b^2P^2$. Thus for at least one $q$ we have
$$
                      R(d_q,u)\le\ell+100M_h/b . \tag{3}
$$
The rank here and below is on the specified label. The comparison drifts need not agree across labels.

## 2. Choosing an exponent and propagating

First take $1\le a\le k^\gamma$. Let $t=1-\gamma$ and use the integer heights
$$
             (1-2t/3)\log_b k\le h\le (1-t/3)\log_b k .
$$
For large $k$ there are at least $(t/4)\log_b k$ choices. The upper-mean estimates of Section 1 applied to the whole initial interval show that some such $h$ satisfies $M_h\ll b\ell/(t\omega^2)$, or $M_h\ll b\ell\delta/t$ in the refined version. In particular only the **error** after $\ell$ in (3) incurs a factor $1/t$.

Uniformly in $a$, for all these heights and choices of $q$,
$$
       d_q>a,\quad u+d_q-a\le k,\quad
       k\le\psi^{d_q-a}(u),\qquad
                      \psi(v)=v+\lfloor(b^v+1)/D\rfloor .
$$
The lower room uses $d_q\sim b^h=o(k)$ at fixed $\gamma$, and for the last inequality already $\psi^2(u)>k$ since $b^u\ge k^{2/3}$. Apply [NaturalRanks, (1)](NaturalRanks.md) to (3). This gives the claimed bound for natural ranks and in the refined case
$$
                           R(a,k)\le\ell+O(\ell\delta/t). \tag{4}
$$

For the full domain in the theorem, the first child sends it into the natural input interval of the second child, at drift $a=e+1$ and exponent $k-1$. For all large $k$ we have $e+1\le(k-1)^{(1+\gamma)/2}$. Apply the natural bounds with that exponent parameter, losing at most a factor two in the error. No later child increases the number of possibilities. The zero-label assertion is [ZeroExit](ZeroExit.md).

## 3. Summation and a bound over a longer interval

Sum the first estimate using [RadixCount, Section 5](RadixCount.md), which gives $\sum_{\mathcal R\ne\{0\}}\ell/\omega^2\ll m$. For (2) use the decomposition of [TypicalRadices, Section 2](TypicalRadices.md). On its exceptional cycles of small $H_\mu$ use the first bound, at total cost $O(m/(t\sqrt{\log(2m)}))$. On the remaining cycles $\omega$ is bounded below by an absolute constant, so the first bound also gives (4) with an enlarged constant when $\delta$ exceeds the cutoff. The mean deviation estimate there and $\ell\mid\varphi(m)$ give (2). Section 3 there gives the density assertion. $\square$

There is a useful strengthening of [ExitDigits, Section 2](ExitDigits.md). Fix $X$ large at this base and let
$$
  X\le J\le b^{\lfloor X/(3D)\rfloor},\qquad J\equiv a_*\pmod D,
 \qquad 1\le a_*<d\le X^\gamma,\quad d\equiv a_*+1\pmod D .
$$
Use $S_J=A(a_*,(J-a_*)/D)$ as there. For each **fixed** $d$, except at $O(m/t)$ indices $J$ for **all labels together**, the members of each $S_J$ stay pairwise disjoint under $T_d$ through their first exits at $b^{(J-d+1)/D}$. The implicit constant is absolute.

Indeed in the fixed-domain argument there take $a=d-1$ and $H=b^{\lfloor X/(3D)\rfloor}+1$. This single domain contains every entry interval throughout the displayed range, yet $H\le b^{k-1}$ already at the first exponent $k=(J-a)/D$. With exponent parameter $(1+\gamma)/2$ in (1), the sum of the initial ranks is $O(m/t)$. All ranks are nonincreasing on their fixed domains as $k$ increases. Only a strict decrease on at least one label can cost an index $J$. This proves the assertion. In particular the cost for a finite set of such test drifts is at most the sum of these bounds, without a further factor for the number of dyadic intervals.

The [integer checks](verify_exit_stream.py) test the full-domain images, common domains and their continuation. They do not certify the asymptotic cutoffs.
