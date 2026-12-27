# Programmed exits at every large power and a common visit just after a cutoff

Keep the notation and the hand argument of [CoefficientSweep](CoefficientSweep.md). In a sufficiently large fixed base $b$, let $D=b-1=2^\alpha m$ with $m$ odd. Use $T_e(x)=x+s_b(x)+e$ with $e,x\ge0$ and $x+e>0$. Write $B_{e,k}(\mathcal R)$ for the number of distinct first offsets at $b^k$ from all permitted starts below $b^{k-1}$ of the label $\mathcal R$ of $x+e\bmod m$. Use iterated logarithms $l_1(x)=\log_b x$ and $l_{i+1}(x)=\log_b l_i(x)$ at sufficiently large arguments.

**Theorem.** There is an absolute $A$ and, at each such base, a fixed $c_b>0$ such that for every sufficiently large $k$ and every $0\le e\le c_b l_4(k)$,
$$
       B_{e,k}(\mathcal R)\ \le\
             r_{\mathcal R}:=1+\left\lfloor
                       A\left(\frac{\ell\log b}{b}\right)^2\right\rfloor ,
               \qquad \ell=|\mathcal R|.                            \tag{1}
$$
The zero label has bound one. In particular the sum over the labels is at most $L_b+O((\log b)^2)$, where $L_b$ counts labels. This improves the allowed number of points in the first-exit problem at a much smaller range of drifts than [DenseTables](DenseTables.md).

For fixed $e$ and some $\delta_b>0$, one may mark at most $r_{\mathcal R}$ points of each label in
$$
                 \left(X,X+O_{b,e}\big(X/l_4(X)^{\delta_b}\big)\right]
                                                                    \tag{2}
$$
so every permitted start $x\le X$ visits a mark of its label. When $r_{\mathcal R}=1$ the entire label through $X$ therefore has a common visit at $X+o(X)$. On a density-one set of bases this holds on every label. The maximum number of steps to a first meeting on any such single-mark label, among pairs through $X$ and counting the larger of the two step counts, is
$$
                           (2+o(1))\frac{X}{D\log_b X}.             \tag{3}
$$

## 1. A quantitative supply of placements

Fix one nonzero label. On the progression of heights used in CoefficientSweep, Section 4, at most $r_{\mathcal R}-1$ different final offsets come from paths avoiding the terminal table, at every sufficiently large height. Use [CommonHeight](CommonHeight.md) with just this table at coefficient $C$ and with all its points assigned a common corrected phase. Here the parameter called $K$ in that note can be fixed at $\ell$. All its program lengths are now fixed at this base.

We spell out the dependence on its growing size parameter $d=b^r$. The exterior drift in that construction is denoted by $d_0$, and
$$
                 c_1d\le d_0\le d,\qquad d_0\equiv 2-C\bmod D
$$
for a constant $c_1>0$ and large $d$. For suitable heights $h$ in our prescribed progression, put
$$
              P=b^h,\quad J=P+Dh-C,\qquad k'=(J+1-d_0)/D .
$$
At the transition between two blocks of length $b^{k'}$ with drifts $d_0-1,d_0$, all the listed points in the last $P^2$ block of the first block have a common visit in the second. In particular this is one physical iteration rule, with drift $d_0-1$ and boundary $b^{k'}$.

At each sufficiently large $d$, the available $h$ include an increasing unbounded sequence whose successive ratios are bounded by a fixed constant $C_2$ independent of $d$. Its first term is at most
$$
                              b^{b^{b^{C_3 d}}}                    \tag{4}
$$
for a further constant $C_3$ at this base. To see this, all the prescribed translations in CommonHeight, (6), and the intermediate residuals are bounded by $b^{O_b(d)}$ since all the multipliers and the number of steps are fixed. In [PhaseBridge, Section 2](PhaseBridge.md), the fixed integer change of coordinates therefore uses at most $b^{O_b(d)}$ bounded digit strings, with fixed padding for multiplication. Thus its integer $Z$ has at most $b^{O_b(d)}$ digits and its baseline $v$ is at most $b^{O_b(d)}$. The power used in forming $W$ needs only $O_b(d)$ digits. Hence $\Lambda=(W+v-d+1)/D$ is at most $b^{b^{O_b(d)}}$. In $Dh=U b^\Lambda-NW-R$ the fixed parameters are $N,R$ and the required digit sum of $U$. The modular choices of the highest one in CommonHeight, Section 3, can start at bounded position and increase by a bounded period. The subtracted term is less than half of $b^\Lambda$ by that construction. This proves (4) and the ratio bound.

All natural inputs of drift $d_0-1$ at exponent $k'+1$ start below $J+D$. They begin far before the list of blocks through $C+\lfloor0.93K\rfloor,\ldots,C$ in CoefficientSweep, now using $K=(\Xi+\Lambda_{\rm cycle})b/\log b$ there. Indeed in units of $P^2$ the prefix just before $b^{k'}$ is $b^{k'-2h}-1$. There is room for all the blocks in the last digit and the prior jump bound gives the required stable entry. Thus the unlisted paths give at most $r_{\mathcal R}-1$ first offsets at $b^{k'}$. Listed paths all meet before $2b^{k'}$ and therefore have the same first offset at $b^{k'+1}$. In the notation of [NaturalRanks](NaturalRanks.md) we have proved
$$
                            R(d_0-1,k'+1)\le r_{\mathcal R}.        \tag{5}
$$

## 2. Covering every sufficiently large exponent

For a given large $k$, take $d$ to be the largest power of $b$ at most $l_4(k)/(2C_3)$. It tends to infinity and exceeds $l_4(k)/(2bC_3)$ up to an immaterial weak inequality. By (4) the first available height is $o(l_1(k))$. In fact the three inverse logarithms in (4) take $l_4(k)$ to $l_1(k)$, and the factor $1/2$ makes the ratio tend to zero. By the gap bound there is an available height with
$$
                l_1(k)/(2C_2)\le h\le l_1(k)/2 .
$$
Hence $k'\asymp_b b^h$ satisfies $k'\gg_b k^{1/(2C_2)}$ and $k'=O_b(\sqrt k)$.

Take $c_b$ sufficiently small that $e+1<d_0-1$ for every $e$ in (1). Put $s'=d_0-2-e\ge1$ and $\psi(j)=j+\lfloor(b^j+1)/D\rfloor$. Then
$$
                      k'+1+s'\le k-1\le\psi^{s'}(k'+1).
$$
Here the left side is $o(k)$ and already one application of $\psi$ suffices on the right. By NaturalRanks, (1), we have $R(e+1,k-1)\le r_{\mathcal R}$. In the first child of width $b^{k-1}$ every permitted start below that width reaches the second child in the natural domain at drift $e+1$, with the correct label. Thus (1) follows by continuation. For the zero label use [ZeroExit](ZeroExit.md). Take common constants over the finitely many labels.

## 3. Locating the visit

For large $X$ set $N=\lfloor\log_b X\rfloor+1$, choose $j=\lfloor\delta_b l_4(N)\rfloor$ with $0<\delta_b<c_b/(3D)$, and put
$$
                      k=N-j,\qquad U=\lfloor X/b^k\rfloor+1 .
$$
Then $U\le b^j$ and $d=e+s_b(U)\le e+D(j+1)\le c_b l_4(k)$ for fixed $e$ and large $X$. Each earlier start first reaches $U b^k$ with offset at most $e+D(N+1)$, below $b^{k-1}$. The local rule there is $T_d$ and the label is unchanged. Use (1) on this block. Its first exits are marks in
$$
                  [(U+1)b^k,(U+1)b^k+d+Dk]
$$
and each original start visits one of them. The distance above $X$ is $O_{b,e}(b^k)=O_{b,e}(X/l_4(X)^{\delta_b})$ because $b^{l_4(N)}=l_3(N)\sim l_4(X)$. This proves (2).

For completeness, on any increasing path from $x\le X$ to one of these marks $Y$, the step count is
$$
             \frac{2(X-x)}{D\log_b X}+o_{b,e}(X/\log X)              \tag{6}
$$
uniformly in $x$. Indeed amongst all integers up to $2X$, the number whose digit sum differs from $DN/2$ by more than $2N^{2/3}$ is $O_b(X\exp(-c'_b N^{1/3}))$. Pad to $N+1$ digits and use independence. The exponential moment of one centered digit is at most $\exp(O_b(t^2))$ for $|t|\le1$, so $t=\pm c''_b N^{-1/3}$ with small $c''_b>0$ gives the claimed estimate. Each exceptional integer occurs at most once and accounts for a step of at most $O_{b,e}(N)$. The remaining steps have length $(D/2+o(1))N$ and $Y=X+o(X)$, proving (6).

For $r_{\mathcal R}=1$ this gives the upper half of (3). For the lower half take a fixed start in the label and another start in it in $[X-m,X]$ for large $X$. They cannot meet below the second start. The same step count up to the first crossing of that start gives the matching lower bound. $\square$

The [checks](verify_programmed_exits.py) cover the two child maps, propagation and prefix positioning. The iterated logarithm in (1) is very slow, and the argument does not provide a practical cutoff.
