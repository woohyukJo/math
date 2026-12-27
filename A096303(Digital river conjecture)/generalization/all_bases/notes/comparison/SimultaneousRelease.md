# Simultaneously releasing two deficits on smaller orders

Fix the hypotheses of [ProjectedRecords](ProjectedRecords.md), with coefficient $a=c+1\le C$ on one minimal rotation orbit. Let $D=b-1$, $s=s_b$, and set $B_j=b^j$. A hit $(\tau,w)$ starts its signed transfer at time $-\tau$, position $w$. A miss $[e]$ starts at time zero with position $-1-e$. The update is
$$
              z'=z+\sigma_j(z)+a-\sigma_j(t),\qquad
        \sigma_j(z)=
    \begin{cases}
         s(z),&0\le z<B_j,\\
         Dj-1-s(-1-z),&-B_j\le z<0 .
    \end{cases}
$$
Use pairs of records of the same deadline tag. Their positions have the same phase whenever they are both present at a common clock. Give a hit auxiliary size zero and a miss its own size. Assume the possible hit pairs belong to a fixed finite list, as holds in the application.

**Lemma.** Fix $0<\gamma<1$. For two records of sizes $e_N,f_N$ with
$$
                       e_N+f_N=o(N^2/\log N),
$$
there are, after passage to a subsequence, constants $0<\eta<\gamma$, $\delta>0$ such that at least $\delta N$ integers $\eta N\le j\le\gamma N$ give an agreement of the two signed transfers by a clock $O_b(N)$, before either next target. The same conclusion along a further subsequence holds starting on any subsequence. Constants in the lower proportion may depend on the subsequence.

The proportion need only be positive here. We will apply the lemma where at most $o(N)$ orders are unavailable, in [AlignedRecords](AlignedRecords.md). In [LinearDeficits](LinearDeficits.md) the available orders could have a much larger exceptional set, which is why the sharper mass estimate and a restriction on the initial gap were needed there.

## 1. A common range of early clocks

Take one closed interval $[v_0,v_1]\subset(0,1)$ of positive length inside the capture set of [PrefixCapture](PrefixCapture.md), and a sufficiently small fixed $\epsilon>0$. For a power $P=b^k$, orders with $Dj/P\in[v_0,v_1]$ will work if both paths at some common clock $o(P)$ are within $\epsilon P$ of $Dj$. This follows from the same phase and the allowance in that theorem. Only powers with $P\asymp_b N$ are used, allowing fixed factors selected below.

For a miss of size $e=e_N$ put $\lambda=e/(Dj)$ and $t_*=1+\lfloor\lambda\rfloor$. On orders where
$$
                    \epsilon/4<\{\lambda\}<\epsilon/2               \tag{1}
$$
the position at $t_*$ is $Dj(1-\{\lambda\})+o(N)$. Indeed the negative update adds $Dj$ plus $O_b(\log N)$ on every input in this range. The total error through the earlier of the first nonnegative output and $t_*$ is $O_b((1+e/N)\log N)=o(N)$ when $j$ is bounded below by a positive multiple of $N$. The nominal positions one clock earlier and at $t_*$ have strict opposite signs with margins proportional to $N$. This proves the formula. If $e=o(N)$ use instead $t_*=1$, with output $Dj+o(N)$. A hit gives the same estimate at clock two outside $o(N)$ orders as in [LinearDeficits, Section 2](LinearDeficits.md).

Take the later of the two chosen clocks. Each is $o(N/\log N)$. An earlier positive output stays positive and changes by $o(N)$ until this common clock, by the ordinary digit bound. Thus (1) suffices for every size which is not $o(N)$. Below we can use **any fixed open subinterval of $(0,\epsilon/2)$** in place of (1): its closure must stay inside this range. The error margin before the first nonnegative step then uses the smaller left endpoint.

## 2. Choosing many orders

Let $P_0$ be the largest power at most $D\gamma N$. Pass to subsequences so that the two ratios
$$
                     A_N=e_N/P_0,\qquad B_N=f_N/P_0
$$
have limits in $[0,\infty]$. Ratios tending to zero can be omitted from the test. Write $y=P_0/(Dj)$ and consider intervals
$$
                 I_k=(b^k/v_1,b^k/v_0),\qquad k=0,1,\ldots .
$$
The desired two fractions are $\{A_N y\}$ and $\{B_N y\}$. We claim that for some **fixed** $k$, on a positive proportion of this interval every retained fraction lies in a fixed compact subinterval of $(0,\epsilon/2)$.

First, for a finite list of fixed positive frequencies, the required strict inequalities hold on an open subinterval of every sufficiently long interval. Indeed the linear flow on the torus returns arbitrarily close to zero with bounded gaps. For completeness, cover the closure of the flow by finitely many small neighborhoods of points reached at fixed times $t_i$. At any time $y$ the phase at $y-t_i$ is then close to zero for some $i$. Add a fixed small positive time so each positive frequency gives a value strictly inside $(0,\epsilon/2)$, taking the neighborhoods small enough beforehand. By continuity we get an open interval. This proves the claim for bounded frequencies and applies also to their limits, with a smaller interval for sufficiently large $N$.

One divergent frequency on such a fixed interval is uniformly distributed modulo one in the limit, by subdivision into periods. For two divergent frequencies pass to a further subsequence on which every integer combination converges to a finite real number or diverges in absolute value. If there is no bounded nontrivial combination, the joint law on any fixed interval tends to Haar measure on the two-torus: a nontrivial character has average tending to zero by integrating the exponential. Trigonometric approximation gives the assertion for continuous functions and hence for open rectangles with null boundary.

Otherwise the bounded combinations form the group of multiples of a primitive pair $(p,-q)$ with $p,q>0$. Indeed two independent combinations would bound both frequencies, and positive coefficients cannot cancel their divergence. Write
$$
                        p A_N-q B_N\longrightarrow c .
$$
For uniform $y$ in a fixed interval the joint law of $y$ and the two fractions converges to that of $y$ and a point uniform on the circle
$$
                   p x_1-q x_2=c y\bmod1 .                          \tag{2}
$$
To check this test a character of $(x_1,x_2)$ against a continuous function of $y$. For a multiple $l(p,-q)$ the limit factor is $\exp(2\pi\mathrm i l c y)$. Every other frequency diverges and gives zero, first for step functions of $y$ by integration and then by approximation. These are precisely the Fourier averages on (2), whose direction is $(q,p)$.

If $c\ne0$ choose $k$ large enough for $I_k$ to contain an interior point with $c y$ integral. If $c=0$ any interior point works. At that point (2) contains $(qt,pt)$ for sufficiently small $t>0$, strictly inside the desired square. A small rectangle about it has positive conditional mass on a whole neighborhood of $y$. A nonnegative continuous function supported there proves the required positive lower bound. This proves the claim, including the case where the two frequencies approach a rational ratio.

Finally the continuous measure statement passes to the actual grid $x=Dj/P_0=1/y$. The density under this change of variable is bounded above and below by positive constants on the fixed interval. For two fixed subinterval tests modulo one the preimage in $x$ has $O_k(1+A_N+B_N)$ components, by the number of integer crossings of the two monotone functions. Thus the counting error divided by $N$ tends to zero. We obtain $\gg N$ orders with $Dj/(P_0 b^{-k})\in[v_0,v_1]$, all in $[\eta N,\gamma N]$ for a fixed $\eta>0$. Take $P=P_0 b^{-k}$ in Section 1. The chart lengths $b^j$ dominate every position and clock used. This proves the lemma. $\square$

The [integer checks](verify_aligned_records.py) test the lattice count for two moving fractions and the simultaneous releases. They do not replace the compactness argument for arbitrary sequences.
