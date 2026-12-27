# Using a second, smaller placement to obtain intervals of squared logarithmic length

Fix a sufficiently large base $b$, write $D=b-1=2^\alpha m$ with $m$ odd, and fix any nonzero doubling cycle $\mathcal R\bmod m$. Use $s=s_b$, $F(x)=x+s(x)$ and $T_e=F+e$. Fix $e\ge0$, an integer $A$, and any finite list of pairs
$$
                   \tau\ge1,\qquad w\ge0,\qquad
                  1-A-\tau-w\bmod m\in\mathcal R .
$$
Call a height $h$ usable for this list if at some multiple $Y$ of $P^2$, $P=b^h$, the preceding block of width $P^2$ has local drift $P-Dh-A$ and all the points $Y-\tau P-1-w$ meet at drift $e$, with independent step counts allowed.

**Theorem.** For each fixed $0<\varepsilon<1/4$, at all sufficiently large bases depending on $\varepsilon$, there are intervals $[H,H+T)$ with $H\to\infty$ such that
$$
                  T\asymp_{b,\varepsilon}(\log H)^2,\qquad
       \#\{h\in[H,H+T): h\text{ usable}\}\ge(1-\varepsilon)T.        \tag{1}
$$
The usable heights include $\gg_{b,\varepsilon}\log H$ separate strings, each of $\gg_b\log H$ consecutive heights. The word "separate" here means disjoint, with no assertion that an intervening height fails.

The construction uses the large-base estimates for the **smaller** placement. In particular it works without an entrance hypothesis for the larger list. Compare [PowerPlacements](PowerPlacements.md), which works in every $b\ge4$ and gives a power of the logarithm with every height usable.

## 1. Late starts that necessarily join one inner table

Fix $d>e$ with $d\equiv 2-A\bmod D$. Use the coefficient $C$, the lower threshold $a_0$ and $\Delta=C-a_0=o_b(b)$ of [RaisedCoefficient](RaisedCoefficient.md) for the label. Put $\eta=\varepsilon/20$ and take $b$ so large that
$$
                      (\Delta+5)/b<\eta,\qquad 2/b<\eta .
$$
Apply [PhaseBridge](PhaseBridge.md) at **external drift $d$** with coefficient $C$ to the finite rectangle of early records (4) of RaisedCoefficient on this label. Use unbounded inner heights $p$ and set
$$
                 L=b^p,\quad Q=L/b,\quad K=Dp .
$$
The inner boundary $X$ may be taken as
$$
            X=U b^\theta L^2,\qquad
                 D\theta=L-K-C+1-d'                                \tag{2}
$$
with fixed auxiliary drift $d'>d$ and $U$ the repunit of length $d'-d$. Indeed this is the outer prefix in Section 4 of PhaseBridge applied at the present scale. The auxiliary drift after that boundary is fixed in Section 3 there. In particular $\log_b X\sim L/D$ at the fixed base. No coverage of arbitrary starts at height $p$ is being used.

In the block beginning at $Z=X-4L^2$ the effective coefficient is $C+3$, so the local drift is $L-K-C-3$. We claim that all the points of the label at drift $d$ of the form
$$
             Z+iL+x,\qquad \eta L\le i\le4\eta L,\qquad
                           \eta L\le x\le(1-6\eta)L                  \tag{3}
$$
meet at drift $d$. Here $i,x$ are integers.

Write the current position as $Z+(t+1)L-1-y$ starting with $t=i$, $y=L-1-x$. Until a hold the nonnegative depth obeys
$$
                       y'=F(y)+C+3-s(t) .                           \tag{4}
$$
A tentative update to at least $L$ holds the clock and subtracts $L$ from that tentative value. Since $i\ge\eta L>(\Delta+4)Q$, any hold is late enough for the argument of RaisedCoefficient, Section 3. In particular it leaves at the next block an offset of size $O_b(p)$ close to zero or $L$, in the accepted ranges (5) there. More precisely the small left offset is at most $K+o(p)$ and the upper end of the right range is bounded by the last jump. The other blocks then give an early point in the list at $X$.

To force such a hold put $r=\lceil(i+\alpha)/Q\rceil$. We have $i+\alpha\le rQ$ and $rQ\le5\eta L$ for large $p$. Until a hold, there is no decrease of a fixed fraction of $L$ in the nonnegative depth. In fact $L-1-y$ obeys the reverse comparison at coefficient $-C-3$ with clock $L-1-t$ decreasing by one. Apply [AnyStride, (2)](../comparison/AnyStride.md) starting with the bound $(1-6\eta)L$ on this complement. The bound also excludes a negative output of (4) by first crossing. Thus at $rQ$, unless already held, $y\ge rQ+2b$. At least $\alpha$ steps were used, so the phase is stable even from an input not initially stable modulo $D$.

Subtract $rQ$ from both depth and clock. Up to attainment of the target $(b-r)Q$, both prefixes add exactly. The phase belongs to the prescribed negative stable cycle. The comparison at $C+3$ from this excess hits the target by its own clock, without a negative step, by RaisedCoefficient, Section 2. Thus a hold occurs by the last input of the block. In the possible boundary case of a hold on that last input, the ordinary rule after resetting is still in the same block until the first exit. This gives exactly the late case already cited. At the entrance to the remaining blocks all phases are stable. This proves (3)'s claim.

## 2. Locating the earlier exits of the larger list

Choose $h$ in the integer interval defined by
$$
                  Z+2\eta L^2\le Dh< Z+3\eta L^2 .                  \tag{5}
$$
Write $Dh=Z+iL+x$ with $0\le x<L$. Restrict further to
$$
                      2\eta L\le x\le(1-7\eta)L .                   \tag{6}
$$
There are $T=\eta L^2/D+O(1)$ integers in (5), with first one $H\sim X/D$. Each full row has $L/D+O(1)$ integers in it and $(1-9\eta)L/D+O(1)$ obeying (6), since the physical step in this enumeration is $D$. The two end rows can be discarded. As $9\eta<\varepsilon$, (5)–(6) meet both size requirements of (1) and the disjoint-string assertion.

For these $h$ put $P=b^h$. At the large boundary take
$$
             Y=V b^\lambda P^2,\qquad
             D\lambda=P-Dh-A+1-d ,
$$
where $V$ is the repunit of length $d-e$. The exponent is integral and positive. The local drift immediately after $Y$ is $d$, and the one before it is $P-Dh-A$. Starting from $Y-\tau P-1-w$ the first offset beyond $Y$ is the output of
$$
        z=Dh-1-A-F(w)-s(\tau),\qquad
          z\gets F(z)-A-s(j-1)\quad(j=\tau-1,\ldots,1).              \tag{7}
$$
This is the elementary carry calculation of [LeadGraph, Section 3](LeadGraph.md).

The precision needed here is finer than an $O_b(\log h)$ error in (7). All intermediate $z$ stay in $[X-4L^2,X-3L^2)$ for large $p$. Indeed on this interval $s(z)=L-K-C-3-d+O_b(p)=L+O_b(p)$ by (2) and the low $2p$ digits, and there are only a fixed number of iterations. This proves the assertion by first crossing from (5). In particular the final offset is
$$
                   Dh+(\tau-1)L+O_b(p).                            \tag{8}
$$
Constants here may depend on the fixed list. Thus it belongs to (3) with row $i+\tau-1$ and with the required margin in the last digit interval by (6). This is true even for unequal leads. The residue of the offset plus $d$ is the correct physical phase since $Y+e\equiv d\bmod D$.

All these offsets therefore meet by the construction at $X$. The local drift $d$ after $Y$ is available throughout $[0,b^\lambda P^2)$ in offset coordinates. The inner meetings fit in this interval. For example the proof of PhaseBridge reaches offsets less than $2L$ beyond $X$ for the sufficiently large inner heights used there, by (7) in that note and its last row bound. Alternatively its constructed meeting positions are $O_b(X)$, whereas $X=O_b(h)$ here. Thus no switch of the physical map has been assumed. This proves (1). $\square$

## 3. A necessary lower bound at the selected orders

Use the list at $A=C$ in [ThickBridges, Section 3](ThickBridges.md), with the two counts $B_1,B_2$ there. On the period range (5) there, with a sufficiently small absolute constant, a counterexample at any drift forces
$$
              \boxed{\qquad B_1(n)+B_2(n)\gg_b(\log n)^2
                       \quad\text{for arbitrarily large }n .\qquad} \tag{9}
$$
In particular $B_1(n)+B_2(n)=o_b((\log n)^2)$ at all large orders suffices for one class on the label at every drift. The period range includes all bounded periods in sufficiently large bases.

To verify this take $\varepsilon=1/8$. If two paths never meet, then at every usable height at least one avoids the entire terminal list in the specified physical placement. Thus (8) of ThickBridges gives its lower bound with $(1-\varepsilon)T$ in place of $T$, by summing the charges only for those heights. All losses are nonnegative. Its two upper bounds can still be summed on the full interval. This gives (6) there with a possibly smaller constant, sufficient for (9) since the two initial list sizes are evaluated just a bounded distance apart and $T\asymp_b(\log H)^2$. We have used a large fraction on a specific interval. It would not suffice to know just that there are many usable heights below a much larger cutoff.

The [finite checks](verify_nested_placements.py) test the two choices of prefix, the row shift in (8), the two matching prefixes in (4), the physical step counts and the interval sum. The general class conclusion remains conditional on the growth of the lists.
