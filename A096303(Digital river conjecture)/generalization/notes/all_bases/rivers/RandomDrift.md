# A common drift for specified starts

Write $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$, $F(x)=x+s(x)$ and $T_d=F+d$. The local density theorem varies the starting position. Here we can specify the two positions in advance and vary only the additive drift.

**Theorem.** Fix a base $b\ge2$. For integers $J\to\infty$ take $d$ uniformly in $[J,2J)$. Put
$$
 M=\lfloor\log_b J\rfloor,\qquad
 w=\lfloor(\log_b M)/6\rfloor,\qquad n=\lfloor w^{1/7}\rfloor .
$$
For any nonnegative $x,y$ with $\min(x,y)\le\sqrt J$ and $m\mid y-x$,
$$
 \Pr_d\big(T_d^{n+1}(x)\ne T_d^{n+1}(y)\big)
 \ \ll_b\ (1+|F(y)-F(x)|)(\log\log J)^{-1/14}. \tag{1}
$$
In particular for a fixed such pair, the set of positive integer drifts giving equal-time meeting has natural density one. If $m\nmid y-x$ it is empty.

This quantifier order is useful at a movable carry: a single choice of drift may be required to work for several specified pairs at once. The theorem requires an aligned pair modulo $m$, even if its actual distance after the first step is small.

## 1. A source of common randomness

Assume $x\le\sqrt J$, and put $x_i=T_d^i(x)$. We prove approximate independence of $x_i\bmod B$ for $1\le i\le n$, where $B=b^{\lceil2\log_b n\rceil}$. The deterministic first input is omitted.

Discard the incomplete end blocks of $[J,2J)$ at length $b^{\lfloor3M/4\rfloor}$ at a probability cost $O_b(J^{-1/4})$. The digits below that position are uniform and independent of one another. Write $U=d\bmod b^w$ and set $P=b^l$, $l=\lceil4\log_b M\rceil$.

In the high positions from $\lceil2M/3\rceil$ through $\lfloor3M/4\rfloor-1$ take disjoint blocks of $3g+1$ digits, where $g$ is least with $b^g\ge2(n+1)$. Select a block if its value is
$$
 b^g(b^{g+\epsilon}-1),\qquad \epsilon\in\{0,1\}.
$$
There are at least $c_b M/\log(2n)$ available blocks, each selected independently with probability $2b^{-3g-1}\gg_b n^{-3}$. Expose the unselected digits except $U$ and expose which blocks were selected. The remaining orientations are independent fair bits. Write $Z$ for their sum.

For every $1\le i\le n$ the contribution of a selected block to the digit sum of $x+i(d-U)$ changes by exactly $D$ on changing its orientation from 0 to 1. In fact the incoming carry is at most $i+1<b^g$ because $x< b^{\lceil2M/3\rceil}$. It fits in the low guard of $g$ zero digits. Above the guard the product is
$$
 i(b^{g+\epsilon}-1)=(i-1)b^{g+\epsilon}+(b^{g+\epsilon}-i),
$$
of digit sum $D(g+\epsilon)$. It fits in the remaining $2g+1$ digits, so no carry leaves the block. The change is the same for all these multipliers, even when one is a power of $b$ times another.

Consequently there are exposed constants $H_i$ such that
$$
 s\left(\left\lfloor\frac{x+i(d-U)}{P}\right\rfloor\right)=H_i+DZ ,
 \qquad 1\le i\le n. \tag{2}
$$
The residues $a_i=(x+i(d-U))\bmod P$ are also exposed.

## 2. Keeping the lower feedback inside a suffix

Before the exposure in Section 1, $(d-U)\bmod P$ is uniform on the multiples of $b^w$ modulo $P$. Thus for each $1\le i\le n$ the chance that $a_i$ lies in an interval of length $R$ is at most $(R+i b^w)/P$. This uses the spacing $b^w\gcd(i,b^{l-w})$ of its support. Discard the case that any $a_i$ is within $R=C_b nM$ of the upper end of the suffix. Its probability is $O_b(n^2M/P)$, and this test depends only on the exposed digits. We take the constant sufficiently large in what follows.

The states through time $n$ have magnitude $O_b(nJ)$ and their digit sums are $O_b(M)$. Hence the addition of $iU$ and the accumulated digit sums cannot cause a carry across the suffix at any of these times. Writing $Y_i=x_i\bmod P$, we have
$$
 Y_i=a_i+s(x)+\sum_{j=1}^{i-1}H_j+iU+(i-1)DZ+\sum_{j=1}^{i-1}s(Y_j).
 \tag{3}
$$
This formula follows from $x_i=x+id+\sum_{j<i}s(x_j)$ and (2).

Let $l_1$ be the number of selected blocks, with mean $\mu\gg_b M/(n^3\log(2n))$. The probability that $l_1<\mu/2$ is $O(1/\mu)$ by its variance bound. Conditional on the exposed data and $l_1\ge\mu/2$, $Z$ is fair binomial with $l_1$ trials, independent of $U$. Average its probability masses on aligned blocks of $b^w$ integers. By the smoothing argument in [LowDigits](LowDigits.md) this changes the law by at most $O(b^w/\sqrt{\mu})$. In this averaged experiment, still $0\le Z\le l_1+b^w$, and (3) may be used as a definition. All its values are below $P$ by induction: $H_j=O_b(M)$, $Z=O_b(M)$ and the lower digit sums are at most $Dl$, so the bound $R$ also covers the change in $Z$.

Conditional on the block of $Z$ in the averaged experiment write $Z=b^w W+V$. The variables $U,V$ are independent uniform integers below $b^w$. Equation (3) now has exactly the form of [TriangularDigits](TriangularDigits.md), with constants
$$
 C_i=a_i+s(x)+\sum_{j=1}^{i-1}H_j+(i-1)D b^w W .
$$
Its size condition holds since $l=O_b(w)$. The lemma gives the required joint approximation to independent uniform residues. All preceding errors are smaller than any fixed inverse power of $w$. This proves the approximation uniformly for the specified $x$.

## 3. Coupling and simultaneous choices

Interchange the two starts if needed so that $x\le\sqrt J$. The signed difference after one step is the fixed integer $F(y)-F(x)$, a multiple of $m$. Apply the coupling of [LocalMeeting](LocalMeeting.md), Section 1, from this step using the joint law just proved. It gives (1), including the case of zero first difference. If $m\nmid y-x$, the difference is never zero by the congruence modulo $m$. For a fixed aligned pair the dyadic error tends to zero. Splitting $[1,X]$ into intervals obtained by successive halving, and discarding a final small fraction, proves natural density one. $\square$

**Corollary.** In each interval $[J,2J)$ specify any finite list of aligned pairs $(x_j,y_j)$ as in the theorem, independently of the choice of $d$. Suppose
$$
 \sum_j (1+|F(y_j)-F(x_j)|)=o((\log\log J)^{1/14}).
$$
Then a fraction tending to one of the drifts gives simultaneous agreement of all pairs by time $n+1$. The same holds within any prescribed residue class of the drift modulo any fixed positive modulus. Indeed use a union bound and then restrict to a set of positive limiting proportion.

For example take $0\le x<l$, pair $x$ with $x+m$ and sum the absolute first differences. They total $O_b(l)$, because
$$
 |s(x+m)-s(x)|\le m+D\sum_{j=1}^m\nu_b(x+j)
$$
by the single-digit increment identity, and $\sum_{t\le N}\nu_b(t)=\sum_{k\ge1}\lfloor N/b^k\rfloor\le N/D$. Thus for $l=o((\log\log J)^{1/14})$ the same drift can merge each whole residue class on $[0,l]$.

A translated version holds on $[A,A+l]$ if $A$ is a multiple of $b^r$ with $b^r>l+m$ and $A+l\le\sqrt J$. In fact $s(A+x)=s(A)+s(x)$ on all the arguments in this calculation. Several such intervals, in a fixed finite number, can be handled simultaneously. This permits large common leading digits to be ignored in the first-difference estimate.
