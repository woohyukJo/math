# The fastest critical speed on a prescribed cycle in large bases

Let $b$ be sufficiently large, $D=b-1=2^\alpha m$ with $m$ odd, and $s=s_b$. Fix any **nonzero** doubling cycle modulo $D$ and any rotation $d_i$ of that cycle. Let $\mu$ be its uniform measure after division by $D$. Use
$$
 x_i-i-\delta\equiv d_i\pmod D,\qquad
 x_{i+1}\le x_i+s(x_i)+1-\delta-s(i) . \tag{1}
$$
States and clocks are nonnegative integers. We also consider the exact rule throughout. Define
$$
 X_i=\|d_i/D\|,\qquad H=\tfrac12\mathbb E X_i
$$
where $\|\,\cdot\,\|$ is distance to an integer and expectation averages over one period.

**Theorem.** If $\delta/b\ge-1.001H$, then, for $P=b^h\to\infty$ at this fixed base, no path of (1) can reach $bP-o(P)$ from $o(P)$ in at most $P$ consecutive steps. This holds uniformly in the starting clock and rotation.

Consequently at the first coefficient $a_*$ admitting macroscopic growth in the sense of [CriticalSpeed](CriticalSpeed.md), with $a=1-\delta$, the fastest limiting speed is at most 1. This applies to the exact comparison on any nonzero label, and separately to the upper comparison **requiring the doubling order** in (1). Each has its own critical coefficient. In both cases at that coefficient, from any entry up to $M$,
$$
 x_i\le i+O_b(1+M+\log(2+i)). \tag{2}
$$
An unrestricted change of phase within a label on every inequality step would invalidate our averaging argument. [UniformSpeedGap](UniformSpeedGap.md) allows that change at $a\le1$ in every base.

## 1. A monotone function on all digits

Set $r=e^{-1/b}$ and $L=\sum_{j=0}^D r^j$. From the nonnegative row indices $q$ erase the intervals
$$
 [n b^k,n b^k+20k),\qquad n,k\ge1 .
$$
Give a remaining row weight $w_q=r^{s(q)}$ and an erased row weight zero. Write
$$
 x=(q+1)b-1-v,\quad 0\le v<b,\qquad
 V(x)=\sum_{a<q}w_a+w_q(1-\psi(v/b)),\quad \psi(z)=\min(1,3z/2),
$$
where the sum begins at $a=0$. This function is nondecreasing. Its terminal value satisfies
$$
 V(bP-1)\ \ge\ L^h-\sum_{k=1}^{h-1}20k L^{h-k}
 \ \ge\ (1-O(1/b))L^h. \tag{3}
$$
Indeed $20k<b^k$, so we may fix the remainder below $20k$ and sum over all prefixes, allowing overlaps. Changing an endpoint by $o(P)$ costs $o(L^h)$ at fixed base by covering the affected rows with intervals of length a power of $b$. In particular $V(o(P))=o(L^h)$.

## 2. A single jump

For a positive jump $j$ from $x$ to row $q+\ell$ of deficit $w$, put
$$
 z=v/b,\quad y=w/b,\quad j=b\ell+v-w,\quad X=\|(j-1)/D\|.
$$
Define the function
$$
 A(X)=1-X/2+0.009\,{\bf1}_{X\ge0.44}
                  -0.010\,{\bf1}_{0.125\le X\le0.375}.
$$
We claim
$$
 \frac{V(x+j)-V(x)}{r^{s(x)+1-j}}\le A(X)+O(1/b) . \tag{4}
$$

First suppose some contributing row $q'>q$ differs from $q$ at highest digit position $k\ge1$, numbering from zero. A positive multiple of $b^k$ lies between $q+1$ and $q'$. Since $q'$ is retained, $\ell\ge20k$. Also $s(q)-s(q')\le kD-1$. Applying this to each contributing row, or using $s(q')\ge s(q)$ when the highest differing digit is the units digit, gives
$$
 \frac{V(x+j)-V(x)}{r^{s(x)+1-j}}
 \le(\ell+1)e^{\ell/20+2-\ell}<0.7\qquad(\ell\ge20).
$$
Otherwise all contributing weights are at most $r^{s(q)}$. It suffices to bound
$$
 B=(\ell+\psi(z)-\psi(y))e^{1-\ell-2z+y}. \tag{5}
$$

For $\ell=0$ we have $B\le1.5(z-y)e^{1-2(z-y)}\le0.75$. For $\ell\ge3$ and $z\ge y$ the bound is $\ell e^{1-\ell}$, by maximizing $(\ell+1.5u)e^{-2u}$ at zero for $u=z-y$. If $z<y\le2/3$, use $(\ell-1.5u)e^{1-\ell+u}$ with $u=y-z$ and take $u=2/3$. If $2/3\le z<y$ use $\ell e^{2/3-\ell}$. In the remaining case $z<2/3\le y$ use $(\ell-1+1.5z)e^{2-\ell-2z}\le(\ell-1)e^{2-\ell}$. All four bounds are at most $0.75$.

It remains to check $\ell=1,2$, when $S=\|z-y\|$ satisfies $|S-X|\le 2/D$. We give details since the small gain on the middle interval pays for a possible loss near $1/2$.

* If $\ell=1$ and $z\ge y$, the bound is $f(u)=(1+1.5u)e^{-2u}$ for $u=z-y$. We have $f(u)\le1-u/2$ on $[0,1]$ by $e^{2u}\ge1+2u+2u^2$. For $0.12\le S\le0.38$ the saving relative to $1-S/2$ exceeds $0.010$. For $0.12\le u\le0.38$, the difference $1-u/2-f(u)$ increases since $(0.5+3u)e^{-2u}>0.5$, and at $0.12$ it exceeds $0.011$. For $u\ge0.62$ use $f(u)\le f(0.62)<0.56$.
* For $\ell=1$ and $z<y\le2/3$, $(1-1.5u)e^u$ for $u=y-z$ decreases with derivative at most $-1/2$. The saving at $u=0.12$ already exceeds $0.010$. For $z<2/3\le y$ use $1.5z e^{1-2z}\le0.75$, and for $2/3\le z<y$ use $e^{-1/3}$.
* For $\ell=2$ and $z\ge y$ use $2/e$, and for $2/3\le z<y$ use $2e^{-4/3}$. For $z<y\le2/3$ use $g(u)=(2-1.5u)e^{u-1}$ with $u=y-z$. Its maximum is $1.5e^{-2/3}<0.771$, enough for $S\le0.45$, including the middle saving. For $S\ge0.45$ the excess $g(u)-1+S/2$ is largest at $u=1/2$ by differentiation. There it is $1.25e^{-1/2}-0.75<0.009$.
* For $\ell=2$ and $z<2/3\le y$ take $v'=1-y$, $u=z+v'\le1$. Here $B=f(z)e^{-v'}\le(1-z/2)/(1+v')\le1-u/2$. For $0.12\le u\le0.38$, maximize $(1+1.5z)e^{-z}$ over $0\le z\le u$. Up to $u=1/3$ this gives $B\le f(u)$. For $1/3\le u\le0.38$ it gives $B\le f(1/3)<0.78$. For $u\ge0.62$ the bound $1-u/2$ already suffices.

These estimates prove (4), since $S\ge0.45$ implies $X\ge0.44$ for large $b$, and the interval for the saving in $X$ is inside the one used for $S$. The numerical inequalities here can all be checked by the exponential series through degree ten, bounding the positive tail by a geometric series at the ratio of the first two omitted terms.

## 3. Averaging the gain over a cycle

In (1) we have $j\equiv1+d_i\bmod D$ for every positive jump, so $X=X_i$. Put $p=\Pr(X_i\ge1/4)$. Every occurrence of $X_i\ge1/4$ has a predecessor with $1/8\le X_{i-1}\le3/8$. Moreover $X_{i+1}=\min(2X_i,1-2X_i)$, giving
$$
 2H=\mathbb E X_i=\mathbb E(4X_i-1)_+\le p .
$$
It follows that
$$
 \mathbb E A(X_i)\le1-H-0.001p\le1-1.002H . \tag{6}
$$
Uniformly over nonzero cycles, $H\gg1/\log b$. Indeed $X_i\ge1/D$ and it doubles while below $1/4$, so a run below $1/4$ has length at most $\lceil\log_2 D\rceil$.

We also need the weighted version. On any interval of consecutive clocks the discrepancy of the sum of $A(X_i)$ from its length times the period average is $O(b^{0.6})$. This follows from [RotationMargins, Section 2](RotationMargins.md) with $\zeta=1/10$. Its Fourier estimate applies verbatim since $\theta\mapsto A(\|\theta\|)$ has bounded cyclic variation, with an absolute bound. On a block $i=nb+t$, $0\le t<b$, partial summation against $r^t$ therefore costs $O(b^{0.6}r^{s(n)})$, also on either partial end block. The row indices of a window of at most $P$ consecutive clocks lie in at most $b^{h-1}+1$ consecutive rows, of total weight at most $L^{h-1}+1$. As the total clock weight is at most $L^h$, we obtain
$$
 \sum_i r^{s(i)}A(X_i)\le L^h\big(1-1.002H+O(b^{-0.4})\big) . \tag{7}
$$

For a positive jump (1) implies $r^{s(x_i)+1-j}\le r^{\delta+s(i)}$. Nonpositive steps cannot increase $V$. By (4) and (7), the entire increase is at most
$$
 L^h e^{1.001H}\big(1-1.002H+O(b^{-0.4})\big)
 \le L^h(1-0.0005H)
$$
for sufficiently large bases, since $b^{-0.4}=o(H)$. This contradicts (3) for a crossing as in the theorem. $\square$

## 4. The critical coefficient

Take $\eta_b$ as in [FasterMargin](FasterMargin.md). By [BroadRows, Section 2](../rivers/BroadRows.md), $\Lambda(\mu)\ge-H/(1+2H)$. The exact trajectory at $\delta_0=\lfloor b(\Lambda(\mu)-\eta_b)\rfloor$ from clock zero and a bounded admissible start of nonnegative count reaches $P$ by clock $P$ for all large $h$, by [AllDepthThreshold](AllDepthThreshold.md) with the stated improved margin. Thus for the exact rule and separately for (1),
$$
 (1-a_*)/b\ \ge\ \delta_0/b\ \ge\ -1.001H
$$
for all sufficiently large $b$, since $\eta_b+1/b=o(1/\log b)$.

For the exact rule one may initially prescribe only the label modulo $m$. After at most $\alpha$ steps the phase follows one of the stable rotations modulo $D$. From an $o(P)$ entry these finitely many steps still give $o(P)$. For the ordered upper rule the arguments of [CriticalSpeed](CriticalSpeed.md) and [LogarithmicError](LogarithmicError.md) apply with all rotations allowed. Indeed every prefix subtraction changes $x-i+a-1$ by zero modulo $D$ when the coefficient is adjusted by the difference of the prefix digit sums. A cut preserves the subsequent doubling order. At high coefficients a bounded nonnegative start with the prescribed stable lift is available for the exact rule, and the low-coefficient bounds are unrestricted. These are the only phase requirements in those proofs.

The theorem at $a_*$ excludes a limiting line of slope at least $b$. The fastest critical slope is attained and is an integral power of $b$, so it is at most 1. The finite-time bound (2) now follows from LogarithmicError. The argument supplies no matching lower bound on that slope and does not determine which integer in the transition interval is $1-a_*$.
