# A density-one theorem for the comparison on nonzero phases

Let $D=b-1=2^a m$ with $m$ odd and $s=s_b$, $F(x)=x+s(x)$. Index the recurrent residues modulo $D$ by $k\bmod m$ through $2^a k$. We now allow **the period and the denominator to grow with the radix**.

**Theorem.** There exist absolute constants $\kappa>0$ and $C$ such that for all sufficiently large odd parts $m$ there is a set of nonzero residues $\mathcal G_b\subset\mathbb Z/m\mathbb Z$, invariant under doubling and negation, with
$$
 \#\big((\mathbb Z/m\mathbb Z)\setminus\mathcal G_b\big)\le C m^{1-\kappa}.
$$
For every $k\in\mathcal G_b$ write $\alpha_i=\{2^ik/m\}$, $d_i=D\alpha_i$. Let $|\delta|\le b/400$ be an integer and consider
$$
 x_{i+1}\ge F(x_i)+1-\delta-s(i),\qquad
 x_i-i-\delta\equiv d_i\pmod D . \tag{1}
$$
For $E=d b^n$, $1\le d\le D$, start at $i=0,1,2$ with $0\le x_i<E$ and $x_i\ge i+\max(0,\delta)$. For $E\ge b$ the weaker requirement $x_i\ge i+\delta$ suffices. Then a state at least $E$ is reached by clock $E$, with no preceding negative value. The estimate is simultaneous in $n$, the initial rotation, and the permitted boosts in (1).

Moreover, if $k/m$ in lowest terms has denominator $r$ and doubling period at least $C\sqrt r$, the same conclusion holds. The constant can be enlarged to absorb all bounded denominators for which this criterion would otherwise be vacuous.

The density is over residues, not over cycles given equal weights. This proves an exit estimate, not a density statement about meeting of the original rivers. Section 4 gives an unconditional consequence for their row counts.

## 1. A discrepancy condition for a whole orbit

For a periodic phase list write
$$
 \mathcal D_b=\sup_{j,\ 0\le N\le b,\ I}
 \frac1b\left|\#\{0\le t<N:\alpha_{j+t}\in I\}-N|I|\right|,
$$
where $I$ ranges over half-open intervals of the unit circle and $j$ ranges over cyclic rotations. The denominator is always $b$, even for a short interval of clocks. We prove that for an absolute $\xi>0$ the exit conclusion follows from $\mathcal D_b\le\xi$ and $b$ sufficiently large.

Use the scalar walk from [CycleThreshold.md](CycleThreshold.md). At digit clock $t$ and local cost $A$ the coordinates are
$$
 x=t+A+d_i+Dn,\qquad Z=t+A-n .
$$
On a two-digit piece the equality comparison on $Z$ is
$$
 Z'=Z+h_i(Z),\qquad
 h_i(Z)=1-\lfloor2\alpha_i\rfloor+
 \left\lfloor\frac Zb+(1-1/b)\alpha_i\right\rfloor . \tag{2}
$$
Recall that a lower comparison on $x$ gives an upper comparison on $Z$. All these scalar maps are nondecreasing and their increments are nondecreasing. The average of $1-\lfloor2v\rfloor+\lfloor z+v\rfloor$ over $0\le v<1$ is $z+1/2$.

**Uniform approximation.** On every fixed bounded range of initial scalars $Z_0/b$, for arbitrary phase and $0\le j\le b$, we have
$$
 \frac{Z_j}{b}
 =\left(\frac{Z_0}{b}+\frac12\right)e^{j/b}-\frac12
  +O\!\left(\sqrt{\mathcal D_b+1/b}\right). \tag{3}
$$
The implicit constant depends only on that range. Indeed $|h_i(Z)|\le |Z|/b+3$ first gives a fixed bound on the whole scaled trajectory. At fixed $z$ the two floors in (2) count membership in intervals, up to their integer parts. For an arbitrary string of $N\le b$ indices the total error from the mean $N(z+1/2)$ is at most $2b\mathcal D_b+O(N/b)$, using the change in the interval endpoint from the factor $1-1/b$.

Put $\tau=\sqrt{\mathcal D_b+1/b}$. Divide the trajectory into pieces of length $\lfloor\tau b\rfloor$, with a possible shorter last piece. Within a piece the scaled state varies by $O(\tau)$. Bound the moving increments by the frozen increments at the two ends of that **range of values**, using monotonicity. A piece of scaled length $h$ therefore updates $z$ to
$$
 z+h(z+1/2)+O(h\tau+\mathcal D_b+1/b).
$$
The exact exponential update differs from its linear part by $O(h^2)$. Adding the errors over $O(1/\tau)$ pieces and using the total amplification at most $e$ proves (3). The estimate uses no assumption about the size of the period.

## 2. Applying the crossing estimates

It is enough to verify the exit theorem along every sequence with $b\to\infty$ and $\mathcal D_b\to0$. The failure of an absolute cutoff would give such a sequence of failures. By (3) the reference scalar motion is now given by
$$
 V(z)=z+1/2,\qquad I(z)=\log(1+2z)\quad(z\ge0).
$$
Its two parameters in [the short-cycle test](ShortCycles.md) are
$$
 \theta=\frac1{e-1}-\frac12,\qquad
 g=\log(e-1)-\frac12<0.0414 .
$$

Use just one forward test and one reverse test. In the notation of (3) of that note take
$$
\begin{array}{c|cc}
 \beta&0.0026&\\
 \rho,\ \omega&0.0149&0.0442\\
 \lambda,\ k,\ a&0.0151&4,\ 0.063\\
 \mu,\ j,\ u&0.01475&3,\ 0.018 .
\end{array}
$$
In fact $\rho+\beta+3\lambda=0.0628<0.063$ and $-\omega+\beta+4\mu=0.0174<0.018$. Also $3\mu>\omega$, $\mu<\rho<\lambda$ and $g<\omega-\beta$.

The forward scalar update including the seam is $f(z)=e(z+1/2)-3/2$. Its four successive values from $a$ lie, respectively, in the intervals
$$
 (0.030,0.031),\quad(-0.059,-0.058),\quad
 (-0.300,-0.299),\quad(-0.955,-0.954).
$$
These values decrease strictly and finish below $a-1$. For the reverse test one obtains
$$
 H_1=e^{1/2+u}-3/2-u,\qquad
 H_{r+1}=e(H_r+u+1/2)-3/2-u .
$$
The three intervals are $(0.160,0.161)$, $(0.326,0.327)$ and $(0.778,0.779)$. The inequalities follow for instance by the exponential series through degree 12 with the remaining geometric tail bounded by $2/13!$ on $[0,1]$.

We specify why these tests suffice when the period varies. In [FourCycleFamilies.md](FourCycleFamilies.md) and [ShortCycles.md](ShortCycles.md) all uses of a phase average in a units block are scalar upper comparisons. Replace them by (3), uniformly in the initial phase and in the length of a partial block. The arithmetic of the negative translated states, the moment of crossing a pivot and the seam identities is unchanged. The retention estimate uses $J(\theta)=1$, $V\le1$ up to $1/2$ and $V\ge1$ thereafter, all valid here. For example one may take $g<\zeta=0.04145<\xi'=0.04155<\omega-\beta$ there. The initial recovery at cost $-0.9b$ uses a starting scalar at most $-0.9+o(1)$, whose limiting motion strictly decreases. The endpoint count thus gains more than $b$ with a fixed positive margin. All tests have strict margins, and only a bounded number of consecutive scalar blocks is needed for each estimate. The construction resets its bound after each such group, so there is no accumulation of approximation errors over the depth of a carry.

Two minor changes concern the starting condition. First, the extra hypothesis $x_i\ge i+\delta$ supplies a nonnegative initial count even when a cycle comes within $2/b$ of 1. For a negative $\delta$ the origin stays nonnegative since at $t\le-\delta$ the actual update gives $x'\ge x+1$ and thereafter the nonnegative count suffices until the first gain. On all later moves the spatial pivot itself protects against a negative output. Second, to cover the smallest targets do not use a bounded period. Until clock $\lfloor b/10\rfloor$ the proposed scalar from count zero satisfies $Z\le t+\delta<b/2$ and the count cannot decrease. At this clock (3) gives $Z/b\le0.5026e^{1/10}-1/2+o(1)<0.056$, so the proposed count is at least $0.04b$. This covers targets between $b$ and $4b$ well before their deadline, with earlier exits allowed. For a target below $b$ and $\delta\ge0$ the nonnegative count gives $x_t\ge t$. For a negative $\delta$ and $x_t\ge t$, while $x_t<b$ the one-digit update gives $x_{t+1}\ge x_t+1$. If the target is above the early clock $\lfloor b/10\rfloor$ the preceding count estimate suffices. Larger targets are covered by the first four blocks or the subsequent level argument.

The reverse comparison uses the cycle with sign reversed. Its complement uses the given list, so the tests apply to exactly the required increasing clock. Equivalently, negating the entire list preserves its discrepancy up to endpoint conventions, which can also be avoided by imposing the condition on both lists. This completes the deterministic part of the proof.

## 3. How many residues satisfy the condition?

We include the estimates to make the uniformity in the period explicit.

### A power saving for the exceptional residues

Fix a small constant $\varepsilon>0$. Choose a dyadic partition of the circle into $2^k$ equal intervals, with $2^{-k}<\varepsilon$. For this paragraph $k$ denotes the resolution of the partition. Write $n=\lfloor(\log_2 m)/2\rfloor$. A point is bad if among its first $n$ iterates under doubling the frequency in some partition interval differs from $2^{-k}$ by more than $\varepsilon 2^{-k}$.

For a uniform real point its first $n+k-1$ binary digits are independent fair bits. Partition the starting positions of length-$k$ words by their residue modulo $k$. Within each part the words are independent. The fraction of bad real points is $O_\varepsilon(\exp(-c_\varepsilon n))$ for some $c_\varepsilon>0$. Here is a direct tail bound. For a fixed word with probability $p$ and an indicator $X$, $\mathbb E e^{t(X-p)}\le e^{2t^2}$ for $|t|\le1$ by expansion, since $|X-p|\le1$ and its mean deviation vanishes. Applying the bound to a sum of $N$ independent indicators at $t=\pm u/4$ gives probability at most $2e^{-Nu^2/8}$ for absolute mean deviation above $0<u\le1$. Use $u=\varepsilon 2^{-k}$ and sum over the finitely many parts and words.

The same conclusion holds on the uniform grid of denominator $m$ with at most a factor of two in the bound. Indeed each cylinder of the $n+k-1$ bits has grid probability at most $2^{-(n+k-1)}+1/m$, and for large $m$ this is at most twice its length. Hence the number of bad grid points is $O_\varepsilon(m^{1-\kappa})$ for some $\kappa>0$.

Discard every cycle having more than an $\varepsilon$ fraction of bad points, and also its negative. This multiplies the exceptional count by at most $2/\varepsilon$. For a remaining cycle of length $l\le m$, any $N\le b$ consecutive starting positions contain at most $\varepsilon(N+l)\le2\varepsilon b$ bad ones, counting multiplicities. For any interval $I$ a good window has frequency error at most $3\varepsilon$ by the dyadic partition. Average the $n$-step window counts over the $N$ consecutive starts. Replacing this average by the unsmoothed count costs at most $2n$ in total, as is seen by shifting the interval of indices by each of $0,\ldots,n-1$. Thus
$$
 \mathcal D_b\le5\varepsilon+2n/b .
$$
This holds at every rotation. Since $m<b$, take $\varepsilon$ small compared with the deterministic cutoff and then $m$ sufficiently large. Removing the zero cycle and including all orbits satisfying the cutoff on both signs proves the claimed size bound.

### A sufficient condition from the period alone

Write the reduced point as $a/r$ with $(a,r)=1$, let $l$ be its period and $H=\langle2\rangle$ the cyclic set of $l$ units modulo $r$. Write $e_r(y)=\exp(2\pi\mathrm i y/r)$. For a nonzero integer $h$, the complete sum on the cycle has magnitude at most $\sqrt{r|h|}$. Indeed it equals
$$
 l^{-1}\sum_{x\in H}\sum_{y\in H}e_r(haxy).
$$
By Cauchy–Schwarz and the finite geometric sum over all $x\bmod r$, the square of its magnitude is at most
$$
 \frac r l\,\#\{y,y'\in H:r\mid h(y-y')\}\le r\gcd(r,h).
$$

Let $S_N$ be the sum of the same character over $N\le b$ consecutive phase indices. For $l<\tau b$ this gives
$$
 |S_N|/b\le\sqrt{r|h|}/l+\tau .
$$
For $l\ge\tau b$ average over $J$ consecutive shifts of the start. This costs at most $2J$ terms. Provided $|h|2^J<r$, the $J$ characters of frequencies $ha2^u$, $0\le u<J$, are distinct modulo $r$. Their summed squared magnitude, added over a complete residue system, is $rJ$ by the finite geometric sum. Each point of $H$ occurs at most $1+b/l$ times in the original interval of indices. Hence another Cauchy–Schwarz estimate gives
$$
 |S_N|/b\le 2J/b+\sqrt{(1+1/\tau)/J}.
$$
For any fixed finite list of nonzero frequencies we can therefore make all normalized sums arbitrarily small if $l\ge C\sqrt r$ with $C$ sufficiently large. Choose $\tau$ small, $J$ large, then $C$ large. The inequality $l\le r$ forces $r\ge C^2$ in this case.

For clarity, only a finite list is needed to achieve a fixed discrepancy cutoff. Approximate intervals from inside and outside by unions on a fixed fine mesh. For each of the finitely many mesh intervals take continuous piecewise linear upper and lower bounds with integrals differing by arbitrarily little. These functions can be uniformly approximated by trigonometric polynomials by convolution with the normalized polynomial $(1+\cos(2\pi x))^n$. Its integral outside any fixed neighborhood of zero tends to zero by comparing its maximum there to its minimum on a smaller neighborhood, and uniform continuity controls the contribution inside. The constant Fourier terms give interval lengths up to the chosen approximation error. The finite bounds on $S_N/b$ handle the other terms. This proves the period assertion uniformly in $N$ and the starting phase. $\square$

## 4. A consequence for the actual drift map

Fix a radix in the theorem and put $L=\lfloor b/400\rfloor$. Let $P=b^s$ for a sufficiently large $s$ at that fixed radix, and take actual drift $a=P-Ds-1-L$. Start $X\mapsto F(X)+a$ at $0\le X\le Ds+1$ with $(X+a)\bmod D$ of the form $2^{\nu_2(D)}k$ for $k\in\mathcal G_b$.

The row construction of [FourCycleFamilies.md](FourCycleFamilies.md), Section 5, gives at least $L-1$ repeats before the first visit to assigned row $(L-1)P+1$. Indeed for every $\ell=0,\ldots,L-2$ the negative chart has cost $\delta=\ell-L\le-2$, target $P$ and entry clock $j\le2$. The entry therefore satisfies $x_j\ge j+\delta$ automatically. The cycle in that chart is the negative of a rotation of the physical cycle, covered by construction. The reverse estimate excluding skips is unchanged. This establishes a common lower bound on the number of extra visits. It does not prove that the visit counts for different phases have the differences needed for a meeting.
