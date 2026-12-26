# An upper bound of $(1+o(1))m$ for almost every radix

Use $b\ge2$, $b-1=2^\alpha m$ with $m$ odd, and write $N_b(e)$ for the total number of meeting classes of $T_e(x)=x+s_b(x)+e$ on $x\ge0$, $x+e>0$. Define $D_0(b)=\gcd(b,\varphi(m))$ and
$$
           G(b)=\prod_{p\mid b}p^{\nu_p(\varphi(m))},
$$
where the product is over primes and $\varphi$ is Euler's totient. Put $L=\log b$.

**Theorem (hand argument).** Uniformly in $e\ge0$, in every sufficiently large radix,
$$
 \boxed{\quad
 N_b(e)\le m\left(1+O\left(
       (\log(2m))^{-1/2}+\frac{\log(2D_0(b))+\log L}{L}
                                \right)\right) . \quad} \tag{1}
$$
In particular there is a set of positive integer bases of natural density one on which
$$
                 \sup_e N_b(e)\ \le\ m(1+O((\log b)^{-1/2})). \tag{2}
$$
These are upper bounds in terms of the number of phases. They give no asymptotic equality. The conjectured number is the number of doubling cycles on these phases and can be much smaller.

The estimates in the proof are elementary once one has [NearPhaseCount](NearPhaseCount.md) and [LinearClasses](LinearClasses.md). The averaging is over residues and over bases. There is no sampling assumption on the actual trajectories.

## 1. Mean deviation of the cyclic distributions

Use $\mu_x$ for the uniform measure on the orbit of a fraction $x=j/m$ under doubling modulo one. Since $m$ is odd the starting point is already on the cycle. If
$$
                      U_x=\sup_z\int\{z+t\}\,d\mu_x(t),
$$
then
$$
             \frac1m\sum_{j=0}^{m-1}(U_{j/m}-1/2)
                                  \ll(\log(2m))^{-1/2}. \tag{3}
$$
The summands are nonnegative by averaging in $z$.

It suffices to take large $m$. Put $N=\lfloor(\log_2 m)/2\rfloor$ and $K=\lceil\log_2 N\rceil$. For each $x$ form the empirical measure $\nu_x$ on its first $N$ iterates, including the start. The mean over a cycle of these measures is $\mu_x$. Hence by convexity it suffices to bound the mean deviation for $\nu_x$. Let
$$
                     D(\nu)=\sup_{0\le y\le1}|\nu([0,y))-y|.
$$
One has $|\int\{z+t\}\,d\nu(t)-1/2|\le2D(\nu)$ by integrating the tail probabilities for $t$ and subtracting the jump at $1-\{z\}$. By decomposing the interval up to each dyadic grid point and bounding other points between their two grid neighbors,
$$
           D(\nu)\le2^{-K}+\sum_{k=1}^K
            \max_{I\in\mathcal I_k}|\nu(I)-2^{-k}| ,
$$
where $\mathcal I_k$ consists of the half-open binary cells of length $2^{-k}$.

The right side depends on at most the first $N+K$ binary digits. Each such word has probability at most $2\cdot2^{-(N+K)}$ under the uniform $m$-grid because $2^{N+K}\le m$. Thus use independent uniform bits, at a factor of at most two. The dyadic expansion at zero uses zeros.

For a fixed $k$, membership of iterate $i$ in $I$ is a test of a length-$k$ word beginning at bit $i+1$. Split the indices into $k$ lists by their residue modulo $k$. Inside each list of length $n$ the tests are independent. At $p=2^{-k}$ the centered count $Z_I$ in one list has fourth moment at most $np+3n^2p^2$, by expanding and using centering. Consequently
$$
             \mathbb E\max_I |Z_I|
               \le\left(\sum_I\mathbb E Z_I^4\right)^{1/4}
               \le(n+3n^2 2^{-k})^{1/4} .
$$
Sum over the lists and divide by $N$. Since $n\le2N/k$, the contribution at $k$ is at most an absolute constant times
$$
             k^{3/4}N^{-3/4}+\sqrt{k}\,2^{-k/4}N^{-1/2}.
$$
Summing to $K$ gives $O(N^{-1/2})$ and proves (3).

## 2. Applying the label bounds

The stable negative lifts modulo $D$, divided by $D$, simply permute the grid $j/m$ by negation. The length of any doubling cycle divides $\varphi(m)$ by Euler's theorem, so its greatest common divisor with $b$ is at most $D_0(b)$. Apply the sharper form (2) in [WitnessTransport](../comparison/WitnessTransport.md).

To handle a possible small denominator $\omega$, use [RadixCount, Section 5](RadixCount.md). Among all nonzero grid points, at most $O(m^{2/3})$ belong to cycles with $H_\mu=\tfrac12\int\|t\|\,d\mu(t)<1/128$. Their combined class bound from LinearClasses is $O(m^{2/3}\log^4(2m))=O(m/\sqrt{\log(2m)})$. On all other cycles $1/\omega$ is bounded absolutely. For those cycles (1) of NearPhaseCount in this sharper form holds with an enlarged absolute implied constant even if its parameter $\delta'$ exceeds the small cutoff, by using LinearClasses there.

Summing over these cycles, the total contribution of $U-1/2$ weighted by cycle length is bounded by (3). The zero phase contributes one class. This proves (1), including bounded $m$ by enlarging the constant.

## 3. The common prime factors in the order

We show
$$
             \sum_{2\le b\le X}\log G(b)
                       \ll X(1+\log\log X)^3 . \tag{4}
$$
For $p\mid b$, $p$ prime, $p\nmid m$. The only contributions to $\nu_p(\varphi(m))$ therefore come from the factors $q-1$ at primes $q\mid m$. For each $p^k\mid q-1$, $k\ge1$, write $b=tq+1$. The condition $p\mid b$ gives $t\equiv-1\bmod p$ because $q\equiv1\bmod p$. The number of possible positive $t$ is at most $2X/(pq)$: a nonempty list begins at $p-1$ and has spacing $p$. Dropping the restriction to odd $q$ if needed, the sum in (4) is therefore at most
$$
                2X\sum_{p,k\ge1}\frac{\log p}{p}
                    \sum_{\substack{q\le X,\ q\ {\rm prime}\\
                                     q\equiv1\bmod p^k}}\frac1q ,
$$
where the outer $p$ are primes and $k\ge1$.

For $p^k\le Y=(\log X)^2$, bound the inner sum by $O(1+\log\log X)$. For completeness, with $s=1+1/\log X$ one has
$$
     \sum_{q\le X,\ q\ {\rm prime}}1/q
       \le e\sum_{q\le X,\ q\ {\rm prime}}q^{-s}
       \le e\log\left(\sum_{n\ge1}n^{-s}\right)
       \le e\log(1+\log X) .
$$
Here $e$ in this display denotes the base of natural logarithms. The second inequality follows by expanding the finite product of geometric series over the primes. The sum of the outer weights in this range is at most $\log Y\sum_{2\le j\le Y}1/j\ll(1+\log Y)^2$.

For $p^k>Y$ sum over all $q=1+j p^k$, $j\ge1$, to bound the inner sum by $(1+\log X)/p^k$. The remaining double sum of $\log p/p^{k+1}$ is $O((1+\log Y)^2/Y)$. Indeed for $p\le Y$ the tail of $\sum p^{-k}$ is at most $2/Y$, and for $p>Y$ bound it by $2/p$ and sum over all integers. These estimates prove (4).

Since $D_0(b)\le G(b)$, in $[X/2,X]$ the proportion with $\log D_0(b)>\sqrt{\log b}$ tends to zero by (4). Those with $m<\sqrt b$ have $2^\alpha\gg\sqrt X$ dividing $b-1$ and are also of vanishing proportion. On the complement, (1) implies (2). Summing dyadic intervals proves the density assertion. $\square$

The [finite checks](../comparison/verify_lower_terminal.py) test the arithmetic of the supported order and the binary interval estimate. No density assertion is inferred by a finite survey.
