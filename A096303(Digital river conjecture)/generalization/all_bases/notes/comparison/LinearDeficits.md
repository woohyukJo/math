# Linear separation of one-unit records below a nearly quadratic scale

Use a nonzero minimal rotation orbit, the first exact unit coefficient $c$ and $a=c+1\le C$ of [ProjectedRecords](ProjectedRecords.md), in a sufficiently large fixed base $b$. For the nonnegative exact rule
$$
       x'=x+s_b(x)+a-s_b(t),\qquad x-t+a-1\equiv 2^t p\bmod D,
                              \qquad D=b-1 ,
$$
take any entry at a clock in $[0,b^n]$, of height at most $n^{12}$. Use the first-hit or missed-deadline convention in that note, with deadline tag $2^{b^n}p$. Give a hit the auxiliary size $0$ and a miss $[e]$ the size $e=b^n-1-x(b^n)$. We distinguish a hit from the miss $[0]$.

**Theorem (hand proof).** There is a constant $\kappa_b>0$ such that at every sufficiently large order $n$, any two distinct records with the same tag and sizes $e,f$ satisfy
$$
        \boxed{\quad
             \max(e,f)\le\frac{\kappa_b n^2}{\log n}
                     \quad\Longrightarrow\quad
                             |e-f|\ge\kappa_b n .
        \quad}                                                      \tag{1}
$$
In particular all hits together with the misses below $\kappa_b n$ give **at most one record per tag**, even at different leads. At every fixed $M>0$ there are $O_{b,M}(1)$ records of size at most $Mn$ in total. The constants can be made common over the finitely many eligible orbits at this base.

This concerns the coefficient one unit above the first exact unit speed. At $c$ itself the stronger alternative of [FirstUnitCoefficient](FirstUnitCoefficient.md) is already known. We prove neither existence of a record in the small range at $c+1$ nor boundedness of every recorded miss there.

## 1. Projecting a pair to earlier orders

Suppose (1) fails. By taking $\kappa_b$ tending to zero and orders tending to infinity we obtain a sequence of distinct pairs at orders $n$ with common tag and
$$
              e,f=o(n^2/\log n),\qquad |e-f|=o(n).
$$
Pass to a subsequence with $e/n$ tending to a limit in $[0,\infty]$. Write $u$ for the rotation orbit size and $\ell$ for the full period. Take $L_j,K'$ from [ProjectedRecords, (3)–(4)](ProjectedRecords.md), at the given orbit. Then
$$
 \limsup_{T\to\infty} T^{-1}\sum_{j\le T} L_j\le u,\qquad
 u/K'\le
   \begin{cases}
       o_b(1),&\ell<b^{3/4},\\
       b/(2(b-2)),&\ell\ge b^{3/4}.
   \end{cases}                                                      \tag{2}
$$
In the short case $o_b(1)$ denotes a bound tending to zero uniformly as the base grows. In all earlier orders $j<n$ with $j\gg\log n$ and $j/\log n\to\infty$, the same pair belongs to $\operatorname{im}G_j^{b-2}$ by repeated projection. If the two signed transfers agree at an early common clock before either next target, (4) there forces $L_j\ge K'$.

Take $W,\epsilon_b$ from [PrefixCapture](PrefixCapture.md) for coefficient $a$ on the whole cycle. Put $\omega_b=\min(\mu(W),\nu(W))$. For all sufficiently large bases (1) there gives $\omega_b>u/K'$. Fix a sufficiently small constant $\eta>0$ with
$$
                         \omega_b-\eta>u/K'.
$$
We exhibit a power $N=b^k$ with $T=N/D<n$ tending to infinity such that more than this required fraction of the integers $\eta T\le j\le T$, **counted relative to $T$**, give an early agreement. Rounding the ends of this interval is harmless.

At order $j$ the signed rule at a nonnegative clock $t$ is
$$
 z'=\begin{cases}
       F(z)+a-s_b(t),&z\ge0,\\
       z+Dj+a-1-s_b(-1-z)-s_b(t),&z<0 .
     \end{cases}                                                   \tag{3}
$$
A miss starts at $z=-1-e$ at clock zero. A hit $(\tau,w)$ starts at $z=w$ at clock $-\tau$ with the signed time digits of ProjectedRecords. Both records give the same phase at every common clock during their transfers. We will use only polynomial positions and times in $n$ with $j/\log n\to\infty$, well inside the order-$j$ charts and before either subsequent target.

## 2. Sizes $o(n)$

Take $N$ the largest power with $N/D\le n/2$, so $T\asymp_b n$. At a miss the first position from (3) is
$$
                         Dj+a-2-F(e)=Dj+o(N).
$$
Thus by clock two its position is still $Dj+o(N)$ uniformly for $j\ge\eta T$.

At a hit, the signed offset at clock zero is $-Dj+O_b(\log j)$. The position at clock one is a constant minus a sum of $\tau$ digit sums, as in [RecurringPassages, (5)](../rivers/RecurringPassages.md). It is negative outside $o(T)$ of the chosen orders, by considering the first digit sum of $Dj$ plus a fixed integer. At clock two it is therefore $Dj+O_b(\log j)$ by (3). All leads and overshoots are bounded independently of $n$ at the given base. The sign exception is simultaneous over the finite list.

Consequently whenever $j/T\in W$, apart from those sign exceptions, both transfers are within $\epsilon_b N$ of $(j/T)N$ at clock two. Their subsequent ordinary paths agree before clock $N$ by PrefixCapture. The number of such orders is at least
$$
                         (\mu(W)-\eta-o(1))T.
$$
This contradicts (2).

## 3. Larger sizes and the first nonnegative clock

Now assume $e/n$ stays bounded below by a positive constant. Both records are misses. Choose powers $N$ with
$$
 N=o(n),\qquad
 \max\{\sqrt{(e+f)\log n},\,|e-f|,\,\log n\}=o(N).
$$
Such powers exist by the assumed bounds, taking for instance the first power above the geometric mean of $n$ and the maximum in the display. Set $A=e/N\to\infty$. Thus $A=o(T)$ and $A\log n=o(N)$. For $x=j/T$ put
$$
          v_j=1+\lfloor e/(Dj)\rfloor,\qquad
          y_j=\frac{v_j Dj-e}{N}=x(1-\{A/x\}).
$$
Here $\{\cdot\}$ denotes fractional part. At $\eta\le x\le1$ we have $v_j=O_\eta(1+A)=o(N)$.

For $y_j\in W$ both signed paths have position $Ny_j+o(N)$ at clock $v_j$. In detail $W$ lies strictly above zero. Discard also $j$ with $0\le x-y_j<\epsilon'$ for a further fixed small $\epsilon'>0$. Up to clock $v_j$ the total effect of the digit sums and constant terms in (3) is $O_{b,\eta}((1+A)\log n)=o(N)$ since the positions and clocks are polynomially bounded. At clock $v_j-1$ the linear approximation is $(y_j-x)N$, strictly negative with the prescribed margin, and all earlier inputs are lower. The same holds for $f$ because $e-f=o(N)$. Induction now justifies the negative formula until that step, and the position at $v_j$ is as claimed, including the initial $-1$. The common positive clock fits $\epsilon_b N$. PrefixCapture gives agreement.

It remains to count these orders. For $j/T\in[\eta,1]$ the pairs
$$
                       (j/T,\{A/(j/T)\})
$$
converge in distribution with normalization $1/T$ to ordinary area measure on $[\eta,1]\times[0,1]$. For rectangles, the Riemann sum differs from the continuous count by $O_\eta((1+A)/T)$ by the number of monotone branches. In the integral substitute $z=A/x$. The weight $A/z^2$ varies by a relative $O(1/A)$ on unit intervals, and the two end pieces together cost $O(1/A)$. This proves the rectangle assertion and hence the claim for all sets with boundary of area zero. Without either truncation, $x(1-u)$ for uniform $x,u$ has law $\nu$. The first truncation costs at most $\eta$, and the condition $xu<\epsilon'$ with $x\ge\eta$ costs at most $\epsilon'/\eta$. It follows that at least
$$
             (\nu(W)-\eta-\epsilon'/\eta-o(1))T
$$
indices give agreement. Choose $\epsilon'$ small enough to keep the factor above $u/K'$ in (2), where $u$ now denotes the orbit size. This is again impossible. The two cases prove the theorem. $\square$

## 4. A moving window

Take a fixed $M>0$, let $H$ tend to infinity, and consider all orders $H\le h\le2H$. Every record of size at most $MH$ at any of these orders occurs already at order $H$ by identical-data projection. Hence the **union** of their sizes has cardinality $O_{b,M}(1)$ by (1).

In particular for any fixed $C_1$ and any $0\le w(H)=o(H)$ there are only
$$
                           O_{b,C_1}(1+w(H))                        \tag{4}
$$
orders in this range at which any positive miss lies within $w(H)$ of $Dh+C_1$. The statement holds with the union over all relevant tags, coefficients $c+1$ and labels at this base. Each fixed deficit in the union can be in the window only at that many orders. For $w(H)=O(\log H)$ this improves the $O_b((\log H)^2)$ estimate of [MovingDeficits](../rivers/MovingDeficits.md). In particular one may discard these orders on each of the intervals of length comparable to $(\log H)^2$ in [NestedPlacements](../rivers/NestedPlacements.md) without losing a positive proportion.

The [finite checks](verify_linear_deficits.py) test the signed release, the rounding of its first positive clock and the distribution reduction to a product of two uniforms. The large-order estimates are hand arguments.
