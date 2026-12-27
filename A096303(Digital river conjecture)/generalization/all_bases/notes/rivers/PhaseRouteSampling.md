# Placing smaller row tests with prescribed carries

Use a sufficiently large base $b$, write $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$ and $T_d(x)=x+s(x)+d$. Fix a nonzero doubling label $\mathcal R$ modulo $m$ with phases $\chi_i=2^i\chi_0$ indexed by $i\in\mathbb Z/\ell\mathbb Z$. A start at drift $d$ has phase $x+d\bmod m$. A meeting permits different step counts.

Suppose a table at some fixed coefficient $A$ as in [TileRanks](TileRanks.md) covers the natural inputs on a positive lower density of heights. Every bounded period has such a table at all sufficiently large bases by [SimultaneousCoverage](SimultaneousCoverage.md). Write $r_*$ for the constrained rank of TileRanks. Thus
$$
                    \sup_{e\ge0}N_e(\mathcal R)\le r_*\mid\ell,       \tag{1}
$$
where the left side counts permanent classes. We give an additional bound on $r_*$.

The smaller tests below can place a carry after a chosen number of cells and use **any** allowed initial coefficient, independently of $A\bmod D$. A fixed positive density of successful tests is more than is needed. Even if successes are sparse, it suffices for their number in $[n,b^n]$ to be unbounded as $n\to\infty$. For a composite period it is useful to combine the differences of phases identified by different tests.

## 1. The smaller tests

Fix constants $0<\eta<1/(10b)$, $M>1$ and an integer $r\ge0$. For an integer $p$ put
$$
               P=b^p,\qquad Q=P/b,\qquad W=b^r P^2.
$$
Choose a local drift $d_0$ and an origin $Z$ satisfying
$$
    P/M\le d_0\le MP,\qquad P\mid Z,\qquad
                  0\le Z\le W-2\eta P^2 .
$$
Use only the ordinary map $T_{d_0}$, up to visits strictly below $W$. At $Z$ put representatives $Z+z_i$, where
$$
             0\le z_i<m,\qquad Z+z_i+d_0\equiv\chi_i\bmod m.
$$

Require the following row property. For each $0\le j\le\eta P$, a point
$$
                  y=Z+jP+u,\qquad 0\le u\le\eta P,\qquad
                            y+d_0\equiv\chi_i\bmod m               \tag{2}
$$
meets the representative $Z+z_{i-j}$ below $W$. There is no requirement on later visits or on any input outside the windows (2).

A nonzero difference $v$ modulo $\ell$ is **realized at $p$** if for some such test two representatives $Z+z_t,Z+z_{t+v}$ meet below $W$. The tests for different $p$ and different $v$ need not agree. In particular this condition does not require all phase pairs at distance $v$ to meet locally.

**Example of the parameters.** Put
$$
  Z=(b-L)PQ,\qquad d_0=P-Dp-B-(b-L),
         \qquad 1\le L\le b,\quad\lceil4b/5\rceil\le B\le b.
$$
Here take $r\ge1$, $M=2$, and $\eta$ sufficiently small at the given base. On the first interval of length $PQ$ after $Z$ the local coefficient is $B$, meaning that the rule in coordinates relative to $Z$ has drift $P-Dp-B$. Thus (2) follows from [LinearRows, Section 3](LinearRows.md) for all sufficiently large $p$. Indeed the common first-hit point in that proof lies strictly inside this interval because the lead is positive. In the next intervals of length $PQ$ up to $P^2$ the coefficients are
$$
           B-1,\ldots,B-L+1=a,\qquad
                  \text{then at }P^2\text{ the coefficient is }a+D-1.
$$
The drop of the prefix digit sum from $D$ to $1$ gives the last change. In particular one can choose the terminal $a$ anywhere from $B-D$ through $B$. More generally $Z=qPQ$ and $d_0=P-Dp-B-s(q)$ work for any $q$ with $(q+1)PQ\le W$. This prescribes the entire subsequent sequence of drifts $d_0+s(q+j)$ through the remaining cells. The row property is proved before the first change. One can also start with any coefficient allowed in Section 1 of LinearRows. Other row theorems suffice when the common visits in their proofs fit before the first prefix change or agree with the prescribed sequence.

## 2. The bound

There exists an integer $K$ depending only on the fixed data, including the lower density in the hypothesis, with the following property. Write
$$
 \mathcal D_n=\{v\ne0:\ v\text{ is realized at at least }K
                      \text{ different }p\in[n,b^n]\}.
$$
For every sufficiently large $n$,
$$
 \boxed{\quad
 r_*\le\max\{|T|:\ T\subseteq\mathbb Z/\ell\mathbb Z,\quad
                           (T-T)\cap\mathcal D_n=\varnothing\}.
 \quad}                                                             \tag{3}
$$
This is the independence number of the graph joining two phase indices whose difference belongs to $\mathcal D_n$. One need only use a subset of the available tests.

In particular if $r_*=\ell$, the number of exponents with **any** realization in $[n,b^n]$ is bounded independently of $n$. Consequently the number up to $X$ is $O_b(1+\log_b^*X)$ with the other data fixed, by splitting into intervals with successive endpoints $n,b^n,b^{b^n},\ldots$. Here $\log_b^*$ counts repeated logarithms to a fixed sufficiently large threshold. If $\ell$ is prime and realizations violate that bound on the intervals, (1) gives one class at every drift. For any period, if all nonzero differences occur in $\mathcal D_n$ for unbounded $n$, the same conclusion follows from (3).

## 3. The common image at the larger height

Put $H=Dh$ and $J_h=b^h+H-A$. For $a\equiv1-A\bmod D$, let $V_h(a)$ be the set of first offsets at $b^{(J_h-a)/D}$ from all inputs of the label below $J_h$ at drift $a$, as in [ExitTiles](ExitTiles.md). Let $c_0$ be the constant in (1) of TileRanks. On the interval $\lambda X/4\le h\le X$, where $\lambda>0$ is a lower bound for the lower density of coverage, take $a_*$ to be the least positive compatible integer at least $c_0\log_b(2X)$. For sufficiently large $X$,
$$
                    |V_h(a_*)|\ge r_*
$$
by the defining rank budget, since $(J_h-a_*)/D<b^{2X}\le b^{b^{a_*/c_0}}$. At every covered height the members of this set have distinct phases $x+2-A\bmod m$ and
$$
                  x=H+O_b(\log X) .                                \tag{4}
$$
This uses the first-offset formula of [LeadGraph](LeadGraph.md). The table is fixed throughout.

We need the following simultaneous injectivity statement. Outside $O_b(\sqrt X)$ exceptional heights in this interval, for every $a_*<d\le\sqrt X$ with $d\equiv2-A\bmod D$ the exit at $b^k$ under $T_d$ is injective on $V_h(a_*)$, where $k=(J_h-d+1)/D$.

For clarity, repeat [ExitTiles, Section 2](ExitTiles.md) with this larger upper limit. For each fixed $d$ use starts below $b^{3X}$ at drift $d-1$. This whole domain is below $b^{k-1}$ and its exit rank at the smallest tested exponent is bounded by [LinearExits](LinearExits.md), since even $\sqrt X$ is negligible compared with a fixed positive power of that exponent. The rank is nonincreasing in the exponent and its image at $k$ contains $V_h(a_*)$. Indeed the latter natural starts belong to the domain at drift $a_*$ and their entrance to the last subblock of width $b^k$ has drift $d-1$ and offsets below $J_h$. If the exponents agree the inclusion is immediate. For injectivity, a collision under $T_d$ through the next block of width $b^k$ gives a strict rank drop at $k+1$, by using the first two children of the latter block decomposition. The exponents $k$ are distinct for distinct $h$ at fixed $d$, so only $O_b(1)$ heights per drift need be discarded. The union gives the assertion.

## 4. Lifting a test

Take $X=b^{2b^n+c}$ with a fixed integer $c$ sufficiently large that $c\ge r+2$ and $b^{c/2}> M$. We use
$$
                          n+k_0\le p\le b^n                         \tag{5}
$$
with $k_0$ fixed and sufficiently large. For the chosen smaller test set
$$
                      U=\lfloor H/W\rfloor,\qquad d=d_0-s(U).
$$
Since $\log_b X=O(b^n)$, we have $a_*=O_b(b^n)$, $s(U)=O_b(b^n)$ and the error in (4) is $O_b(b^n)$. On increasing $k_0$ these give $a_*<d\le\sqrt X$ and the error in (4) is bounded by $\eta P/8$. All these requirements are uniform over the tests.

Suppose
$$
 \begin{split}
   &s(U)\equiv d_0+A-2\bmod D,\\
   &H=UW+Z+jP+u,\qquad 0\le j\le\eta P,\qquad
                        \eta P/4\le u\le\eta P/2 .
 \end{split}                                                        \tag{6}
$$
Then $d$ has the required residue. Throughout the block $UW+[0,W)$ at drift $d$ the local rule is $T_{d_0}$. Every $x$ of (4) has local position as in (2) and its phase is the same locally and globally, since $UW\equiv s(U)\bmod D$. The entire block is far below $b^k$ as $k\asymp_b b^h$ while $UW+W=O_b(X)$. Thus if the selected test realizes $v$ at the pair $t,t+v$, the indices $t+j,t+v+j$ cannot both be present in $V_h(a_*)$ at a covered, nonexceptional height satisfying (6). The row property and the local meeting would contradict the simultaneous injectivity of Section 3.

## 5. Selecting all translations

Fix $v$ with at least $K$ realizations and a desired translation $i,i+v$. For each available $p$ choose a realizing test with pair $t,t+v$. In addition to (6) require $j\equiv i-t\bmod\ell$. We give a bound on the number of heights for which none of these tests works.

Count the full interval $0\le H<b^{2b^n+c+1}=bX$ with independent uniform base-$b$ digits. This enlarges the count and avoids conditioning on $D\mid H$. For each chosen exponent prescribe two bounded sets of digits, working from more significant to less significant.

* At position $2p+r$ prescribe the least digit of $U$ to enforce the first condition of (6), given all higher digits. Prescribe a constant number of the next digits to place $H-UW$ in
$$
                 Z+[\eta P^2/4,\eta P^2/2].
$$
  The interval contains a full grid interval of width $W/b^{c_1}$ for a fixed sufficiently large $c_1$. In particular $0\le j\le\eta P$ for large $p$.
* Choose $c_2$ with $b^{c_2}>\ell$. In positions $p,\ldots,p+c_2-1$ prescribe digits so that $\lfloor H/P\rfloor-UW/P-Z/P\equiv i-t\bmod\ell$, given the higher digits. This is $j$, since $P\mid Z$. Prescribe another fixed $c_3$ digits just below $p$ to place $H\bmod P$ in $[\eta P/4,\eta P/2]$. Again a full grid interval fits.

Every choice is a single prescribed word given the higher digits. Discarding $p<n+k_0$ loses at most $k_0$ exponents. Among the others choose a subfamily whose digit sets are disjoint across **all** tests, including intersections of the upper set for one exponent with the lower set for another. It has size at least $(K-k_0)/C_1$ for a fixed $C_1$. Indeed each of the two bounded intervals around $p,2p+r$ meets those of only a bounded number of integer exponents. Greedy selection suffices.

Expose the retained digit blocks in decreasing order, including any intervening digits as needed. Each success indicator has constant conditional probability given all higher digits, so the indicators are mutually independent even if the two sorts of blocks are interleaved. With $\rho=b^{-1-c_1-c_2-c_3}$ the count with no successful test for this specified pair is at most
$$
                       bX(1-\rho)^{(K-k_0)/C_1}.
$$
Choose $K$ so large that the sum of these bounds over at most $\ell(\ell-1)$ ordered pairs is below $\lambda X/4$. At least $\lambda X/2$ heights in $[\lambda X/4,X]$ are covered for all sufficiently large $n$. After the $O_b(\sqrt X)$ exclusions of Section 3, one covered height remains where **every** required translated pair has a successful placement. The phase set of $V_h(a_*)$ at this height has size at least $r_*$ and avoids every difference of $\mathcal D_n$. This proves (3). $\square$

The [finite checks](verify_phase_route_sampling.py) compare actual placements, prefix drifts and corrected phases, and test the counting rule for interleaved digit blocks. They do not establish the required unbounded supply of local collisions.
