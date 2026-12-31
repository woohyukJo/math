# A potential on spatial blocks with a full clock row

**Status.** Hand inequality for a fixed base and finite integer certificates. Grouping consecutive clocks forces one common high digit cost during a row. This gives a lower bound on the first coefficient of speed $b$ and, in the opposite direction, an estimate on a deficit before a carry. [FiveSteps](../rivers/FiveSteps.md) uses the two estimates for small bases.

Let $b\ge11$, $D=b-1$, $s=s_b$, $r=D/b$, and
$$
       S(n)=\sum_{j=0}^{n-1}r^{s(j)},\qquad L=S(b).
$$
Thus $S(b^n z)=L^nS(z)$ for integers $n,z\ge0$. Fix the representatives $d_i$ on a nonzero stable doubling cycle, of period $\ell$, with $d_{i+1}\equiv2d_i\bmod D$. Two rules on nonnegative portions will be used.

* Forward, the clock increases from $t$ to $t+1$, the phase is $x-t+a-1\equiv d_i$, and $x'=x+s(x)+a-s(t)$.
* Reverse, the clock decreases from $t$ to $t-1$, the phase is $x-t+a+1\equiv-d_i$, and the update has the same expression.

Here $a$ is integral. In both cases the index $i$ increases by one. Take spatial block size $P=b^k$ and clock word length $h=b$ in the forward case and $h=1$ in the reverse case.

## 1. A test on a finite graph

For integers $0\le x<P$ assign values $H(x,i)\in[0,C]$ with $H(x,i)=0$ if $x<W$. Require $0<W<P$, $C>0$ and, with $R=r^{-2D}$,
$$
           r^{kD-W-1}\ge(1+R)C,\qquad r^{W-P}\ge1+R.               \tag{1}
$$

At slot $u=0$ in a word start with price $H(x,i)$. Also allow any slot $0<u<h$ starting with $x<W$ at price zero. For every integer $\delta$ satisfying
$$
 \delta+x\equiv
 \begin{cases}
     d_i+1+u &\text{forward},\\
     -d_i-1 &\text{reverse}
 \end{cases}
 \pmod D,
$$
start at $x_u=x$. For $v=u,\ldots,h-1$ pay and move by
$$
                  r^{s(v)-\delta},\qquad
                  x_{v+1}=x_v+s(x_v)+\delta-s(v).                  \tag{2}
$$
The phase index advances on each step. Stop at the first of the following events. The initial price plus all payments so far must cover the indicated target value.

| Event | Target value |
|---|---:|
| Exit below zero | $0$ |
| Exit at or above $P$ | $C$ |
| No exit through slot $h$ | $H(x_h,i+h-u)$ |

All phase indices are read modulo $\ell$. One may stop the check once the initial price and payments already reach $C$. To bound the range below, impose also
$$
           H(x,i)\ge H(y,j)\qquad(0\le y\le x-8Dh,\ \text{all }i,j).
                                                                    \tag{3}
$$
Indeed if $\delta<-(k+8)D$, each step within the block decreases the state by at least $8D$. For slot zero (3) suffices, and for the other starts the state remains below $W$ or leaves through zero. Large positive $\delta$ are excluded by the first payment alone.

## 2. Lifting the table to arbitrary height

Assign a spatial block of index $j\ge0$ the weight
$$
  p_j=r^{s(j)},\qquad
  \lambda_j=\min_{0\le l\le j}p_{j-l} R^l,\qquad
  \epsilon=\frac1{(L-1)(L^2-1)}.
$$
For **every** integer $n\ge0$ one has
$$
         (1-\epsilon)S(n)\le\sum_{j<n}\lambda_j\le S(n).            \tag{4}
$$
For a strict reduction from some $l>0$, let $v$ be the highest differing place of $j$ and $j-l$. Writing $j=z b^v+u$, we have $z\ge1$, $l\ge u+1$ and $s(j-l)\le s(z)-1+Dv$. Thus $2l<v$ and $u<\lfloor(v-1)/2\rfloor$. For each such suffix the total loss is at most the sum of $p_z$ over positive prefixes $z$ occurring below $n$. If the last prefix is $z_*$, this is at most $S(z_*)\le S(n)/L^v$ since $p_{z_*}\le p_0$. Now sum $\lfloor(v-1)/2\rfloor L^{-v}$ over $v\ge1$ to obtain (4).

Inside a spatial block with index $j$ and a clock word with index $q$ set $\delta=s(j)+a-s(q)$. At a position $jP+x$ and slot $u$ define $H_0=H(x,i)$. For $u>0$, use the hypothetical trajectory (2) from the current state through its first exit or the word end. Set $H_u$ equal to its target value minus the remaining payments, truncated below at zero. All these heights are between zero and $C$, and are zero at $x<W$ by the suffix tests. The phase condition for (2) holds since $P\equiv h\equiv1\bmod D$. On a step within the block the increase from $H_u$ to the next internal height is at most the payment. At slot zero this follows from the full-word test. At a word boundary the new internal height is the table value, independent of the new $\delta$.

On the full trajectory put
$$
                \Phi=C\sum_{m<j}\lambda_m+\lambda_j H_u .
$$
Then
$$
                         \Phi'-\Phi\le r^{s(t)-a}.                  \tag{5}
$$
A step to a lower block cannot increase $\Phi$. For a step within the block, or one leaving through the top into the zero part of the next block, use the preceding payment bound multiplied by $\lambda_j\le p_j$. Indeed $p_j r^{s(u)-\delta}=r^{s(t)-a}$. For the exit, the target in the old block is $C$.

If the step reaches block $j+l$ for $l\ge1$, its gain is at most
$C p_j(1+R+\cdots+R^l)\le C p_j(1+R)^l$. Write $J$ for the actual jump. The right side of (5) is $p_jr^{s(x)-J}$. For $l=1$ and new remainder at least $W$ we have $J\ge W+1$. For $l\ge2$ we have $J\ge(l-1)P+1$. The latter case needs
$$
               r^{kD-(l-1)P-1}\ge C(1+R)^l .
$$
At $l=2$ multiply the two inequalities of (1), and thereafter use $r^{-P}\ge1+R$. This proves (5) in all cases. The reverse rule has only one slot and never needs an internal height for a negative clock.

In particular at any observed position $X$ one has
$$
       (1-\epsilon) C S(\lfloor X/P\rfloor)
            \le\Phi(X)\le C S(\lfloor X/P\rfloor+1).                \tag{6}
$$

## 3. Two consequences

**Speed.** For a forward table the first exact coefficient $g$ of speed $b$ on every rotation orbit satisfies
$$
                           r^{-g}\ge (1-\epsilon)C/L^{k-1}.        \tag{7}
$$
Indeed a passage from $o(T)$ to at least $bT-o(T)$ in $T$ steps along unbounded powers $T=b^n$ pays at most $r^{-a}L^n$ by (5). This clock bound holds also on translated intervals by using the low $n$ digits. The lower estimate at the end in (6) gives $(1-\epsilon)C(L^{n+1-k}-o(L^n))$ and the initial estimate is $o(L^n)$. For the error terms, any $o(T)$ consecutive indices have weight $o(L^n)$ by covering with two intervals of width $T/b^j$ at a time, first fixing $j$ and then letting $j$ grow. Now use [FastLines](FastLines.md) for the passage at $a=g$.

**Reverse.** Take a reverse table at $k=3$ and $a=-A$. Consider a portion starting at height at most $K+b$ with decreasing clocks all below $K+b^2$, where $K\ge b^4$. The following finite test ensures that its entire peak is strictly below $.975 bK$:
$$
 (1-\epsilon)S(\lfloor .975 j\rfloor)>
      S(\lceil(j+2)/b\rceil)+\frac{r^A L^2}{C}S(j+2)
                    \qquad (b^2\le j<b^3,\ j\text{ integral}).     \tag{8}
$$
Take $m\ge0$ and $j$ in the indicated range with $jb^{m+2}\le K<(j+1)b^{m+2}$. The initial number of blocks in the upper bound of (6) is at most $\lceil(j+2)/b\rceil b^m$, and the clocks cost at most $r^A L^{m+2}S(j+2)$. Attaining $.975 bK$ would give at least $\lfloor .975 j\rfloor b^m$ full blocks on the lower side. Divide by $CL^m$ to contradict (8).

## 4. Integer implementation

[The C program](block_potentials.c) takes the radix, the least phase, a flag for reverse motion, $k$, $W$ and an integer cap in units of $10^{-8}$. The [driver](../rivers/verify_short_carry.py) supplies the cap and checks (1) even at that cap. It verifies (7) or (8) at the actual certified value $C$.

Use a graph with nodes $(x,i)$, with the tests of Section 1 as weighted edges. The slot-zero edges start at their nodes, while suffix edges from $x<W$ start at price zero. An upper exit goes to a terminal node and (3) adds free edges. The proposed potential comes from shortest distances, starting at all nodes with $x<W$. For the free edges it suffices to visit each new initial interval of destinations once, since distances in Dijkstra's algorithm are read in increasing order. Truncate at the lesser of the terminal distance and the cap.

The last scan checks the candidate independently of the method of finding it. It tests (3) by a running maximum over earlier positions, including every phase. It checks all initial zeros, all remaining edges at slot zero and all the required suffixes. Each payment uses a lower rounding to units of $10^{-8}$, starting from one and multiplying by $D/b$ or $b/D$ with integer division at every step. The positive cutoff for $\delta$ uses the first negative exponent whose rounded value reaches the cap. At a still larger payment the edge is automatic. Targets are bounded by $C$, and the final scan permits no decrease of a proposed node price or terminal value.

The cap is at most $10^{15}$ in scaled units. A multiplication before division is bounded by $128\cdot10^{15}$, and a running sum is stopped on first reaching the cap. All of this fits signed 64-bit integers. Array bounds on $P$, $P\ell$, the power table and the digit sums are checked or follow from $b\le127$, $k\le5$. The driver evaluates the geometric sums and comparison with the cap by rational arithmetic. For (8) it uses the common denominator $b^{3b}$ for all the individual digit weights needed.

## Lean verification of the forward bound

For the forward direction only, [the checker](../../lean/Classification/General/BlockCheck.lean)
separates the search for a potential from its mathematical use. Its input
includes a candidate height array. It verifies the free jumps and the
local inequalities before applying the bound to an exact path. The
proof absorbs the two endpoint errors in a strict price margin.

[The roster](../../lean/Classification/General/BlockCover.lean) checks
by kernel reduction that 60 jobs cover every group requested by the
45 rows left after the one-digit test. A group-specific job can serve
only its designated phase class. The arithmetic on the large arrays
uses `native_decide`. [The aggregate theorem](../../lean/Classification/Native/BlockData.lean)
therefore depends on `Lean.ofReduceBool`. It supplies the coefficient
bound for slope $b$ in all 1,142 rows of the finite table. This is one
input to the coalescence argument.
