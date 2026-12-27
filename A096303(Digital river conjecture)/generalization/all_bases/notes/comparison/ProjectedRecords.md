# Separation of records one unit above the first coefficient

Fix a sufficiently large base $b$, $D=b-1$, $s=s_b$ and $F(x)=x+s(x)$. On a minimal rotation orbit of a nonzero stable cycle let $u$ be the orbit size, $\ell$ the full period and $c$ the first exact unit coefficient of [FirstUnitCoefficient](FirstUnitCoefficient.md). Suppose $a=c+1\le C$, with $C$ the raised coefficient. At order $n$ take the exact rule
$$
               x(t+1)=F(x(t))+a-s(t),\qquad
                 x(t)-t+a-1\equiv 2^t p\bmod D .
$$
Use any entry clock through $B=b^n$ and any nonnegative entry at most $n^{12}$, with $p$ on the prescribed orbit. Take nonnegative portions through a first hit of $B$ by its own clock, or a miss at that clock. Record a hit by $(\tau,w)$ at time $B-\tau$ with position $B+w$, and a miss by $[e]$ with position $B-1-e$. Their deadline tags are respectively $2^\tau(\tau+w+a-1)$ and $a-2-e$ modulo $D$.

**Theorem.** For every fixed $0<\delta<1/2$ the following hold, for all sufficiently large bases in terms of $\delta$, then at all sufficiently large orders.

1. For each fixed $M$, at every sufficiently large order, two different misses $[e],[e']$ of the same tag with $e,e'\le b^{\delta n}$ satisfy
$$
                             |F(e)-F(e')|>M .                       \tag{1}
$$
2. At every sufficiently large order there is at most one first hit for each **tag and lead**. The hit list is eventually fixed.
3. At most one **fixed** missed deficit per tag occurs at arbitrarily large orders. The list inside any fixed finite deficit bound stabilizes, and every fixed deficit occurring arbitrarily late occurs at all sufficiently large orders.

The first assertion permits the two deficits to grow with the order. The separation concerns the distance after applying $F$, since the first update across the carry can already combine two deficits. For smaller deficits the [linear-range theorem](LinearDeficits.md) also treats different leads at one tag. We do not deduce a full table at $c+1$.

## 1. The cost of a collision with two long histories

Use the high-record list $\mathcal H_j$ and partial function $G_j$ of [LargeDeficits](LargeDeficits.md) with high-miss threshold $Jb^{j-1}$. Thus a miss is high if the actual position at $b^j$ is at least that threshold. Use the parameters
$$
 \begin{array}{c|cc}
              &J&K\\ \hline
 \ell<b^{3/4} &J_*&\lfloor J_*/3\rfloor\\
 \ell\ge b^{3/4}&\lfloor0.504b\rfloor&\lfloor0.502b\rfloor
 \end{array}
$$
from [PeriodBound, Section 2](../rivers/PeriodBound.md). The single-layer loss
$$
              Z_j=|\mathcal H_j|-|\operatorname{im}G_j^K|
$$
has upper mean at most $u$. In the short case $J_*\gg b/(\log b)^3$ and $u<b^{3/4}$. In the long case $u<b/2$ by [HalfCell, Section 1](../rivers/HalfCell.md). Thus
$$
                         1-u/K>3/1000                               \tag{2}
$$
for all sufficiently large bases. No assumption $C-c=1$ is required.

At order $j+1$ every recorded hit or miss with $e\le b^j/3$ projects with **identical data** to $\operatorname{im}G_j^{b-2}$. This is Section 3 of LargeDeficits. With the larger threshold used here, the final projection is high since $b^j-1-e>0.504b^j$. For a low interior cut the first reduced cell at $c$ with the enlarged entry allowance has peak at most
$$
                 b^j+(2+3\Delta)b^{j-1}+O_b(j)
$$
by HalfCell, where $\Delta=C-a_0=o(b)$. This fits the original allowance for the next excess by [LinearClasses, Section 1](../rivers/LinearClasses.md). Hence after restoring the prefix, all remaining peaks are below $(b-1+1/4)b^j$ at large bases, even with a single reduced cell left. This excludes the proposed endpoint. Thus all the required cuts are high and the projection argument applies.

If $Z_j<K$, every member of $\operatorname{im}G_j^{b-2}$ lies on a cycle of $G_j$. Otherwise it has a chain of at least $b-2$ steps leading to a nonperiodic vertex. A longest transient then has at least $K$ vertices missing from the $K$th image, by the backward-length argument of LargeDeficits, Section 4. In particular $G_j$ acts injectively on these projected records and each has a high successor.

We need a larger loss for two vertices that have the same successor. Use the maximal partial function convention of LargeDeficits: take the signed deterministic step whenever it stays within its charts and produces a high record in the list. Each realized high-to-high step is present and a high cut followed by a low one cannot have a successor. In particular two vertices whose transfers coincide early in the chart either have the same image or both have no image.

On each component of the underlying undirected graph of $G_j$, count the vertices outside the image of $G_j^K$ if the component has no cycle, and outside the image of $G_j^{b-2}$ if it has a cycle. Denote the sum by $L_j$. Then
$$
      |\mathcal H_{j+1}|\le|\mathcal H_j|-L_j+u,\qquad
                 \limsup_{T\to\infty}\frac1T\sum_{j\le T}L_j\le u .
                                                                    \tag{3}
$$
Indeed a path producing a record at order $j+1$ with any low cut between two and $K+2$ gives one of the at most $u$ shifted outcomes in HalfCell. Otherwise the high record at cut $K+2$ lies in the $K$th image and determines the continuation. If its component contains a cycle **all subsequent cuts stay high**, since the forward orbit cannot hit a vertex with no successor. In that case the terminal record projects to the last cell, hence belongs to the $(b-2)$nd image in that component, with exactly the same data. Before the terminal cell an early hit of the whole target is excluded by the one-cell cap. Adding the bounds and telescoping proves (3).

Suppose $h$ distinct vertices in $\operatorname{im}G_j^{b-2}$ have the same image or all have no image. Then
$$
        L_j\ge (h-1)K,\qquad
        h\ge2\quad\Longrightarrow\quad L_j\ge K'=\min(2K,b-2).
                                                                    \tag{4}
$$
At most one can be periodic. For each nonperiodic vertex take a longest chain of predecessors ending there. Its length in edges is at least $b-2$. No two of these chains can meet. Otherwise one specified nonperiodic vertex would lead to another, impossible for missing images and forcing a cycle through the later vertex for equal images. The first $K$ vertices of each chain have backward lengths below $K$, and in a cyclic component we can use the first $b-2$ instead. Thus if there is a periodic member of the group, all other members contribute $b-2$ each. Otherwise all $h$ contribute at least $K$ each. This proves (4).

For later use set
$$
           \lceil\delta n\rceil+3\le j<n .                          \tag{5}
$$
Any two records at order $n$ under consideration project together with identical data to $\operatorname{im}G_j^{b-2}$ throughout (5), since $b^{\delta n}<b^j/3$. We have $u/K'=o_b(1)$ for short cycles and $u/K'\le b/(2(b-2))$ for long ones. Thus for $\delta<1/2$ fixed a positive proportion of the $n$ orders satisfy (5) and $L_j<K'$. Two distinct records that agree early in their transfers on almost all of (5) would contradict (4). This argument also permits any $\delta<1-u/K'$ at the given base.

## 2. Varying the signed order

For the early part of a transfer at order $j$ the signed rule is
$$
 z'=z+\sigma_j(z)+a-\sigma_j(t),\qquad
 \sigma_j(z)=
 \begin{cases}
 s(z),&0\le z<b^j,\\
 Dj-1-s(-1-z),&-b^j\le z<0 .
 \end{cases}                                                       \tag{6}
$$
Start at $(0,-1-e)$ for a miss or at $(-\tau,w)$ for a hit. This is the deterministic rule of the high cuts, with time relative to the preceding deadline. For each fixed finite number of steps the formulas stay in their charts throughout (5): the deficits are below $b^j/3$, the hits have fixed bounds by FirstUnitCoefficient, and each step changes the state by $O_b(j)$ in the chart. No next target is reached in these steps.

For two misses write $H=Dj$. At time one the two states are
$$
                           H+a-2-F(e),\quad H+a-2-F(e').            \tag{7}
$$
We claim that when $|F(e)-F(e')|\le M$ and the tags agree, the fraction of $j$ in (5) on which the two transfers can have distinct successors tends to zero. We give a digit argument uniform in the choice of the two deficits.

Fix a finite number $l$ of subsequent steps. As $j$ runs through (5), the residues modulo any fixed power of $b$ of the first path's successive inputs starting at time one converge jointly to independent uniform residues. To see this first pass to a subsequence on which $e/n$ has a limit in $[0,\infty]$. If it tends to infinity, all these states are negative, since $e$ dominates every fixed multiple of $n$. If $e=O(n)$, the inputs have size $O_l(n)$, and the successive negative steps increase $z$ by $Dj+O_{b,l}(\log n)$ while nonnegative steps add $O_{b,l}(\log n)$. Except in $O_{b,l}(\log n)$ positions near $vDj=e$ for $1\le v\le l+1$, the signs are therefore constant on a bounded number of successive intervals. More precisely, the first positive state occurs when $vDj>e$, up to this exception, and remains positive on the fixed observation range. On any of the remaining intervals whose lengths are a positive fraction of $n$, the first state (7) has uniform limiting digits since $(D,b)=1$.

Here is the full joint-law argument, also for the negative inputs. Let $\phi(z,t)$ denote the change in digit sum on adding $t$ to a base-$b$ digit string, as in [CarryAction](../rivers/CarryAction.md). At negative integers use their strings with high digits eventually $D$. Whenever the two signed positions remain inside the chart, the difference of $\sigma_j$ at the **same** order on positions of the same sign is exactly this $\phi$ of the first position and the difference. This follows by complementing both strings in the negative case. In passing from order $j$ to $j+1$, add $D$ for each negative position input and subtract $D$ for each negative clock. Thus the vector of successive inputs at $j+1$ is the triangular translate (1) of CarryAction applied to that at $j$, with deterministic translation coordinates
$$
          a_i'=D+\sum_{v<i}D
                 (\mathbf1_{z_v<0}-\mathbf1_{t_v<0}).
$$
The sum here begins with the first observation in (7). On a fixed sign interval these coordinates are constant, the first is $D$, and the update holds except for a negligible fraction of endpoints. The first marginal is Haar in the limit. Sections 3–4 of CarryAction with a one-point base give the product law on each such interval. Shorter intervals with total length $o(n)$ may be discarded, by taking a further subsequence of normalized lengths. This argument applies to every subsequence, and gives the asserted uniformity.

For equal tags the gap in (7) is a multiple of $D$. Couple the two paths using [LocalMeeting, Section 1](../rivers/LocalMeeting.md) on the next $l$ steps with modulus $b^{\lceil 2\log_b l\rceil}$. Whenever the low digits of the first input plus the signed gap stay in this modulus interval, higher digits cancel in the difference of the two updates. The signs cannot differ there, since crossing zero would cross a multiple of that modulus. Thus the same coupling works for (6). Conditional on any fixed bounded gap, or by a finite union over its possible values, the upper limiting fraction not yet equal is $O_b((1+M)/\sqrt l)$ for a fixed choice of gap, using subsequences to fix the gap. Let $l$ increase after the height limit. A common state before the next target makes two defined successors equal. This proves the claim and contradicts Section 1 if such pairs occur at arbitrarily large $n$.

## 3. Equal leads

For a fixed lead $\tau$ the state just after a hit is at time $1-\tau$ and equals
$$
                   -Dj+F(w)+a+1+s(\tau-1).
$$
For equal tags and equal leads the difference between the two $w$ is divisible by $D$, since the phases at the hits are stable and doubling is invertible there. Hence the two displayed states have bounded difference divisible by $D$.

In Section 2 the first translation is now $-D$. Up to and including clock zero the state is $-Dj+O_b(\log j)$ and negative. At clock one the formula of [RecurringPassages, (5)](../rivers/RecurringPassages.md) is a constant minus the sum of $\tau$ digit sums, the first evaluated at $Dj$ plus a fixed constant. This is negative outside $o(n)$ orders in (5), by sampling the low digits of that first argument. At clock two the position is $Dj+O_b(\log j)$ and stays positive for each fixed further observation range. Discard the exceptional signs and their immediate neighbors in the order parameter. The triangular-translation proof again gives independent uniform low residues because the first shift is prime to $b$. The same coupling contradicts injectivity for two distinct hits of one lead and tag. All hit pairs lie in a finite rectangle at the fixed base, so subsequences with fixed pairs suffice.

Identical-data projection in Section 1 makes the finite hit lists nested eventually. It also makes presence of any fixed miss nested once its deficit fits the projection bound. This proves the last two assertions. $\square$

The [integer checks](verify_record_separation.py) test signed translation of the order, the tag arithmetic and the dependence of the loss on long predecessor chains. The argument does not assume an upper density bound on the size of the record lists themselves.
