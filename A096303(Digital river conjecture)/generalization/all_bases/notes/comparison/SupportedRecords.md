# Attainment and finite records at every strictly supported slope

**Status.** Hand proof candidate. Work at any fixed base $b\ge3$ with $D=b-1$, $s=s_b$ and $F(x)=x+s(x)$. Fix one minimal rotation orbit $\mathcal P$ of the stable lifts modulo $D$ under multiplication by $2^{b^n}$ for all large $n$. In the exact comparison use
$$
        x(t+1)=F(x(t))+c-s(t),\qquad x(t)-t+c-1\equiv2^t p\bmod D,
                         \qquad p\in\mathcal P .                    \tag{1}
$$
Stop at a negative output. Suppose $(c,v)$ has strict support as in [TwoWeights](TwoWeights.md) for the **exact** rule on this orbit. Write
$$
              U=b^v,\qquad S=b^n,\qquad L=b^{n+v}=US .
$$
The exponent $v$ is fixed while $n$ increases. In particular we may take every $b\ge11$ and every integer $v\ge1$ with $c=g_v$ from [FastLines](FastLines.md), writing $g_1=g$.

## 1. Result

The least coefficient for the limiting line is also the least integer admitting a single infinite trajectory with $x(t)/t\to U$ on this orbit. There is such a trajectory for every phase parameter in the orbit. The trajectory can be taken to satisfy
$$
                       x(t)=Ut+O_b(1+\log(2+t)).                   \tag{2}
$$
Constants may depend on the fixed comparison data and the finite starting point.

More precisely, from entry at any clock in $[0,S]$ with height at most $n^{12}$ form the list $\mathcal D_n$ of the following records, without multiplicities:
$$
 \begin{array}{ll}
  (\tau,w)&\text{first hit of }L\text{ at }S-\tau
                            \text{ with height } L+w,\quad \tau,w\ge0,\\
  [d]&\text{no hit, present at }S,\quad x(S)=L-1-d,\quad 0\le d\le n^5 .
 \end{array}                                                        \tag{3}
$$
For all sufficiently large $n$ this is one nonempty finite list $\mathcal D$. Every trajectory supplying a record then continues indefinitely with (2). Every fixed infinite path of this speed has a record at every sufficiently high order. No assertion is made that every input of polynomial height must supply a record.

The **tag** of a record is its normalized phase advanced to the deadline, namely $2^S p$. It is determined by the data:
$$
         2^\tau(\tau+w+c-1)\quad\text{or}\quad c-2-d \pmod D .
$$
Every tag occurs equally often. For each tag there is at most one record among the misses and strictly positive leads combined. A zero-lead hit is allowed. In total there are at most
$$
                    1+\max(0,\lceil(Dv+c)/D\rceil)                  \tag{4}
$$
records of any one tag. For speed $b$ in every base $b\ge11$ this is at most four, and at most three from $b=18$ onwards. If just one tag excludes a zero-lead hit, there is exactly one record per tag on the orbit.

## 2. Two uniform estimates on a cell

The first estimate is that any exact portion in $[0,S]$ from height at most $\theta L$, for some fixed $\theta>0$, has peak at most
$$
                               L+O_b(n).                           \tag{5}
$$
Choose $k$ fixed with $c+1-Dk$ below an unrestricted coefficient for linear peaks in [CriticalSpeed, Section 1](CriticalSpeed.md). There is no hit of $L$ by $(1-b^{-k})S$ for this allowance if $\theta$ is sufficiently small and $n$ is large. Otherwise taking $\theta\downarrow0$ gives a record limit from zero exceeding the line $Ut$ by that clock, contrary to (1) of TwoWeights. For any excess above $L$ on the remaining interval remove the time prefix of weight $Dk$. The first crossing enters with height $O_b(n)$ and the comparison on the excess has unrestricted upper coefficient at most $c+1-Dk$ by subadditivity. This gives (5).

The second estimate is that from height at most $C n$ at a clock $t_0\ge n^2$, the entire peak through $S$ is at most
$$
                              (1-\eta)L                            \tag{6}
$$
with fixed $\eta>0$, for all sufficiently large $n$ for each fixed $C$. This is (3) of TwoWeights. We can decrease $\eta$ to be less than $1/2$. Here and later a portion ending early also satisfies the peak bound.

Use (5) on the successive cells of time length $S$ up to $bS$ with spatial pivots $jL$ at $jS$, $0\le j<b$. From an original polynomial entry of height at most $(n+1)^{12}$ the state in cell $j$ stays below or at
$$
                             (j+1)L+O_b(n).                        \tag{7}
$$
Indeed a nonnegative excess above $jL$ is inherited at size $O_b(n)$ for $j\ge1$, or enters at that size from below. It has **exact** coefficient $c$ on removing the two matching prefixes before a first hit of $(j+1)L$. After the hit apply the same late interval calculation as in (5), directly above $(j+1)L$ with unrestricted upper coefficient at most $c+1-Dk$, since $s(j+1)-s(j)\le1$. In particular the argument does not use an estimate for the ordered upper rule at $c$.

## 3. The finite lists and their permutations

We include details of the stabilization argument of [StableRecords](StableRecords.md) to specify where the new estimates enter.

All hits in $\mathcal D_{n+1}$ belong to $\mathcal D_n$. By (7) the hit of $bL$ must be in the last cell. On the last nonnegative portion above $(b-1)L$ through that hit remove the two prefixes. The entry is $O_b(n)$, and the first hit of the smaller target has exactly the same lead and overshoot. This also bounds every lead and overshoot by a fixed constant.

A record at order $n+1$ requires a preceding record at $((b-1)S,(b-1)L)$. A preceding hit must be in the penultimate cell and projects into $\mathcal D_n$ by the same argument, since $b\ge3$. If no such hit occurs and the position at that cut is below $(b-1)L$ by at least $n^4$, every crossing in the last cell is delayed by $\gg_b n^3$ local clocks and enters with excess $O_b(n)$. Indeed each gain before the crossing is $O_b(n)$, and the same delay follows if the original path starts after the cut. Apply (6) up to a first possible excess $L$. Even the required final miss is impossible. Thus the preceding miss has deficit $d<n^4$ and projects from the penultimate cell into $\mathcal D_n$.

The preceding record determines the next one if it exists. In coordinates $z=x-(b-1)L$, $i=t-(b-1)S$ the transfer from $i=-\tau,z=w$ or $i=0,z=-1-d$ uses
$$
     z'=z+\sigma_{n+v}(z)+c-\sigma_n(i),\qquad
        \sigma_j(w)=s(w\bmod b^j)+\lfloor w/b^j\rfloor .             \tag{8}
$$
Here the two charts have orders $n+v,n$. On every input up to the new record, $-S\le i<S$ and $-L\le z<L$. For the lower bound on $z$ use $bL-1-x$ up to the first hit of $bL$. This nonnegative complement follows the decreasing clock $bS-1-t$ at coefficient $-Dv-c$ from a height at most $L+O_b(n^4)$. By [AnyStride, (2)](AnyStride.md) the peak is at most $L+o(L)$, giving the bound.

Consequently $|\mathcal D_{n+1}|\le|\mathcal D_n|$. When the sizes stabilize, every record must be used as a predecessor, and every miss in $\mathcal D_n$ has $d<n^4$. Now projection from the final cell preserves misses as well, since $(n+1)^4<n^5$ eventually. This proves actual inclusion of the lists, hence equality. For every sufficiently large $n$, (8) permutes the list and advances tags by multiplication by $2^S$.

To see nonemptiness, use the assumed limiting line on $[0,3]$ and trajectories at arbitrarily large $S$ approaching it, with initial height $o(S)$. The bound (7) still holds for this first allowance by (5). We must have $x(2S)\ge2L-n^4$. Otherwise every crossing of $2L$ in the third cell is delayed as above, and (6) contradicts the line at $3S$. The trajectories can be taken present through $3S$ by using a slightly longer limit. On the last nonnegative portion above $L$ ending at the first hit of $2L$ or at $2S$ in the miss case, subtract $L,S$. This gives an element of $\mathcal D_n$.

## 4. A single infinite trajectory

Starting at any record at a sufficiently large order, apply its permutation for the transfers from $(jS,jL)$, $1\le j<b$, to the next cut. Then increase the order by one and repeat. At a cut of index $j$ the two leading digits are equal. Subtracting the prefixes gives (8) even on negative local inputs and just before clock zero on a hit with positive lead. The chart bounds in Section 3 keep all actual inputs nonnegative. Each subsequent cut is farther away than the preceding bounded overshoot. This is exact continuation at the original coefficient. Every tag occurs equally often by transitivity and the permutation, hence all initial phases occur at every stabilized order.

At each cut the error from the line is $O_b(n)$ by the bounded number of steps after any early hit. For the upper error throughout $[S,bS]$ use a subdivision into cells of length $M$ with $M$ a power of $b$ between $C_0 n$ and $b C_0 n$. At each left cut $jM$ use the aligned pivot $jUM$. The first inherited excess is $O_b(n)$ and any crossing from below costs $O_b(n)$ by (7) on the large cells. On the smaller cells the same proof as (7) gives peak at most $(j+1)UM+O_b(n)$. Indeed choose $C_0$ large relative to the step bound, $\theta$ and the linear peak constant after a hit. All fresh crossings are covered by $\theta UM$. After any local hit the linear bound on the last interval uses an entry bounded by the **original** step bound, so the inherited $O_b(n)$ does not accumulate. The time and spatial prefixes have the same integer index even at a high carry. This proves $x(t)\le Ut+O_b(n)$ throughout.

For the lower error apply the subdivision of [AlignedDeficits](AlignedDeficits.md) with $1/2$ replaced in its late peak bound by $1-\eta$. In detail, subdivide each large cell into $b$ equal cells, then repeat down to lengths of order $n$. At any newly introduced cut $I=qM$ the multiplier $q$ is not divisible by $b$. A deficit greater than $r^5$, $r=\log_b M$, delays any subsequent entry above $UI$ in that cell by $\gg_b r^4$ clocks, with height $O_b(r)$. This uses (6) of AlignedDeficits inside the last spatial strip below the pivot, where the prefix weights differ by one. A jump into the strip from lower down has size $O_b(n)$, chosen below $UM/4$ on all the meshes. By (6) here, a deficit at least $\eta UM$ persists at the next endpoint and hence up to the right end of the parent. This contradicts its already proved lower bound when the smallest mesh is chosen with $\eta UM$ larger than that error.

For the common endpoint error choose $C_2 n$ larger than all original cut errors and the maximum step bound times one plus the maximum lead. If $r^5>C_2 n$, the preceding cell has a final nonnegative portion over its pivot with entry $O_b(n)<r^{12}$, by the uniform upper estimate. A deficit at most $r^5$ at its right end thus gives a bounded miss or a hit of bounded lead by Section 3, hence error at most $C_2 n$. If $r^5\le C_2n$ no refinement is needed. This establishes the common allowance at every subdivision. Finally the decreasing-clock bound in [AlignedDeficits, (7)](AlignedDeficits.md) keeps every intervening deficit from the left pivot at most $C_2n+o(n)$, increasing $C_2$ initially to cover new falls. This gives (2).

Conversely a fixed infinite path of speed $U$ is eventually inside the polynomial entry allowance at every high order. If it has no record at a sufficiently large power, its gap exceeds $n^5$. In the next cell (6) on each delayed excess gives a gap at least $\eta L$ at $2S$. The same argument persists to $bS$ and to all further powers, contradicting the limiting speed. Any fixed infinite path of this speed at a smaller coefficient would supply a limiting line with that smaller coefficient, contradicting strict support. This proves the attainment assertions.

## 5. Counting records on one tag

The two collisions in [ExactAttainment, Section 5](ExactAttainment.md) apply to the subset of misses and positive leads. To specify the use of that argument, a positive lead $\tau$ starts with $i=-\tau,z=w$ in (8). For $H=Dn$ the deficit $r=-1-z$ on the next clock, its updates through clock zero, and the following output are
$$
 \begin{split}
 r&=H-2-c-F(w)-s(\tau-1),\\
 r'&=F(r)-c-Dv-s(-1-i)\qquad(i<0),\\
 z_1&=H+Dv+c-2-F(r(0)).
 \end{split}
$$
A miss uses just $r(0)=d$. These are exactly (9) there. Two different records on one tag would collide for some arbitrarily high choices of $n$ by the two constructions there, impossible for (8) acting as a permutation. Presence of a third record of lead zero cannot prevent the collision. At a hit of lead zero one has $0\le w\le Dv+c-1$ by the last input, and $w$ is fixed modulo $D$ by the tag. This proves (4) and the stated uniqueness criterion. At $v=1$ use $c\le\lceil b/2\rceil+8$ for the two numerical bounds.

The [checks](verify_fast_lines.py) test the signed updates, the clock and state powers and the tag arithmetic. The estimates are for the exact comparison. In particular (3) does not assert that every large launch is successful or that physical arrivals always enter this list.
