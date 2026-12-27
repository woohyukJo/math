# A consecutive interval of phase changes at repeated returns

This is a finite lemma about the simultaneous colorings of [SharedColors](SharedColors.md). The only input is the same set $T$ at all the origins. Write $n$ for the period, $r=|T|$ and $q=n/r$. A $T$-coloring of $\mathbb Z/n\mathbb Z$ uses $r$ colors, all different on every translate of $T$. Each color occurs $q$ times. An edge of the circle with index $i$ joins $i$ to $i+1$.

Suppose $L\ge 2n$ and we have $T$-colorings $\gamma_j$, $0\le j\le L$, with
$$
          \gamma_j(i)=\gamma_{j-1}(i+z_j+\mathbf1_A(i)),
    \qquad z_{j+1}=z_j+1,\qquad 1\le j\le L .                       \tag{1}
$$
Here $A$ is a fixed nonempty proper consecutive interval. Write $d=\min(|A|,n-|A|)$ and let
$$
      \mathcal T_n=\{k(k+1)/2\bmod n:k\in\mathbb Z\},
                  \qquad U=\mathcal T_n+[0,d) .
$$
Intervals of integers are meant throughout. Put $R_n(d)=n$ if $U$ is the whole group, and otherwise let $R_n(d)$ be the maximum number of consecutive cyclic residues of $U$.

**Theorem.** If $r>1$ then
$$
              \boxed{\qquad q>R_n(d)\ \ge\
                         \min\{n,d(d+3)/2\} .\qquad}                \tag{2}
$$
In particular $2d<q$. Every transition of the colors is a rotation, even though the maps on indices in (1) are not bijections. The initial coloring has a single color across each connected component of the edges indexed by a translated or reflected copy of $U$. Conversely, with the orientation and translation specified in Section 3, this condition on a $T$-coloring suffices for the whole chain.

If $n$ is a power of two, (1) forces $r=1$ for every such interval, even for $d=1$. More generally $r=1$ if $d(d+3)/2\ge n/2$. The period-six example in Section 4 shows a limitation for composite periods with an odd factor.

## 1. Every color except one stays on one side

We may take $A=[0,d)$ by conjugating all indices by a translation. For an interval longer than half the circle first write $+\mathbf1_A=1-\mathbf1_{A^c}$ and reverse all indices. This replaces $T$ by $-T$ and the shifts by $-z_j-1$, so in the normalized problem they may have successive difference $\delta=1$ or $-1$.

In one step write $a(i)=\gamma_{j-1}(i+z_j)$ and $b(i)=\gamma_j(i)$. Then $b(i)=a(i+1)$ on $A$ and $b(i)=a(i)$ elsewhere. Balance implies
$$
                  a(0)=a(d)=b(d-1)=b(d)=c                          \tag{3}
$$
for some color $c$. The number of occurrences inside $A$ of each color is the same in $a$ and $b$.

For another color let $E$ be its set in $a$ and $V=E\cap A$. Its set in $b$ is obtained by translating $V$ by $-1$ and leaving $E\setminus V$ in place, by (3). Both sets meet every translate of $T$ exactly once. Therefore
$$
                      |V\cap(T+i)|=|V\cap(T+i+1)|
$$
for every $i$. This constant is zero or one. Summing over the translates gives $|V|=0$ or $q$. Thus in **both** colorings every color other than $c$ is entirely on one side. The color $c$ occurs inside and outside, by (3). In particular $d$ is not a multiple of $q$ and the count of $c$ inside is $d\bmod q$.

The argument also proves the following restriction for a single step of (1), without a length hypothesis on the chain. In the setting of [CyclotomicRanks, Section 3](CyclotomicRanks.md), a nonempty proper interval whose length is any multiple of the color size is impossible.

## 2. Two consecutive transitions

In the middle coloring of any two successive steps, the first step supplies the split just proved on $A$. The next supplies one on $A+z_{j+1}$, with equal endpoint colors at $z_{j+1},z_{j+1}+d$. Every residue occurs as $z_{j+1}$ since there are at least $n$ such pairs. We know $d<n/2$ or $d=n/2$. If $q\le d$, equality is already excluded, so suppose $q<d$ and choose the pair with $z_{j+1}=q$.

The endpoints $q$ and $q+d$ lie on opposite sides of $A$, so their common color must be the unique split color $c$ from the first step. On both $A$ and $A+q$ every other color thus occurs either zero or $q$ times. On the difference $(A+q)\setminus A$ every other color again occurs zero or $q$ times, because its entire class lies on one side of each interval. This difference has length $q$ and contains $d$, of color $c$. It must therefore consist entirely of $c$, impossible since $d-1$ is also of color $c$ and lies in $A$.

Hence $d<q$. By Section 1 the whole interval is of color $c$ in each step, including the extra endpoint $d$ in (3). We obtain
$$
                         \gamma_j(i)=\gamma_{j-1}(i+z_j)            \tag{4}
$$
everywhere. Already the pair with $z_{j+1}=d$ joins two strings of $d+1$ vertices at one endpoint and gives $2d+1\le q$.

## 3. The exact obstruction from triangular numbers

In the normalized coordinates let $S_j=z_1+\cdots+z_j$, $S_0=0$. By (4) the initial coloring $\gamma_0$ is constant along all edges with indices
$$
                         \bigcup_{j=1}^L(S_j+[0,d)).                \tag{5}
$$
Conversely this condition and (4) give the original equations. Since $z_{j+1}-z_j=\delta$, we have, for an integer $a$ with $\delta(a+1)=z_1$,
$$
                S_j=\delta\big((a+j)(a+j+1)/2-a(a+1)/2\big).
$$
As $j$ runs through $2n$ consecutive integers the triangular terms visit the entire set $\mathcal T_n$. Thus (5) is a translate of $U$ or its reflection, using the extra translation $d-1$ to reflect a length-$d$ interval. A run of $R<n$ edges forces the same color at $R+1$ consecutive vertices. A whole circle forces one color. The first $d+1$ triangular numbers, ending at $d(d+1)/2$, have gaps at most $d$. Adding $[0,d)$ covers at least $\min(n,d(d+3)/2)$ consecutive residues. This proves (2), including the claim for $d(d+3)/2\ge n/2$ since $q\le n/2$ if $r>1$.

For $n=2^a$ the triangular numbers indexed by $0,\ldots,n-1$ alone are all distinct modulo $n$. Indeed for $0\le i<j<n$ the product $(j-i)(j+i+1)$ must be divisible by $2n$ for equality. Its factors have opposite parity and each is strictly between zero and $2n$, which is impossible. For general $n=2^a m$ with $m$ odd, $\mathcal T_n$ is the full inverse image of $\mathcal T_m$ under reduction modulo $m$. The index can be chosen independently modulo $2^{a+1}$ and $m$. In particular the edge computation only needs the odd part, repeated periodically.

The equalities can also be used with the primary levels of CyclotomicRanks. Every difference $1,\ldots,R_n(d)$ within the forced run has to be allowed inside one color class. If a translated copy of $T$ contains two vertices of the same component, this eliminates that tile.

## 4. An application and an example

Take [RowChains, (6)](RowChains.md) and the hypotheses there. If $N\ge2\ell$ and the lifted return rule is $f(i)=i+w+\mathbf1_A(i)$ with one proper nonempty interval modulo $\ell$, take $n=\ell$ and $r=r^\dagger$. The constant $DP+w$ is absorbed into $z_1$. Formula (2) then bounds the number of permanent classes at **all** drifts. In particular a power-of-two period gives one class. One example of the required functional form is
$$
                    v_i=v+\mathbf1_I(i),\qquad e_i=0
$$
with a proper nonempty cyclic interval $I$ and integer $v\ge0$. In fact the first failure index in RowChains gives $h_i=v+\mathbf1_I(i+v+1)$. The conclusion is conditional on the entrance and threshold conditions there and on this shape. No particular pattern of actual thresholds is inferred.

For $n=6$ and $d=1$, triangular residues are $0,1,3,4$. In the normalization $z_j=j$, take $T=\{0,3\}$ and use two colors on the consecutive triples $0,1,2$ and $3,4,5$. All translates have both colors. The edges (5) are monochromatic, so (4) supplies compatible colorings for an arbitrarily long chain. Thus a one-site defect in all the maps need not suffice for all periods.

See the [finite checks](verify_interval_returns.py) for exhaustive small colorings, a comparison with direct pullbacks, and tests of (2) and the triangular residues.
