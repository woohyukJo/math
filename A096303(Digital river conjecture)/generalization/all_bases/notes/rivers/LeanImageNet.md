# A metric net from bounded gaps before digit addition

Fix a radix $b\ge2$, constants $a,c$ and a finite sequence of integer shifts $d_j$. For all sufficiently large $x$ suppose that
$$
 V_0=x,\qquad V_{j+1}=V_j+s_b(V_j)+d_j\quad(0\le j\le n)
$$
are nonnegative integers. Put
$$
 R=V_{n+1}-x+a,\qquad Y=x+c-R-s_b(\max(R,0)).
$$
Suppose a set $F\subseteq\mathbb Z$ contains $Y(x)$ for inputs $x$ of bounded gaps. For every integer $k>0$ there are $L,M$ such that whenever $A+T\le b^p$ and $M(p+1)<T$, at most $T/k$ integers in $[A,A+T)$ have distance greater than $L$ from $F$.

This is [Model.image](../../lean/Classification/General/PreNetImage.lean). It applies to the clock-two expression in [PowerLift](../comparison/PowerLift.md) after translating the input. The [phase version](../../lean/Classification/General/PreNet.lean) takes $F$ to consist of successful values in one phase. Constructing those successes from the terminal records is a separate obligation.

## Concentration and carries

For arbitrary offsets $u_i$ consider $S(t)=s_b(t)+\sum_{i<n}s_b(u_i+t)$. A block of $n+3$ digits of $t$ changing from $b^{n+2}-1$ to $b^{n+2}$ costs at least $n+1$ in the first summand. Every other summand gains at most one. This gives a strict drop regardless of the offsets.

[The concentration estimate](../../lean/Classification/General/PreNetSpread.lean) uses disjoint digit blocks, an integer second-moment bound for their signed indicators and a clipped potential of $S$. For any fixed width, the fraction of $t$ in a complete block for which $S(t)$ lies in an interval of that width tends to zero uniformly in the offsets and the interval. The proof gives an explicit sufficient depth.

## Two scales

Call an aligned interval of length $b^s$ clean if all $V_i$, $0\le i\le n$, and the positive part of $R$ have constant integer quotients upon division by $b^{2s}$ throughout. In a clean block starting at $x$ the deviation of $Y(x+t)$ from $Y(x)+t$ is at most $Cs$, where $C=4(n+2)b$.

Partition the block into children of length $b^w$. At a point outside the carry strips of width $2b^w$ near multiples of $b^{2w}$, each $V_i$ has a single high part throughout that child. Moreover $R(x+t)$ differs from a constant plus $S(t)$ by at most $Cw$. In the whole parent the positive part of $R$ can cross at most one boundary at this scale. If a child fails the quotient test for $R$, every point outside the strips in it must therefore lie in a single concentration window. [Counting these points](../../lean/Classification/General/PreNetScale.lean) charges at most $b^s/(4kw)$ to all unclean children.

For $b^{5j}\le s<b^{5j+5}$ take $w=10(j+1)$. At sufficiently large scales this [choice](../../lean/Classification/General/PreNetScales.lean) also makes $4kwCs\le b^w$. For the number $h$ of holes in $[Y(x),Y(x)+b^s)$ the [inductive estimate](../../lean/Classification/General/PreNetDescent.lean) is
$$
 ks h+b^s\le s b^s.
$$
The base scales use the bounded-gap assumption. At each larger scale the two losses are the contaminated children and a translation of at most $Cs$ per child. The saving at scale $w$ pays for both and leaves the stated saving since $2w\le s$.

Finally choose $32kb^s\le T<32kb^{s+1}$ and cover the interval by aligned blocks. The displacements are bounded by a fixed multiple of $p+1$. Choosing $M$ sufficiently large confines any remaining bad blocks to the [outer boundary strips](../../lean/Classification/General/PreNetRoof.lean). The proof uses only kernel-checked arithmetic.
