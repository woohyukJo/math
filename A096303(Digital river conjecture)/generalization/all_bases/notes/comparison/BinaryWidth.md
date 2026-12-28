# Two uniform gaps from the binary order of the cycle

**Status.** Hand argument on every nonzero stable doubling cycle. It improves the uniform lower bounds of [SpeedEnvelope, Section 2](SpeedEnvelope.md) and [UniformHarmonic](UniformHarmonic.md) by one power of the logarithm. In particular the bound at speed $b$ below will not use a distribution theorem for long cycles.

Write $D=b-1$, $R=\lceil\log_2 D\rceil$ and let $x_i=d_i/D$ run through one nonzero stable cycle, with $x_{i+1}=2x_i-\epsilon_i$, $\epsilon_i\in\{0,1\}$. Averages are over a least period. Put
$$
 \begin{split}
   H&=\tfrac12\operatorname{avg}_i\|x_i\|,\qquad
   U=\sup_s\operatorname{avg}_i\{s+x_i\},\\
   \lambda&=1-U=\min_{0\le z<1}\operatorname{avg}_i\{z-x_i\},
         \qquad \Gamma=\lambda-\frac H{1+2H}.
 \end{split}
$$
Here $\|x\|$ denotes distance to the nearest integer. For the identity at the jumps take $z$ approaching a representative from above in the complement of the first average. The minimum is attained at a representative $x_i$.

**Theorem.** We have
$$
             \boxed{\quad\Gamma\ge
                     \min\left(\frac1{24},\frac1{2R}\right).\quad}   \tag{1}
$$
For $R\ge12$ we also have the sharp bound
$$
             \boxed{\quad\lambda\ge\frac1R-\frac1{2^R-1}.\quad}      \tag{2}
$$
Equality in (2) occurs precisely at $D=2^R-1$ on the cycle of $-1$. A local form of (2), with $2^{1-R}$ in place of $1/(2^R-1)$, is given in Section 3. It works on intervals of length at most $2R$ specified without reference to $z$.

## 1. A low minimizing representative

Binary digits of the periodic expansion are the $\epsilon_i$. No constant run has length $R$, since $x_i,1-x_i\ge1/D$ and $D$ is not a power of two on a nonzero stable cycle. No $x_i$ is a dyadic rational. By $x_{i+1}=2x_i-\epsilon_i$ we have $\operatorname{avg}x_i=\operatorname{avg}\epsilon_i$. In particular for a minimizing $z\le1/2$,
$$
                  \lambda=z+\Pr(z<x_i<1/2).
$$
Also $H\le1/6$ since $\|2x\|\le1-2\|x\|$.

Partition the period into blocks of $k$ zeros followed by $h$ ones, $k,h\ge1$. If $z\le1/8$, the last zero contributes to the probability count, and so does the penultimate zero when present. The first case $k=1$ has length at most $R$. A block with two or more zeros has length below $2R$. Therefore $\lambda\ge z+1/R$. The triangle inequality gives $2H\le z+\lambda$, so $\Gamma\ge\lambda-H\ge1/(2R)$.

For $1/8<z\le1/4$ the last zero in each block still contributes. Hence $\lambda>1/8+1/(2R)$. Use $H/(1+2H)\le1/8$. For $z>1/4$ on this side simply use $\lambda\ge z$. These bounds imply both claims in this case.

## 2. A high minimizing representative

Put $\eta=1-z\in(0,1/2)$, $v_i=\{z-x_i\}$. The exact recurrence and its average are
$$
              v_{i+1}=2v_i+\eta-j_i,\qquad
       j_i=\lfloor 2v_i+\eta\rfloor,\qquad
                       u:=\operatorname{avg} j_i=\lambda+\eta .     \tag{3}
$$
A gap is a string of zeros in $j_i$ followed by one positive $j_i$, counting the latter step in the length. Empty zero strings are allowed. Every gap has length at most
$$
                     k=\lceil\log_2(1+1/\eta)\rceil\le R .
$$
Indeed $k$ consecutive zeros would give a final value at least $(2^k-1)\eta\ge1$. Here $\eta\ge1/D$ at a minimizing representative and $D+1\le2^R$.

**Short gaps.** If $\eta\ge1/15$ then $\lambda\ge1/6$. We include the small transition ranges where simply counting positive steps would lose the desired constant.

For $1/3\le\eta<1/2$, mark $v_i<(1-\eta)/2$. Its successor is at least $\eta$ and cannot be marked. These disjoint pairs have mean at least $\eta/2\ge1/6$, and the other values are at least $1/4$.

Below $1/3$ use the following table of lower bounds for $u$.
$$
 \begin{array}{c|c|c|c}
     \eta&\text{gap length at most}&
         \text{following length after a longest gap ending in 1}
          & u\text{ at least}\\ \hline
 [1/15,1/12] &4&\text{unused}&1/4\\
 (1/12,1/7) &4&2&1/3\\
 [1/7,1/6] &3&\text{unused}&1/3\\
 (1/6,1/5) &3&2&2/5\\
 [1/5,1/3) &3&1&1/2
 \end{array}
$$
In fact after a gap of length $q$ ending in 1 the new value is at least $(2^q-1)\eta-1$. There must be another positive step within $j$ clocks if $(2^{q+j}-1)\eta\ge 2^j+1$. This proves all the entries in the third column. In the rows using this column, pair each such longest gap with its shorter successor. A longest gap ending in 2 has enough weight by itself. Counting over the disjoint groups gives the last column. Subtracting $\eta$ proves the assertion. It follows that $\Gamma\ge1/6-1/8=1/24$.

**Longer gaps.** Suppose $\eta<1/15$, so $k\ge5$. We have $u\ge1/k$. Also $2H\le\operatorname{avg}(1-x_i)\le u$, since $v_i=1-x_i-\eta+\mathbf1_{1-x_i<\eta}$. Consequently
$$
 \Gamma\ge u-\eta-\frac{u}{2(1+u)}
  >\frac1{2k}+\frac1{2k(k+1)}-\frac1{2^{k-1}-1} .
$$
The right side is above $1/24$ for $5\le k\le8$. At $k\ge9$ it exceeds $1/(2k)$ since $2^{k-1}-1>2k(k+1)$. This proves (1).

For (2) take $R\ge12$. If $5\le k<R$, then
$$
                 \lambda>1/k-1/(2^{k-1}-1)>1/R .
$$
Check $5,6$ directly, then use $2^{k-1}-1>k(k+1)$ for $k\ge7$. For $k=R$, a gap of length $R$ can start only at $v_i=0$. Otherwise its first $R-1$ zero steps would give
$$
           v_{i+R-1}\ge 2^{R-1}/D+(2^{R-1}-1)/D\ge1 .
$$
There is at most one such start in a period. With at least two gaps the average length is at most $R-1/2$, and
$$
             \lambda>1/(R-1/2)-1/(2^{R-1}-1)>1/R .
$$
With no gap of length $R$ the same estimate holds. With just one gap of length $R$, (3) gives $(2^R-1)\eta=j$ for its last digit $j=1$ or $2$. Thus $\lambda=j(1/R-1/(2^R-1))$. Equality requires $j=1$, hence $2^R-1\mid D$ and $D=2^R-1$. The cycle of $-1$ has this average at $z=1-1/D$, proving sharpness.

## 3. A local inequality valid at every translate

Now $R\ge12$. Put $\lambda_0=1/R-2^{1-R}$. Partition the doubly infinite periodic digit sequence into blocks of zeros followed by ones as in Section 1. Whenever a block consists of the pair $01$ and the representative **at the one** is less than $5/8$, join the pair to the following block. That block begins with at least two zeros, since the next representative is less than $1/4$. Thus the mergers are disjoint and every resulting block has length at most $2R$.

For each resulting block $I$ and **every** $z$,
$$
        \boxed{\qquad
        \sum_{i\in I}\big(\{z-x_i\}+x_{i+1}-x_i\big)
                               \ge |I|\lambda_0 .\qquad}           \tag{4}
$$
Take $0\le z<1$. The summand is $z+\mathbf1_{x_i>z}-\epsilon_i$. For $z\le1/2$ the same count as in Section 1 applies separately to each original block.

For $z\ge1/2$ put $\eta=1-z$. A zero contributes $1-\eta$ and a one contributes $\mathbf1_{1-x_i<\eta}-\eta$. First let $\eta\ge1/4$. All ones except possibly the last in a run have $1-x_i<1/4$. A block of length $n\ge3$ therefore has mean at least $1/2-1/n\ge1/6$. A pair $01$ with high representative at least $5/8$ has mean at least $1/8$, by distinguishing $x_i>z$ at the one. The remaining pairs have nonnegative sum, and after merging their mean with the following block is at least $1/10$.

For $0\le\eta\le1/4$ extra zeros can only help, so retain just one zero and the $n-1$ ones, $2\le n\le R$. The distances of these ones from 1 are $v,2v,\ldots,2^{n-2}v$ with $v<2^{1-n}$. The last is greater than $1/4$. If $j$ distances are strictly below $\eta$, then $0\le j\le n-2$ and the mean is at least
$$
                  (1+j)/n-\min(1/4,2^{j+1-n}).
$$
For $n=2,3$ this is at least $1/12$. Otherwise its minimum occurs at $j=0$ or $n-3$, by concavity before the truncation and increase afterwards. At $n-3$ the bound is at least $1/4$. At zero use $1/n-2^{1-n}\ge\lambda_0$, by checking $n=4$ and monotonicity from five onward. This proves (4).

## 4. Width of the interval between the two speed estimates

Use $\Xi,\Lambda$ from [RotationStep](RotationStep.md) and [RotationIteration](RotationIteration.md). By RotationStep and [BroadRows, Section 2](../rivers/BroadRows.md),
$$
           \beta=\Xi+\Lambda\ge1-U-\frac{H}{1+2H}=\Gamma .
$$
In particular $\beta\ge1/(2R)$ once $R\ge12$. This also bounds the smaller expression $1-U+\Lambda$. Since $a_0/b=-\Lambda+o(1/R)$ by [FasterMargin](FasterMargin.md), the width $\omega=1-U-a_0/b$ in SpeedEnvelope is at least $(1/2-o(1))/R$. In the harmonic scale of UniformHarmonic this yields
$$
                \frac{\beta b}{\log b}\ge
                  \left(\frac{\log 2}{2}-o(1)\right)
                         \frac b{(\log b)^2}.                       \tag{5}
$$
Here all logarithms without a base are natural. These implications are uniform in the labels. The sharpness assertion is for (2), not for $\beta$ itself. For a fixed-base lower bound for the exact fast coefficient see [FastFloor](FastFloor.md).
