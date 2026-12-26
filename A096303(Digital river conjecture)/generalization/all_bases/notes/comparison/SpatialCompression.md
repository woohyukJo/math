# Compression from a spatial prefix of large digit sum

Let $b\ge2$, $D=b-1$, $s=s_b$ and $F(x)=x+s(x)$. Fix integers $A,I\ge0$ and a constant $C>0$. For $M=b^n$ consider the ordinary comparison
$$
 x(t+1)=F(x(t))+a-s(t),\qquad |a|\le A.
$$
Use all integer starts $0\le t_0\le I$, $0\le x(t_0)\le CM$. A negative output ends a nonnegative path.

**Theorem.** There is a constant $p$ depending only on $b,A,I,C$ such that the total number of distinct positions at $M$ is $O((1+n)^p)$. More precisely one may assign each starting point a record at some clock $t_0\le t\le M$, through which the comparison stays nonnegative, using a total of $O((1+n)^p)$ records $(a,t,x(t))$. Up to its record the path stays below $C'M$ for a fixed $C'$. This formulation works unchanged if after leaving a larger chart one uses any deterministic continuation.

No growth threshold or phase hypothesis is required. The time of the record is allowed to depend on the start. The spatial prefix supplies a large enough coefficient even when $a$ itself is very small.

## 1. Choosing a cell for each starting height

Take a fixed positive integer $K$ so large that
$$
 K-A-\max_{0\le i\le I}s(i)\ge A_0,\qquad
 K-A\ge27D,
$$
where $A_0$ is the unit-stride recovery coefficient of [FastStride](FastStride.md). Also take $K$ larger than every digit sum up to $\lceil b C\rceil+1$.

An initial height $x$ with $s(x)<K$ can be recorded immediately. There are $O((1+n)^{K-1})$ such heights since their digits are specified by fewer than $K$ units distributed over $n+O(1)$ places.

For every other height use the shortest leading prefix $j$ whose digit sum is at least $K$. Write
$$
 x=jT+z,\qquad T=b^k,\qquad 0\le z<T .
$$
Then $K\le s(j)\le K+D-1$ and $T\le M/b$ by the last size requirement on $K$. There are polynomially many choices of $(j,k)$ in $1+n$ by the same counting argument. If $T$ is bounded by a sufficiently large fixed constant, record all $T$ possible heights in this cell immediately.

## 2. Reaching its right boundary

For the remaining cells put $z_t=x(t)-jT$. Until departure,
$$
 z_{t+1}=F(z_t)+a+s(j)-s(t)
 \ \ge\ F(z_t)+A_0-s(t-t_0).
$$
The inequality uses subadditivity. Recovery keeps $z_t$ nonnegative up to a hit of $T$. If the hit does not occur by clock $T$, then $z_T\ge T-O(1+\log T)$, since $t_0$ is bounded. Record that position. If the hit occurs by $T$, its excess is $O(1+\log T)$ by the same digit split.

## 3. A short list of records after a hit

Write $w=x-(j+1)T$ after the hit. At $|w|<T$ the two exact rules are
$$
 \begin{aligned}
 w'&=F(w)+a+s(j+1)-s(t) &&(w\ge0),\\
 v'&=F(v)-a-s(j)-s(T-1-t),\qquad v=-1-w &&(w<0)
 \end{aligned} \tag{1}
$$
on inputs $t<T$. In particular the second coefficient is at most $-27D$. The first coefficient is at most $A+K+D$ by $s(j+1)\le s(j)+1$.

Mark the integers $t$ with $s(t)\le p_0=A+K+D+27D$. Record the first mark at or after the hit, or clock $T$ if earlier. All intervening updates, if any, lie in a single open gap between marks. By [SparseClocks, Section 2](../rivers/SparseClocks.md) their costs are $p_0+s(t-t_*)$ where $t_*$ is the preceding mark. The first line of (1) therefore also has coefficient at most $-27D$ after that clock translation. At a change of sign the new magnitude is $O(1+k)$ from the formulas. The coefficient $a+s(j+1)$ is bounded on both sides independently of $j$.

The increasing and decreasing bounds of [ExplicitCeilings, Section 1](../rivers/ExplicitCeilings.md) give $|w|\le C_1(1+k)$ through the record. This is strictly smaller than $T$ when its fixed cutoff in Section 1 is sufficiently large, verifying the two cells by first crossing. In particular $x(t)\ge0$ throughout. There are at most $\binom{k+p_0}{p_0}$ marks below $T$. This bounds the number of records in each cell by a polynomial in $1+k$. Also $x(t)\le CM+2T$ up to the record.

Combining with the spatial count proves the record assertion. Each record determines the endpoint uniquely if the path is present there. $\square$

In [EntryExponent](EntryExponent.md) the entries to a whole interval of clocks can have polynomial size in the original digit length $h$. This theorem replaces their number by a polynomial in $\log h$ at a common aligned origin.
