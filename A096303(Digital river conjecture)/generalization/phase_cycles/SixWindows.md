# Three exclusions for the base-six clock

Write $s=s_6$, $F(x)=x+s(x)$, $P=6^h$, $Q=P/6$ and $\delta=6^{-7}$. Consider exact nonnegative portions of
$$
 x'=F(x)+a-s(i),\qquad x-i+a-1\equiv 2^i p\pmod5 ,
 \tag{1}
$$
with $i$ increasing by one. A portion ends when a state becomes negative. For this note a hit means an **output** at least $P$.

**Theorem.** From an entry of size $o(P)$ at any nonnegative index, the following hits are impossible for all sufficiently large $h$.

| Case | $a$ | $p$ | Excluded input indices |
|---|---:|---|---|
| I |2|2 or 3|$i\le Q+\delta P$|
| II |3|1|$i\le Q+\delta P$|
| III |3|2|$i\le Q+Q/6+\delta P$|

The proof is a weighted argument with a finite calculation. Its bounds for all exponents follow from three fixed finite inequalities in Section 3. The largest uses 7776 local positions. An exact integer verifier is included. This is the computational part of the base-six argument and has not been formalized in Lean.

## 1. The weight and the spatial cells

Use the following parameters. The clock block length is $M=6^m$, the cell width is $B=6^b$ and $H=5(b+k)-2$. Here $b$ denotes a length in base six. The letter $r$ is a rational weight, unrelated to an initial residue.

| Case | $b$ | $k$ | $m$ | $H$ | $r$ | $D_0$ |
|---|---:|---:|---:|---:|---:|---:|
| I |3|2|2|23|$4/5$|$107/100$|
| II |4|2|2|28|$9/11$|$1025/1000$|
| III |5|4|3|43|$3/4$|$1236/1000$|

Put $w(n)=r^{s(n)}$ and $L=\sum_{j=0}^5 r^j$. The weight of a block $[6^u A,6^u(A+1))$ is $w(A)L^u$. In particular the total mass of the indices $0\le A<P/B$ of the spatial cells is $L^{h-b}$. The available clock weight through the excluded input indices is at most $(V+o(1))L^{h-1}$, where
$$
 V=\begin{cases}
 1+L^{-6},&\text{I and II},\\
 1+r/L+r^2/L^6,&\text{III}.
 \end{cases} \tag{2}
$$
In the first two cases the clocks after the initial $Q$ use a prefix of weight one in the digit sum, which we can bound by dropping the factor $r$. In the third case the next $Q/6$ clocks use a prefix of digit sum 1, and the last $6^{h-7}$ clocks one of sum 2. A final single index costs at most 1.

Call cell $A$ good when
$$
 F(x)\le BA+s(A)+H\qquad(0\le x<BA). \tag{3}
$$
The fraction of cell mass that is not good is at most
$$
 \eta=L^{-k-1}+\sum_{\ell>k+B/5}(1+5\ell/B)L^{-\ell}. \tag{4}
$$
Indeed, for $x=B(A-d)+z$ with $1\le d\le A$ and $0\le z<B$, use
$$
 F(x)\le BA-(d-1)B-1+5b+s(A-d).
$$
For $d=1$ a failure needs $\nu_6(A)>k$, a suffix of $k+1$ zeros. For $d\ge2$ let $\ell$ be the highest differing digit position of $A$ and $A-d$. Then $s(A-d)-s(A)\le5\ell-1$. A failure requires $\ell>k+(d-1)B/5$ and $A\bmod 6^\ell<d<1+5\ell/B$. At most $1+5\ell/B$ low strings occur, each of weight at most 1. This gives the sum in (4) by factorization.

## 2. One passage

Suppose a path has reached $P$. Ignore the cells that contain or precede the initial position. Their mass is $o(L^{h-b})$ by rounding their number up to a power of 6. For each remaining good cell take the last step entering from below $BA$ before the first attainment of $B(A+1)$. From this entry until the upper attainment all intermediate states are in this cell.

A single step from below the cell may skip it completely. With overshoot $v=x'-B(A+1)\ge0$, (3) then gives
$$
 w(A)\le r^{B-H-a+v} w(i).
$$
For one step the overshoots of distinct skipped cells differ by at least $B$. Summing the geometric series, the total skipped mass is at most $\zeta$ times the available clock weight, where
$$
 \zeta=r^{B-H-a}/(1-r^B).
$$

For the other passages charge half of the entry step's clock weight, all of each internal step's weight and half of the last step's weight. The passages are ordered and overlapping steps can only be an exit and the following entry. Thus the total charged is at most the available clock weight, even if the path has downward steps.

On the clock block $i=MJ+u$ let
$$
 y=x-BA,\qquad c=a+s(A)-s(J).
$$
Within the cell a step reads
$$
 y'=F(y)+c-s(u),\qquad y-u+c-1\equiv2^u p\bmod5 . \tag{5}
$$
Here $B\equiv M\equiv1\bmod5$ and $4\mid M$. The cost of a full step divided by $w(A)$ is $r^{a-c+s(u)}$. At the entry step $x<BA$ formula (5) for the update is not used. Put $v=c-s(u)$. Its output $y$ satisfies
$$
 0\le y\le H+v,\qquad y-u+c-2\equiv2^{u+1}p\bmod5 . \tag{6}
$$
The congruence follows from the output at absolute index $i+1$ using the old $J$, even if $u=M-1$. This step costs $\tfrac12 r^{a-v}$ in the same units.

## 3. A fixed finite inequality

We allow the block coefficient to change independently at every clock block boundary. The phase can also be chosen anew within the listed set at a boundary. A downward change of position at a boundary is free. All these permissions enlarge the set of passages. The exact rule is retained **within** a block.

The vertices are a source, the integers $0,\ldots,B-1$ for heights at block boundaries, and a goal for reaching $B$. Use the following operation $\operatorname{run}(y,j,c)$, starting at $0\le y<B$. For $u=j,\ldots,M-1$ in order compute $Y=F(y)+c-s(u)$.

* If $Y<0$ discard the edge.
* If $Y\ge B$ add half of $r^{a-c+s(u)}$ and end the edge at the goal.
* Otherwise add all of $r^{a-c+s(u)}$ and set $y=Y$.

At the end of the block return the current vertex $y$ and accumulated cost. The empty operation at $j=M$ has zero cost. Construct these edges.

1. From the source try $0\le u<M$, $-H\le v\le60$ and $c=v+s(u)$, and every $y$ allowed by (6) for a listed phase. Charge $\tfrac12 r^{a-v}$ and continue with $\operatorname{run}(y,u+1,c)$.
2. From $x$ try $-5b<c\le60$ with $x+c-1$ equal to a listed phase modulo 5. Use $\operatorname{run}(x,0,c)$.
3. From each $x\ge1$ one may go to $x-1$ at cost zero.

The lower cutoff in step 2 is valid because $s(y)\le5b$ throughout the cell. A block with $c\le-5b$ cannot advance at all. Any edge ending at or below its initial height may be discarded by step 3. In step 1 the lower cutoff is necessary for (6). The two upper cutoffs suffice because $\tfrac12 r^{a-60}>2L^{b-1}$ in all three lines. No passage costing less than $2L^{b-1}$ can use an omitted transition. These cutoffs also give $H+v<B$ at entry.

Let $D$ be the minimum source-to-goal cost divided by $L^{b-1}$, capped at 2. The finite inequalities are $D\ge D_0$. The exact results are

| Case | $D$ | Lower bound for $D_0(1-\eta-\zeta V/L^{b-1})-V$ |
|---|---:|---:|
| I | $5525/5124$ | $0.04829$ |
| II | $3492227937814187/3405674267088800$ | $0.00673$ |
| III | $1452366962221869/1175044731270592$ | $0.00424$ |

[The integer verifier](verify_six_windows.py) constructs the indicated edges and computes the distances with nonnegative costs. For $r=n/d$ it multiplies costs by $2(nd)^{80}$, so a half-price $\tfrac12 r^e$ becomes $n^{80+e}d^{80-e}$. Every power used on an edge has $|e|\le80$. The series in (4) is evaluated as a geometric tail and its first moment. The check uses no floating point operations.

For an alternative evaluation, retain the least known cost to reach **at least** each height at a boundary, starting with the source edges. Process input heights $0,1,\ldots,B-1$ in increasing order, propagating each price to its output and every smaller height. It suffices to use each input height once. Indeed a cheapest route can be organized by successive record heights. If a later block begins below the input of a previous block, one can instead drop to that later input for free before the previous block, omitting the intervening costs. Hence the necessary paid input heights can be taken strictly increasing. This gives the same fractions without a shortest-path search.

## 4. Summing over the cells

Each nonskipped good passage costs at least $D_0 L^{b-1} w(A)$. Therefore (2) and (4) imply
$$
 V+o(1)\ \ge\ D_0\left(1-\eta-\zeta V/L^{b-1}-o(1)\right).
$$
Here the factor $L^{b-1}$ converts $L^{h-b}$ to $L^{h-1}$. The positive margins of Section 3 contradict the inequality. The same argument excludes a hit of $P-o(P)$ since a final interval of $o(P)$ positions has negligible cell mass. This proves all three exclusions. $\square$

**Consequence of I.** For $a=2$ in phases 2 and 3 the fastest critical speed in [CriticalSpeed](CriticalSpeed.md) is 1. Indeed [SixExit](SixExit.md) and [SixForward](SixForward.md) give the threshold 2 and the lower speed 1. A speed at least 6 would give a limiting line attaining 1 by normalized time $1/6$ from zero, contrary to I. Equivalently, use the block criterion of [LogarithmicError](LogarithmicError.md) directly with $V=1$, $\beta=1/6+\delta$ and $r=7$ in that criterion. All seven-place clock prefixes at or after this cut have digit sum at least 2, so their excess coefficients are at most 1. Thus an exact portion from height $O(h)$ has
$$
 x_i\le i+O(h)\qquad (0\le i\le P) .
$$
A fresh start at a later index of the same word is allowed. The same upper bound at coefficient one in phases 1 and 4 follows from [CrossingCost](CrossingCost.md) and LogarithmicError.
