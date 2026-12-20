# The exact two-digit transition for the cycle of length two

Use $b=3m+1$, $D=3m$, $M=b^2$, $F(x)=x+s_b(x)$. Take the two starts
$$
 x_0=\delta+m \quad\text{and}\quad x_0=\delta+2m
$$
of the same comparison
$$
 x_{i+1}=F(x_i)+1-\delta-s_b(i). \tag{1}
$$
Call them low and high respectively. Here $0\le\delta\le m$ is integral. We stop on leaving $[0,M)$.

**Theorem.** The table gives the necessary and sufficient condition for a high exit $x_i\ge M$ in every radix $b=3m+1$.

| Initial phase | Condition for the high exit |
|---|---|
|Low| $2\delta\le m$ |
|High| $2\delta\le m+1$ |

In these cases it occurs by $i=M$. Every other case gives a negative value by $i=3b$.

The distinction is sharp. Write $m=2a-1$ and choose the unique separating cost $\delta=a$. Then the high start first reaches $M$ at
$$
 i=(b-a-1)b+2a,\qquad x_i=M.
$$
For $a\ge2$ the low start first leaves at $i=2b-3$, with $x_i=-a$. For $a=1$ it leaves at $i=10$, with $x_i=-3$.

For example in decimal, the rule $x'=F(x)-1-s_{10}(i)$ sends 5 to $-2$ at clock 17 and 8 to 100 at clock 74. The theorem stops at the first exit. A high exit here need not propagate through subsequent powers. The [general threshold](CycleThreshold.md) predicts the center $\delta=b/6+O(1)$ and does not distinguish these two individual phases.

## 1. The block calculation

At clock $i=qb+t$ use $A=\delta+s_b(q)$ and write
$$
 x=t+A+d_i+Dn,\qquad Z=t+A-n,
 \qquad d_i=m\ \text{or}\ 2m .
$$
The $d_i$ alternate. Until exit, the scalar walk of [the threshold note](CycleThreshold.md) has the following increments. The first column gives the current phase.

| Phase | $0\le Z\le m$ | $m+1\le Z\le 2m$ | $2m+1\le Z\le4m+1$ |
|---|---:|---:|---:|
|Low|1|1|2|
|High|0|1|1|

At still larger $Z$ the increments can only increase. For a starting phase $p$ let $G_p(z)$ be the result of $b$ updates of this unrestricted scalar walk from $z$, minus $b$. Until the first high clock carry, this subtraction is exactly the change of coordinates to the next block. Both $G_p(z)$ and $G_p(z)-z$ are nondecreasing by the same property of each single-step map. If the scalar calculation continues past an exit, it is used only as a proposed path to locate that exit.

For $1\le z\le m$, the first part takes $2(m+1-z)-1$ steps from low and $2(m+1-z)$ from high. The next phase is high. The middle part has length $m$, leaving $2z$ or $2z-1$ further steps. We obtain
$$
 \begin{aligned}
 G_{\rm low}(z)&\ge3z-m,\\
 G_{\rm high}(z)&\ge3z-m-\begin{cases}1&m\ \text{odd},\\2&m\ \text{even}.\end{cases}
 \end{aligned}\tag{2}
$$
These are equalities whenever the third part uses only the displayed increments, in particular if $3z\le 2m+1$. Indeed the third part begins at $2m+1$ and the final input to it is at most $2m+1+3z-1$. Also $G_{\rm low}(0)=-m$ and $G_{\rm high}(0)=-m-1$ by truncating the middle part.

For a proposed block started with $n=n_0$,
$$
 n_{\rm end}=n_0-(G_p(z)-z),\qquad
 n_{\rm next}=n_{\rm end}+1 .
$$
The latter identity holds at the ordinary seams $q<b-1$. Within a block the value of $n$ first does not decrease and then does not increase, directly from the increment table. In particular its minimum is attained at an endpoint. The phase at the next block start changes exactly when $m$ is even.

## 2. Away from the separating cost

Suppose $2\delta\le m$. At block starts we begin with $z=\delta$, $n=0$. For $0<z\le\delta$, formula (2) is exact. The next $z$ decreases by at least 1, with only one possible exception, a low block at $2z=m$. In that case the next block is high and decreases it. Once $z\le0$, monotonicity of $G_p(z)-z$ gives a decrease of at least $m$ per block. Thus $n$ remains nonnegative in every block, and the only possible exit is through the top.

For $m\ge2$ at most $\lfloor m/2\rfloor+1$ blocks bring $z$ to at most zero, and four more give $z\le-4m$ if there has been no exit. This takes at most $b-1$ blocks and would force $n\ge4m+4$ at a block start, which is incompatible with $x<M$. For $m=1$ we start at $z=0$ and three blocks already give $n\ge6$.

Now let $2\delta>m$ and exclude the separating cost for odd $m$. First take $m\ge3$. At every block start $z\ge\delta$ and the quantity $G_p(z)-z$ is nonnegative. This follows from (2) at $\delta$ and monotonicity. It is at least 2 on both phases, except possibly for $m$ even, $\delta=m/2+1$ and a high block. In this exception a low block adds at least 2 to $z$, after which the high block also adds at least 2 by (2) at $m/2+2\le m$.

During the first three blocks, $n$ starts at most at 2 and rises at most $\lceil b/2\rceil$ times by one in any block. Thus $x$ before an exit is bounded above even on the proposed path by
$$
 b+(m+2)+2m+D(2+\lceil b/2\rceil)<M,\qquad m\ge3 .
$$
Two increments of $z$ by at least 2 in the first two blocks give $n_{\rm end}\le-3$ in the second and hence a negative output. If the exceptional high block comes first, the first three increments total at least 4. The third endpoint has $n_{\rm end}\le-2$ and low phase, giving $x\le b+(m+2)+m-2D=3-m<0$ for even $m\ge4$. The remaining even case $m=2,\delta=2$ gives the short paths
$$
 \begin{aligned}
 4&\to7\to6\to9\to8\to5\to4\to1\to0\to-3,\\
 6&\to11\to14\to13\to16\to15\to12\to11\to14\to13\to16\to15\to12\to11\to8\to7\to4\to3\to0\to-7.
 \end{aligned}
$$

## 3. Exact separation when $m=2a-1$

At $\delta=a$ the high block fixes $z=a$ by (2) and repeats its starting phase. Hence the starting value of $n$ in block $q$ is $q$, up to the first exit. More precisely the same proposed path within each block is translated by $qb$ in $x$. For the first block let $n(t)$ denote its local count. The first part of the walk takes $2a$ steps, with $n(t)=\lceil t/2\rceil$. The middle part has $n=a$, and the last part decreases the count at low inputs and leaves it unchanged at high inputs. The endpoint count is zero. Thus the path in this block is nonnegative and never reaches $(a+2)b$. Indeed
$$
 x_t=bn(t)+Z_t+d_t,\qquad
 x_t=t+a+d_t+Dn(t)\le b+a+2m+Da<(a+2)b .
$$
It first reaches $(a+1)b$ at $t=2a$. At this even clock $n=a$ and $x_{2a}=2a+a+2m+Da=(a+1)b$. At $t=2a-1$ the phase is low and gives a strictly smaller value, and earlier $n\le a-1$. Translating the blocks now gives the stated exact first hit of $b^2$.

At the low start with $a\ge2$, the first block gives $G_{\rm low}(a)=a+1$ and $n_{\rm end}=-1$. The first segment takes $2a-1$ steps, and the count then stays at $a-1$ for $m$ steps. In the final segment it decreases by one at low inputs only. It first attains $-1$ at $t=b-1$, and the last two values of $x$ are nonnegative. The next block begins in the low phase at $n=0$, $Z=a+1$ and $A=a+1$. Its first segment takes $2a-3$ steps. The middle segment has count $a-2$ and is followed at $t=4a-4$ by a low input. Thus through the first negative value,
$$
 n(t)=a-2-\left\lceil\frac{t-(4a-4)}2\right\rceil
 \qquad (t\ge4a-4).
$$
The increments used here are in the displayed ranges, since at $t=b-4$ the scalar input is $7a-4\le4m+1$. The first count $-1$ occurs at $t=b-5$ and gives a positive value of $x$, as does the following input at $t=b-4$ with $x=3a-3$. At $t=b-3$ the count is $-2$, giving exactly $x=-a$. Neither block can reach $M$ earlier since $n(t)\le a$. For $a=1$ the low path is $2,4,4,3,3,5,5,4,1,0,-3$. This completes the proof. $\square$

## 4. The high hit at the critical cost is transient

The exact hit above does **not** extend to a second power. In fact for $a\ge3$, the high path at $m=2a-1$, $\delta=a$ attains its maximum $M$ exactly once and becomes negative before clock $M$. For $a=1,2$ it also becomes negative before reaching $b^3$.

**Proof.** In the unrestricted update of $Z$, each omitted floor $\lfloor x/b^j\rfloor$, $j\ge2$, adds a nonnegative integer to the increment in the table. At $x=M$ the addition is exactly 1. Since all the increments are nondecreasing in $Z$, this unit of separation from the proposed path of Section 3 cannot be lost. The same applies at seams up to the endpoint of the final block, using the old coordinates there. Increasing $Z$ by one at a fixed clock decreases $x$ by $D$.

Write $q_*=b-a-1$ for the block in which the hit occurs. The proposed path in this block has maximum at most $M+m-1$ because the maximum on the plateau $n=a$ is attained at $t=2m$ and the earlier and later portions are no larger. In detail, for $n\le a-1$ use $t\le b$, $d_i\le2m$ to bound the value above the plateau maximum by $b-2m-D<0$. Thus the actual path stays strictly below $M$ for the rest of this block.

At the start of block $q_*+j$ write $\Delta_j=Z-a$ relative to the proposed path. We have $\Delta_1\ge1$. Throughout this next block the actual state stays strictly below $M$. To see this, before $t=2a-1$ the translated proposed value is at most $M-1$, since the earlier path at $t=2a-2$ is $b+1$ below the hit and increases up to that point. At $t=2a-1$ the proposed value in the original block is $m+1$ below the hit, so adding $b$ and subtracting $D$ still leaves it below $M$. By $t=2a$ the starting separation of one has increased to at least two. Indeed the walk beginning at $a+1$ reaches the middle part after $2a-2$ updates and adds two more in the next two steps. Now $M+m-1+b-2D<M$ suffices.

For $a\ge3$ the block increments satisfy
$$
 \Delta_{j+1}\ge\Delta_j+2\min(\Delta_j,a).
$$
For $1\le\Delta_j<a$ this follows from (2). At $Z=2a$ the walk begins in the middle part, takes $m$ steps there and then increases by at least $6a-1$ during the last $4a-1$ steps. Thus $G_{\rm high}(2a)-2a\ge2a$, and monotonicity of the increment handles larger values. At the last endpoint the formula defines $\Delta_{a+1}$ by subtracting $b$ only, without changing the high clock prefix.

In particular $\Delta_j\ge j+1$ for $2\le j\le a$. Within each such block the separation never decreases. The bound $M+m-1+jb-D(j+1)<M$ proves that no new high hit can occur. For $a\ge5$, $3^{a-3}\ge a$, so the first $a-3$ full increments after $\Delta_1$ attain at least $a$, and three further increments give $\Delta_{a+1}\ge7a$. For $a=3,4$ the first three lower bounds are $1,3,9$. At $a=3$ one scalar block gives $G_{\rm high}(12)=28$, hence $\Delta_4\ge25$. At $a=4$ it gives $G_{\rm high}(13)=31$, hence $\Delta_4\ge27$ and $\Delta_5\ge35$. These also give the bound $7a$.

If all inputs through clock $M-1$ were nonnegative, the proposed endpoint at clock $M$ would be reduced by $D\Delta_{a+1}$. It would satisfy
$$
 x_M\le M+5a-2-7aD=-6a^2+2a+2<1-a-2D .
$$
This is impossible since $x_M=F(x_{M-1})+1-a-2D$. Thus a negative value occurs strictly before clock $M$.

The two remaining trajectories are short. Directly using (1) from the exact hit gives the following block ends and final outputs.

| $a$ | Starting pair $(i,x)$ | Subsequent pairs |
|---:|---|---|
|1|$(10,16)$|$(12,12),(16,10),(20,17),(24,12),(28,10),(32,2),(35,-2)$|
|2|$(74,100)$|$(80,79),(90,71),(100,27),(110,55),(120,101),(130,93),(140,85),(150,86),(160,78),(170,79),(180,71),(190,27),(195,-7)$|

In the first case four positive gains are each at most 9 while below 64, and in the second case ten are each at most 27 while below 1000. This verifies that no intermediate value reached $b^3$. $\square$
