# Large deficits produce few successors

Use the setting of [IntermediateCounts](IntermediateCounts.md): $b$ sufficiently large, $D=b-1$, $\mathcal P$ a minimal stable orbit of size $u$, $c=c_{\mathcal P}$, $c+1\le C$, $l=3(c-a_0)$, $J=J_b$, $K=J-l-6$. Write $B=b^n$, $s=s_b$, $F(x)=x+s(x)$. At coefficient $c+1$ let $\mathcal H_n$ consist of the high records there. The possible first hits of $B$ by clock $B$ have bounded lead and overshoot. For a miss $[e]$ we retain $x(B)=B-1-e\ge JB/b$.

Use the regular transition (5) of IntermediateCounts as a partial function
$$
                         G_n:\mathcal H_n\rightharpoonup\mathcal H_n .
$$
A low successor has no image. More precisely, start at the local time and state of a record, follow the signed rule to the next record, and define the image only if the inputs stay in range and the resulting record belongs to $\mathcal H_n$. Every transition between consecutive high cuts in that note is included.

**Theorem.** For a fixed integer $r\ge1$, for sufficiently large $b$ depending on $r$ and all sufficiently large $n$ at this base, the set of images
$$
             \{G_n([e]):[e]\in\operatorname{dom} G_n,\ e\ge B/(2b^r)\}
$$
has size at most $(r+2)u$. In particular the records in a whole range of fractions of the cell have at most three possible successors per tag when $r=1$.

There is a consequence over consecutive heights. Write
$$
 D_n(j)=|\operatorname{im}G_n^j|,\qquad
 \rho_n=D_n(1).
$$
Then
$$
                    \rho_{n+1}\le D_n(b-2)+3u. \tag{1}
$$
A record that appears for the first time at a large height may have a very large deficit. Inequality (1) counts it by what it can do at the next step.

## 1. At least a fixed fraction of the local clock is used

Write $z=-1-e$ for the initial signed position at local time zero. Up to clock $B$ or the next hit of $B$, whichever is earlier, a transfer from a miss has
$$
 z'=
 \begin{cases}
 F(z)+c+1-s(t),&z\ge0,\\
 z+Dn+c-s(-1-z)-s(t),&-B\le z<0.
 \end{cases} \tag{2}
$$
Suppose $e\ge B/(2b^r)$ and the successor is high. Put
$$
 A=b^{n-r-1},\qquad d=\lfloor b/2\rfloor,\qquad L=d A .
$$
The path starts below $-L$ and must reach zero. On its last passage through $[-L,0)$ before first reaching zero use $y=z+L$. The crossing from below has height $O_b(n)$ and cannot skip this interval. Since $s(L-1-y)=d-1+D(n-r-1)-s(y)$,
$$
                  y'=F(y)+D(r+1)-d+1+c-s(t). \tag{3}
$$
The coefficient has magnitude $O_r(b)$ by the bounds on $c$. The weighted estimate of [ExactLiftOneMore, Section 4](ExactLiftOneMore.md) therefore gives $L\le C_r(1+n b+b T)$ for the length $T$ of this passage, with $C_r$ independent of $b,n$. For clarity, that estimate applies also to increasing clocks: the proof uses the sum of their digit weights over an interval without its order. Replacing $3b$ there by $O_r(b)$ changes only the constant factor in the jump estimate. The initial $O_b(n)$ in this application can be taken $O_r(bn)$ from (2).

Consequently the time of first attaining zero is at least $L/(2C_r b)$ for large $n$, and hence at least $B/b^{r+2}$ when $b$ is sufficiently large. This lower bound also holds for the start of the last nonnegative portion ending with the high successor. The initial height on that portion is at most $Dn+O_b(1)$.

## 2. Recovering a record at the lower coefficient

Let $t_0$ be the start of this final nonnegative portion. We must have $t_0<B$ because a single crossing from below at the last step cannot give a high outcome. Choose $A_0=b^p$ with $A_0\le t_0<b A_0$. There are at most $r+2$ possible powers $A_0$, namely $n-r-2\le p\le n-1$.

On $[A_0,b A_0)$ remove $A_0$ from the time coordinate. This changes the coefficient in the first line of (2) to $c$ and preserves the allowed rotation set. The starting height is at most $J A_0/b$. The first-cell bound of [FirstUnitCoefficient, Section 1](FirstUnitCoefficient.md) gives height at most $A_0+O_b(p)$ through local clock $A_0$. On the next cell subtract $A_0$ in both coordinates whenever the excess is nonnegative. Entrances are $O_b(p)$. By the same argument as [IntermediateCounts, Section 1](IntermediateCounts.md), the alternatives through local clock $(b-1)A_0$ are as follows.

* A record at the second cut supplies the unique lower-coefficient record at $((b-1)A_0,(b-1)A_0)$ in the translated coordinates. Its value at the deadline, including the bounded number of steps after an early hit, is fixed by the phase. The terminal height is $(b-1)A_0+O_b(p)$.
* Otherwise a gap greater than $p^5$ delays all crossings of the second pivot beyond the late bound. The peak is at most $(2+l)A_0+O_b(p)<J A_0$.

In both cases no hit of $b A_0$ can intervene. For the continuing case this follows from the unit upper bounds on the matched cells and the bounded final record at $(b-1)A_0$. For the other case use the delayed comparison prior to such a hit. Thus there is no earlier hit of $B$ either.

In the second alternative the height at clock $b A_0$ is small enough to repeat the argument with $b A_0$ in place of $A_0$. If the second alternative held every time, the final height at $B$ would be less than $JB/b$, contradicting the high successor. At the **first** occurrence of the first alternative we have a determined state for each tag and chosen power. All later updates are deterministic. This gives at most $(r+2)u$ possible successors, and at most $r+2$ per incoming tag since the phase at a specified time is fixed by that tag.

## 3. Passing one exponent

At height $n+1$ take the records of $\mathcal H_{n+1}$ that are hits or have $e<B/2$. We claim that each is in $\operatorname{im}G_n^{b-2}$ with exactly the same data.

Take a witness through clock $bB$ or its first hit. Every internal cut at $jB$, $2\le j\le b-1$, must be high at scale $n$. In fact after a low cut use clock origin $jB$ and position origin $(j-1)B$ as in IntermediateCounts. On each following cell the upper bound at $c$ gives at most one cell of progress above the local position pivot plus $O_b(n)$, with a fresh entry or the excess from the preceding interval. In the first interval the initial excess is at most $JB/b$. The induction on the remaining cells gives peak at most $(b-1)B+O_b(n)$ before the end, contradicting either of the specified outcomes. This argument includes the last low cut even if only one further cell remains.

The final record can therefore be projected onto the last cell, where the initial excess is $O_b(n)$ or absent. For a miss the condition $e<B/2$ gives $B-1-e\ge JB/b$, so the projection is high at mesh $B$. Each intervening high cut starting at $2B$ supplies an element of $\mathcal H_n$, and the $b-2$ transitions up to $bB$ all use $G_n$. This proves the claim.

Thus the number of images under $G_{n+1}$ from these records is at most $D_n(b-2)$. All remaining records have $e\ge B/2$ and contribute at most $3u$ additional images by the theorem at order $n+1$. This proves (1). $\square$

## 4. The cost of a long transient

Let $L_n$ be the longest number of distinct consecutive nonperiodic records in a forward chain of $G_n$, ending at a missing image or before entering a cycle. In particular take $L_n=0$ for a permutation. Then
$$
         D_n(1)-D_n(b-2)\ge \min\{b-3,\max(0,L_n-1)\}.
$$
On a longest chain the first record has no predecessor, and its $i$-th record (counting from one) has backward chains of maximal length $i-1$. A longer predecessor chain would extend the nonperiodic path. Thus precisely the indicated initial set, excluding the first record, lies in the first image but not the $(b-2)$-nd image. Other branches can only increase the difference.

Summing (1) gives
$$
 \limsup_{N\to\infty}\frac1N\sum_{n=1}^N
         \min\{b-3,\max(0,L_n-1)\}\le3u .
$$
For example, at all but a set of upper density at most $3u/(b-3)$, every record in the small-deficit part of $\mathcal H_{n+1}$ is on a cycle of $G_n$. This last assertion follows from $L_n\le b-2$ and the inclusion in Section 3. We have not shown that the cycles survive changes of order or that the number of cycles is bounded.

The [integer tests](verify_large_deficits.py) cover (3), repeated stripping of the clock prefix, and the chain count for partial functions.
