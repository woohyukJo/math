# A polylogarithmic bound in the iterated logarithm

Let $b\ge2$, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$ and $T_e(x)=F(x)+e$ for a nonnegative integer $e$. Let $R_b(e;X)$ count the meeting classes represented by $0\le x\le X$ with $x+e>0$. Different iteration counts are allowed. Write $B_0=1$, $B_{j+1}=b^{B_j}$ and $\log_b^*X=\min\{j:X\le B_j\}$.

**Theorem.** Put $p=57(b-1)$ and $H_X=1+\log(2+e+\log_b^*X)$. Uniformly for $X\ge1$ and $e\ge0$,
$$
 R_b(e;X)\ll_b H_X^p\log(2+H_X).
 \tag{1}
$$
In particular, for each fixed drift and every $\epsilon>0$ the bound is $o((\log_b^*X)^\epsilon)$ as $X\to\infty$.

This hand proof uses only deterministic estimates. It strengthens the counting bound in [SparseBoundary](SparseBoundary.md). It does not bound $R_b(e;X)$ independently of $X$. The key is to record each path at a clock of low digit sum after it crosses a level. The crossing times themselves can vary.

## 1. Two comparison estimates

Put $A=27D$ and $a=30D$. We use the following results from [ExplicitCeilings](ExplicitCeilings.md).

* On any increasing or decreasing sequence of consecutive nonnegative clock arguments $t$, a nonnegative portion from a start up to $H$ satisfying
$$
 x'\le F(x)-A-s(t) \tag{2}
$$
has peak at most $3bH$. Negative outputs end a portion. New starts up to $H$ are allowed.
* Starting at clock zero with any nonnegative integer below $P=b^h$, the exact comparison $w_{i+1}=F(w_i)+a-s(i)$ reaches $P$ by clock $bP$ without an earlier negative state for all sufficiently large $h$.

## 2. A local image bound

For large $h$ put
$$
 P=b^h,\qquad d=P-Dh-a,\qquad N=bP.
$$
For every fixed $C>0$ we claim
$$
 \#T_d^N\big([0,P+Ch]\cap\mathbb Z\big)
 \ll_{b,a,C} h^{a+A}\log(2+h).
 \tag{3}
$$
In this claim the iteration count $N$ is common to the entire interval.

Discard the $O_C(h+1)$ starts at or above $P$ for separate counting. For $X_0<P$ put $X_i=T_d^i(X_0)$ and initially write $X_i=(i+1)P-1-w_i$. As long as $0\le w_i<P$, complementation gives
$$
 w_{i+1}=F(w_i)+a-s(i).
$$
By Section 1 the first hit occurs at some clock $1\le t\le N$. Set
$$
 r_i=iP-1-X_i=w_i-P .
$$
Then $0\le r_t<Dh+a$. No common bound on the spread of the different values of $t$ is needed.

Here are the two exact rules after this hit, up to the first failure of their indicated ranges. If $0\le r_i<P$, then $X_i=(i-1)P+(P-1-r_i)$ and
$$
 r_{i+1}=F(r_i)+a-s(i-1).
 \tag{4}
$$
If $0\le y_i=-1-r_i<P$, then $X_i=iP+y_i$ and, for $i<N$,
$$
 y_{i+1}=F(y_i)+D-a-s(N-1-i).
 \tag{5}
$$
Indeed $s(i)+s(N-1-i)=D(h+1)$. A change of sign in (4) gives $y_{i+1}\le D(h+1)$, and a change of sign in (5) gives $r_{i+1}\le Dh+a$.

**Gaps between clocks of low digit sum.** Put $p=a+A$, and mark the nonnegative integers $q$ with $s(q)\le p$. If $j$ is marked and $s(j)<p$, then $j+1$ is marked. Otherwise write
$$
 j=b^{r+1}v+c b^r,\quad 1\le c\le D.
$$
The next mark is $j'=b^{r+1}(v+1)$ since $s(v+1)\le s(v)+1=p-c+1\le p$ and
$$
 s(q)=p+s(q-j)\qquad(j<q<j').
$$
Indeed adding $q-j$ to $j$ creates no carry before $j'$.

Record the path at the first $i\in[t,N)$ with $i-1$ marked, or at $N$ if none exists. If there are any intervening steps, their arguments $q=i-1$ in (4) lie in one open gap with left endpoint $j$. Thus (4) becomes (2) at clock $i-1-j$ throughout every nonnegative portion before the record. This argument includes partial gaps at either end.

Take $H=2D(h+1)+2a$. Section 1 gives a peak at most $3bH$ for each such portion. For (5) the same bound applies in decreasing clock order since $D-a\le-A$. The two estimates and the bounds at sign changes give
$$
 -1-3bH\le r_i\le3bH
 \tag{6}
$$
from $t$ through the record, inclusive. The estimates apply up to a first failure since both peaks are strictly below $P-1$ and the formulas require only their inputs to fit.

There are at most $\binom{h+1+p}{p}$ possible marked arguments below $N$, by distributing at most $p$ units among $h+1$ digit places. Including the extra terminal clock, (6) gives $O_{b,a}(h^{p+1})$ possible records.

Each recorded pair $(i,X_i)$ determines $X_N$ uniquely, even if the subsequent path leaves the range of both charts. This gives a first bound with one extra power of $h$.

**Saving a factor of order $h/\log h$.** Group the arguments $i-1$ into blocks $q b^l+u$ of length $b^l$, with $l=\lceil3\log_b H\rceil$. Call a block active if $s(q)<p$. While the path traverses only inactive blocks after its hit, the bound (6) holds. In fact (4) on each block has coefficient $a-s(q)\le-A$ at the local clock $u$, and (5) uses the same reverse bound as before. To continue from one block to the next, only the nonnegative $r$ portion requires a return estimate. In the last $3bH+2$ steps of a block the cost $s(u)$ is at least
$$
 Dl-D\lceil\log_b(3bH+2)\rceil,
$$
which exceeds the maximum digit sum up to $3bH$ for large $h$. Thus a continuing portion decreases by at least one per step there. A fresh entry is at most $H$, so the endpoint of a completed block has $r\le H$. This applies also to a partial initial block, since its entry was already at most $H$.

If the hit occurs in an inactive block, record at the beginning of the next active block, or at $N$ if none is met before then. If it occurs in an active block, use the marked-clock rule only up to the end of that block. Stop at the first mark, the next block boundary or $N$, whichever comes first. The open-gap argument giving (6) applies up to this earlier stop. Include a hit at $N$ directly.

For an active prefix of weight $s(q)=v<p$, at most $\binom{l+p-v}{p-v}$ low strings give marks. The two boundaries add at most two further possible recording times. There are $O_b(h^v)$ prefixes of weight $v$, hence at most
$$
 O_b\left(1+\sum_{v=0}^{p-1} h^v(1+\log h)^{p-v}\right)
 =O_b(h^{p-1}\log h)
$$
possible times. Multiplying by $O_b(h)$ positions at each time proves (3).

## 3. Placing the clock at a fixed external drift

Use the integers $M_j$ and $J_0(X)=\min\{j:M_j\ge X\}$ of [SparseBoundary](SparseBoundary.md), Section 1. They satisfy
$$
 s(M_j)=j,\qquad F(v)\le M_j+j\quad(0\le v\le M_j),\qquad
 J_0(X)=\log_b^*X+O_b(1).
$$
Choose $h=\lceil\log_b(2(J_0(X)+e+C_0))\rceil$ with $C_0$ a sufficiently large constant depending only on $b$ and the fixed choice of $a$. Then
$$
 d=P-Dh-a\ge J_0(X)+e.
$$
Put $U=M_{d-e}$, $Q=b^{2h+2}$ and $Y=UQ$. All permitted starts up to $X$ lie below $Y$ and eventually reach or exceed it. If the last point below $Y$ is $vQ+r$ with $0\le r<Q$, then $v<U$ and $s(v)+e\le U+d-v$. The overshoot is at most
$$
 -(U-v-1)Q-1+s(v)+D(2h+2)+e
 \le d+D(2h+2)\le P+O_b(h).
$$
On $0\le z<Q$ the identity $T_e(Y+z)=Y+T_d(z)$ is exact. The next $N$ steps after entry all fit since
$$
 P+O_b(h)+bP\big(d+D(2h+2)\big)<b^2P^2=Q
$$
for large $h$. Thus (3) bounds the number of classes represented by the original starts, with the same additional $N$ steps after their possibly different first-entry times. Since $h\ll_b 1+\log(2+e+\log_b^*X)$, (1) follows since $p=a+A$.

## 4. Scope

The argument counts all possible entry offsets and uses no assumption on the frequencies of digits along an individual orbit. It does not produce a uniform bound on the number of marked clocks. In particular, a slowly growing number of disjoint paths could still be consistent with (1). The [common-pair reduction](CommonPair.md) uses (3) to obtain simultaneous constraints across many different drifts.
