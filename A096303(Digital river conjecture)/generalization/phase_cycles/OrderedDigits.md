# Ordered digit sums and shorter return times

Let $b\ge2$, $D=b-1$, $q\mid b$, $s=s_b$, $F(x)=x+s(x)$, $\rho(i)=s(qi)$, and $L_n=b^n/q$. We study how long a **bounded** path can persist when the clock approaches a large power. There is no phase hypothesis in this note.

The direct average-cost argument of [GrowthGap](GrowthGap.md) uses a length of order $M^{3/2}$ to force return from a ceiling $M$. We give a construction with length
$$
 O_{b,q,a}(M^{4/3}\log(2M)).
$$
Here $a$ is the fixed upper coefficient in the increasing clock. A more general statement allows a different exponent whenever a suitable finite list of integers is available.

## 1. A digit condition

For positive integers $r,n$ with $n\ge r$ and $w\ge0$ an integer, require
$$
 b^n>d_0>d_1>\cdots>d_{b^r-1}\ge0,\qquad
 s(d_j)\le s(j)+w \quad(0\le j<b^r). \tag{1}
$$
Only the existence of this list is needed. Define
$$
 \gamma=\max\left(\frac{n-r}{r},\frac{w}{Dr}\right).
$$
We will use $\gamma>0$. The descending order in (1) is important. In the argument below, the clock runs downwards while the levels to be reached run upwards.

**Uniform choice.** Every base admits (1) with $\gamma=1/3$. Take $(r,n,w)=(3k,4k,Dk)$. It suffices to count the $4k$-digit words with leading zeros allowed and sum at most $Dk$. In fact any $b^{3k}$ such words in decreasing order work. By inclusion and exclusion the count is
$$
 A(b,k)=\sum_{i=0}^{\lfloor Dk/b\rfloor}
 (-1)^i {4k\choose i}{Dk-bi+4k\choose4k}.
$$
Here are the small bases, with the surplus over the required count.

| $b$ | $k$ | $A(b,k)-b^{3k}$ |
|---:|---:|---:|
|2|9|925068|
|3|6|96619137|
|4|4|2457843|
|5|3|152381|
|6|3|3809034|
|7|3|30034802|

For $b\ge8$ take $k=2$. The difference
$$
 {2b+6\choose8}-8{b+6\choose8}-b^6
$$
has coefficients
$$
 33602,\ 118948,\ 187817,\ 188167,\ 127913,\ 59088,\ 17800,\ 3152,\ 248
$$
in the basis $\binom{b-8}{j}$, $0\le j\le8$. These are its forward differences at 8, so positivity follows.

## 2. A lower comparison read backwards in clock time

Let a step at index $u$ send $y$ to $y'$ at index $u-1$, and use costs $\rho(u-1)$. For $p\ge1$ put
$$
 t(p)=\lceil np/r\rceil,\qquad
 A(p)=\lceil\gamma Dp\rceil+D\lceil\log_b(p+1)\rceil+C .
$$
The constant $C$ will depend only on the fixed data. We need an elementary holding estimate.

**Holding a level.** Let $p>r$, $m=p-r$, $B=b^m$ and
$$
 Z=\max(0,Dt(p)-A(p)).
$$
For sufficiently large fixed $C$ we have
$$
 Z+D\lceil\log_b(Z+1)\rceil+1\le Dm \tag{2}
$$
whenever $Z>0$. Indeed $Z\le Dp+D-D\lceil\log_b(p+1)\rceil-C$ when positive, because $n/r\le1+\gamma$. Thus one may use $C\ge D(r+3+\lceil\log_b(D+1)\rceil)+2$. In particular $Z<B$ by (2) and $Dm<b^m$.

Consider a nonnegative path on the descending word of length $L_{t(p)}$ satisfying
$$
 y'\ge F(y)+A(p)-\rho(u-1). \tag{3}
$$
Once $y\ge jB$, all subsequent values satisfy $y\ge jB-Z$. To see this, a step starting at or above $jB$ loses at most $Z$. For $y=jB-z$ with $1\le z\le Z$, we have $j\ge1$ and
$$
 s(y)=s(j-1)+Dm-s(z-1)\ge s(j)-1+Dm-s(z-1)\ge s(j)+Z .
$$
Hence $F(y)\ge jB+s(j)$, and a step from this lower strip still stays at least at $jB-Z$. This proves the assertion. The same inequality also supplies the local lower bound when the state has fallen a little below $jB$.

**Crossing lemma.** Under (1), choose $C$ as in the holding estimate, enlarging it if necessary. Every nonnegative path satisfying (3) throughout the word from $u=L_{t(p)}$ to zero reaches at least $b^p$ at some point, whatever its initial state.

**Proof.** Use strong induction on $p$. For $1\le p\le r$ choose $C\ge Dn+q$ so that each step gains at least $q$. There are at least $b^p/q$ steps. Suppose $p>r$. The identity $t(p)-t(m)=n$ splits the word into $b^n$ consecutive blocks of $L_{t(m)}$ steps, whose prefixes run from $b^n-1$ down to zero.

Use the block with prefix $d_j$ to pass from level $jB$ to level $(j+1)B$, in the order $j=0,\ldots,b^r-1$. Inductively the path has reached $jB$ before that block. If it has already reached $(j+1)B$ there is nothing to show. Otherwise, until it reaches $(j+1)B$ write
$$
 x=\max(0,y-jB).
$$
For $jB\le y<(j+1)B$ we have $F(y)=jB+s(j)+F(x)$. For $y<jB$ the holding estimate gives $F(y)\ge jB+s(j)+F(0)$. In both cases, with $v$ the remaining step count in this block,
$$
 x'\ge F(x)+A(p)+s(j)-s(d_j)-\rho(v-1)
     \ge F(x)+A(m)-\rho(v-1).
$$
The last inequality follows from $A(p)-A(m)\ge w$ and (1). The clipped state is nonnegative, so the induction hypothesis forces it to reach $B$ during this block. Thus the next level is reached. The holding estimate permits any intervening blocks to be left unused in this argument. Passing the last level proves the lemma. $\square$

## 3. A return for the increasing clock

Fix $a\in\mathbb Z$. Consider a run, possibly begun at any step, with
$$
 x'\le F(x)+a-s(qi),\qquad 0\le x<b^p . \tag{4}
$$
A negative output terminates the run. Define
$$
 N(p)=p+\lceil\gamma p\rceil+\lceil\log_b(p+1)\rceil+C_1 .
$$
For a sufficiently large constant $C_1$, a path satisfying the ceiling throughout the last $L_{t(p)}$ steps before a positive multiple of $b^{N(p)}$ cannot be present for that whole segment including its endpoint.

Indeed let $y=b^p-1-x$ and let $u$ be the number of steps remaining until the endpoint. The clock cost on that segment is at least $DN(p)-(q-1)-\rho(u-1)$ by complementation. Since $s(x)=Dp-s(y)$, (4) implies
$$
 y'\ge F(y)+D(N(p)-p)-(q-1)-a-\rho(u-1).
$$
Choose $C_1$ so that $D(N(p)-p)-(q-1)-a\ge A(p)$ for all $p$. The crossing lemma contradicts $0\le y<b^p$.

**Restarts.** When (4) permits a fresh start at most $H$, it suffices for our applications to consider two cases.

* If $H\le C_2 p$ with fixed $C_2$, increase $C_1$ so that $D(N(p)-t(p))\ge D\lceil\log_b(H+1)\rceil+a+1$. Throughout the last segment the cost is at least this prefix bound. A fresh start therefore stays below or at $H$.
* If $H=b^h<b^p$, an upward crossing from below $H$ gives an excess $z=x-H\le Dp+|a|+1$. While $z\ge0$, $s(x)\le1+s(z)$. Enlarge $C_1$ so the cost $D(N(p)-t(p))$ exceeds $1+D\lceil\log_b(Dp+|a|+2)\rceil+a$ by at least one. The excess then decreases by at least one on every step for which it remains present. On the last $\lceil Dp+|a|+3\rceil$ steps the costs exceed $Dp+a$ for large $p$, by complementation and $\gamma>0$. Thus no new crossing is possible there, and a fresh start cannot end above $H$. Finitely many smaller $p$ can be covered by increasing $C_1$.

In both cases, when an endpoint is present it is at most $H$. In particular a sufficient return length in clock units is
$$
 b^{N(p)}=O\big(b^{(1+\gamma)p}(p+1)\big). \tag{5}
$$
For a general desired ceiling $M$ choose $p$ least with $b^p>M$. The hypotheses on the restart floor are part of this statement. If only a constant-factor bound in terms of an arbitrary restart floor is needed, round that floor up to the next power of $b$.

## 4. Consequences for the growth alternative

In [GrowthGap](GrowthGap.md) this replaces the exponent $3/2$ in three places.

1. In the bounded regime, after enlarging an arbitrary floor $H$ to the next power of $b$, the peak is still $O(H)$ by the linear bound. Take $b^p$ just above this peak. By (5) an entry at time $qi\ge C_3 H^{1+\gamma}\log(2H)$ at the next coefficient $a+1$ has peak $O(H)$, since one can remove a nonzero clock prefix on each later block of the stated length. The proof by a pivot at the next power above $H+A(1+\log H)^{2+\gamma}\log(2+\log H)$ consequently gives
   $$
   K_a(H)\le bH+O\big((1+\log H)^{2+\gamma}\log(2+\log H)\big).
   $$
2. In the other regime we have
   $$
   \log_b K_a(H)\ge\frac{H}{(1+\gamma)D}-O(\log H). \tag{6}
   $$
   To check this, keep $r$ and $n$ of Section 2 of GrowthGap. Use a trial ceiling **strictly below** $b^p$ with $p$ largest such that $N(p)\le n$. Then $p=n/(1+\gamma)-O(\log n)$ and $H=O(p)$. Choose the fixed $C_2$ above larger than $2D(1+\gamma)+1$. If the short comparisons never reach $b^p$, the first restart case supplies the return, and the pivot proof there gives a successful bounded test. Otherwise the same coefficient translation gives (6) at clock values at most $b^{H/D+O(1)}$.
3. In the lag tests of [WiderIntervals](WiderIntervals.md) take $J_n=O(n^{1+\gamma}\log(2n))$ and $\Delta_n=O(n^{2+\gamma}\log(2n))$. Here is a precise choice for the enlarged floor. Let $B_n$ be the least power at least $H_n$ and choose $b^{p_n}$ strictly above the bounded-case peak for floor $B_n$, using the explicit linear bound. Take $J_n=b^{N(p_n)}$ and $\Delta_n=2(B_{n+2}+1)J_{n+2}$. The late bound uses $B_n$ and returns to it, so the new gap suffices. The translated lag subproblem still has entries at most $H_{n-2}$.

The uniform choice in Section 1 gives exponent $4/3$ in (5) and coefficient $3/(4D)$ in (6). No necessity of the digit condition is asserted.
