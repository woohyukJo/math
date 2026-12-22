# Crossing all higher powers from one finite clock interval

Fix a base $b\ge2$, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$. Use an integer $q\mid b$, $q\ge1$, and put $L_n=b^n/q$ for $n\ge1$. A clock value $t=qi$ increases by $q$ on each update. Consider
$$
 x'=F(x)+c-s(t) . \tag{1}
$$
Here $c$ is any fixed integer. The test below concerns an increasing auxiliary clock. A separate step is needed to transport it to a river.

Write $D=2^\alpha m$ with $m$ odd. The phase
$$
 p=2^{-i}(x-qi+c-q)\pmod m
$$
is invariant since $s(x)\equiv x\bmod D$. Fix a set $\mathcal P$ of allowed phases. We allow $m=1$ with the unique residue. A statement about multiples of a clock length concerns **clock values**. Thus a length $b^n$ accounts for $L_n$ actual updates.

## 1. A uniform reverse estimate, including nonunit steps

Let $\rho(i)=s(qi)$ and $G(X)=\max_{0\le x\le X}F(x)$. Let $R_a(H)$ be the peak, including the start $H$, over all $n\ge1$ in
$$
 X'=\max(H,G(X)+a-\rho(i)),\qquad i=L_n-1,\ldots,0 .
$$
The use of $G$ permits arbitrary starts and restarts below $H$. For fixed $b,q,a$,
$$
 R_a(H)=H+O_{b,q,a}\left(\frac{H}{(\log H)^\eta}\right),\qquad
 \eta=\frac{\log b}{2D\log4}>0. \tag{2}
$$
The bounds are effective. This strengthens the approximation needed for the ordinary clock in [Note 02](../../papers/BeyondTernaryRivers/BeyondTernaryRivers.tex).

**Proof.** We record the estimates to specify what is finite in the subsequent test. For $0\le i<L_n$,
$$
 \rho(L_n-1-i)=Dn-(q-1)-\rho(i).
$$
This uses the absence of a carry when adding $q-1$ to $qi$. For any $0<u\le b^\ell$ the mean of $\rho(i)$ over $0\le i<u$ is at most $D\ell/2$. The lowest digit runs through the multiples of $q$ up to $b-q$ in increasing periods. The digit in position $\ell$ runs up to $q-1$ with equal multiplicities in the full length. On prefixes their means are at most $(b-q)/2$ and $(q-1)/2$. Each intervening position has mean at most $D/2$ by the same increasing-period argument.

Suppose $R_{a-1}(H)\le b^\ell$, $a\le A$ and $A\ge0$. Choose $n$ such that
$$
 Dn\ge 3D\ell/2+A+q,\qquad n\ge\ell+1,\qquad
 b^n>2Dn+A+1 .
$$
Then
$$
 R_a(H)\le H+(2Dn+A)b^n<b^{2n}. \tag{3}
$$
In any word of depth $j\ge n$, starting from a ceiling $b^\ell$, the first $u\le b^\ell$ updates before reaching the floor have cumulative gain at most
$$
 (D\ell+A+q-1-Dj)u+\sum_{i<u}\rho(i)\le-u .
$$
This justifies the ceiling and gives agreement with the floor-started word by $b^\ell$ steps. In a word of depth $j+1$ all but the final depth-$j$ subword have coefficient at most $a-1$. They preserve $b^\ell$ using the initial decrease followed by the older comparison. On the last subword use the depth induction hypothesis after agreement. For depths up to $n$ the digit ceiling $2Dn$ below $b^{2n}$ suffices by first crossing. This proves (3).

For a pivot $P>0$ the excess over it has coefficient at most $a+s(P)$ by subadditivity. This gives
$$
 R_a(H)\le P+R_{a+s(P)}
 \big(\max(1,H-P,G(P-1)+a-P)\big). \tag{4}
$$
We may replace $a$ by $\max(0,a)$ for upper estimates. With $l=\max(1,\lceil\log_b H\rceil)$ start at coefficient $-Dl$, which leaves the floor fixed. In (3) an input exponent $\ell\ge 2(A+q+10)$ permits $n=2\ell$, so each raise multiplies the exponent by at most 4. This gives the explicit crude bound
$$
 R_a(H)\le b^{\max(l,2(a+q+10))\,4^{Dl+a}}\qquad(a\ge0).
$$
At fixed coefficient take the pivot $b^l$ twice in succession, using the current floor at each application of (4). The successive floors are $O(l)$ and $O(\log l)$ since $G(b^l-1)=b^l-1+Dl$. The crude bound at the last floor has exponent $O((1+\log l)^{A_b})$ with some finite $A_b$. Hence $R_a(H)=O(H)$ for every fixed $a$.

For the sharper estimate put $r=\lfloor\log l/(2D\log4)\rfloor$. Round $H$ up to a multiple $P$ of $b^{l-r}$. Then $P-H\le b^{1-r}H$ and $s(P)\le D(r+1)$. In (4) the new floor is at most $B=Dl+a+1$. Start with $R_0(B)=O(B)$ and an input exponent $O(\log l)$ large enough for (3) with $A=a+D(r+1)$. The required raises give final exponent $O(4^{Dr}\log l)=O(\sqrt l\log l)$. For large $l$ this contributes at most $\sqrt H$, proving (2).

For clarity, all eventual cutoffs in this reasoning can be found using integer bounds. In the linear estimate for $R_0(H)$ take the two successive floors $Dl+1$ and $D\lceil\log_b(Dl+1)\rceil+2$. On $b^j\le l<b^{j+1}$ insert the upper endpoint in the crude exponent. The result is bounded by an explicit polynomial in $j+1$ by rounding its logarithmic exponent up, for example using $4^{D\lceil\log_b X\rceil}\le4^D X^{2D}$ for $X\ge1$. Compare this polynomial with $b^j-2$ until domination and the successive growth-rate bound both hold. This supplies a numerical linear bound beyond that cutoff, with smaller floors handled by (3). Likewise $\sqrt l\log l=o(l)$ uses a polynomial times $b^{-j/2}$ on the same intervals. To obtain only $R_a(H)\le(1+\xi)H$ for a given $\xi>0$ one can instead fix $r$ with $b^{1-r}<\xi/2$ and use the linear bound at the fixed coefficient $a+D(r+1)$. $\square$

## 2. A finite sufficient condition

Fix integers $I\ge2$ and $R\ge0$. Put
$$
 M=1+|c|+D\lceil\log_b(qI+1)\rceil .
$$
Choose $S=b^s$ with $s\ge1$, $S>q(I+1)$ and $2^{L_s}\mathcal P=\mathcal P$ modulo $m$. Require the following size bounds at $H=Dn$ for every $n\ge s$:
$$
 \begin{split}
 H&\ge16(2M+R+1),\qquad 2H<b^n,\\
 D\lceil\log_b(2H+1)\rceil&\le H/8,\qquad
 R_{1-c-q}(H+|c|+q+1)\le5H/4 . \tag{5}
 \end{split}
$$
These are effective size requirements by Section 1. One can always take $s$ sufficiently large for (5). The phase condition is automatic for a union of full doubling cycles. If it holds at one depth it holds at all larger depths.

Here is the **finite exit test**. Use only the word $0,q,\ldots,S-q$, and all states in $[0,S)$ of the indicated phase at the starting clock $qi$. Stop the segment on its first exit.

* For $0\le i\le I$ and input at least $R$, require exit through the upper end by clock $S$.
* For $i=0,1$ and input below $R$, require either an upper exit by clock $S$ or a negative output by clock $q(I-1)$.

These are finite conditions on integer updates. The second case allows short exceptional losses. When all entries at indices 0 and 1 leave through the upper end, it suffices to take $I=2$ and test the large entries at 2 as well.

**Theorem.** If this test succeeds, the very same conclusions hold with $S$ replaced as target by **every positive multiple** $E$ of $S$, keeping the same early starting conditions. Moreover, at any positive multiple $C$ of $S$ below $E$, a path of phase in $\mathcal P$ starting at clock $C$ or $C+q$ with $C\le x<E$ reaches $E$ by clock $E$ without a negative value. This also holds at $C+qi$ for $2\le i\le I$ with $C+R\le x<E$.

### Starting an aligned interval

At clock $C+qi$ put $y=x-C$. For $C$ a multiple of $S$ and $0\le y,qi<S$, (1) in these coordinates is
$$
 y'=F(y)+c-s(qi).
$$
Its phase is $2^{C/q}p\in\mathcal P$. If $y\ge S$ we have already reached the next boundary. Otherwise apply the finite test. An upper exit reaches $C+S$ or a higher point by that clock. At $C=0$ the allowed short negative exit gives precisely the exceptional conclusion in the theorem.

At $C>0$ any short local negative output lies in $[-M,-1]$ at some $j\le I-1$. The actual state is still positive. Set $n=\nu_b(C)$, the number of trailing zero digits, $H=Dn$, and $r=-1-y$. Since $r<M$, digit complementation gives
$$
 r'=F(r)-H+1-c+s(qj) . \tag{6}
$$
In fact $s(C-1-r)=s(C)-1+H-s(r)$ and $s(C+qj)=s(C)+s(qj)$. By (5) the next input has $y'=-1-r'\ge R$. The large-entry part of the test now gives the required crossing, or $y'\ge S$ already.

### Waiting for the clock to reach a crossed boundary

Suppose the path is at or above a multiple $A$ of $S$, at a clock $t\le A$ with $t\ge A-b^{\nu_b(A)}$. This holds on reaching $A=C+S$ in the preceding construction. If the state stays at or above $A$ until clock $A$, the next aligned interval can begin. Stop immediately if $x\ge E$.

The only other case is a fall with $x\ge A$ and $x'<A$ at some $t<A$. Let $n$ be the highest differing digit position of $t,x$ and let $B$ be the next multiple of $b^n$ after $t$. Then
$$
 n\ge\nu_b(A)\ge s,\qquad A\le B\le x<E,\qquad \nu_b(B)=n.
$$
The first inequality holds since $A$ is the next multiple of $b^{\nu_b(A)}$ after $t$. In particular $B$ is still an allowed boundary.

Write $t=B-u$, $x=B+z$, $H=Dn$ and $r=B-1-x$. The common higher digits give $s(x)=s(B)+s(z)$ even if $z\ge b^n$. Since $q\mid b$ and $q\mid u$, $s(u-1)=s(u-q)+q-1$. The first displacement satisfies
$$
 0\le r'=H-c-q-1-F(z)-s(u-q)\le H+|c|+q+1 . \tag{7}
$$
Adopt $B$ as the boundary being watched. If the state returns to $B$ before its clock, resume the same waiting procedure. While still below it, the displacements on clocks $B-u$ obey
$$
 r'=F(r)+1-c-q-s(u-q).
$$
By (5), $r\le5H/4<b^n$ through clock $B$, so these formulas are valid by first crossing. They permit (7) at any time in the relevant descending word. In particular all actual states remain positive.

If still below $B$ at clock $B$, use (6) there with $j=0$. Either the next state is at least $B$, or $0\le r'\le H/2$ by (5). A second use with $j=1$ then gives $r''\le-H/4$. In the first case the next aligned interval can start at $B+q$ with arbitrary nonnegative excess. In the second it starts at $B+2q$ with excess at least $R$.

Each use of the test or the waiting procedure advances the actual clock or passes to a higher boundary. A new boundary chosen by (7) lies below $E$, so there is always room for the short recoveries. The next aligned interval ends at or before $E$. This proves the theorem. $\square$

## 3. Scope

The large-clock argument does not enumerate any new carry orders once (5) holds. In particular the test for entry at zero can be combined with a single early-loss rule at index 1 and a finite band of large-entry tests. It applies just as well to a selected phase set, as long as the aligned translations preserve that set. A failure at a particular test length or starting clock is not a counterexample to the river conjecture.
