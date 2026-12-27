# A single-order test for the signed one-unit transfer

Let $D=b-1$, $s=s_b$, $F(x)=x+s(x)$, and use a sufficiently large base. Take a nonzero stable cycle and a minimal rotation orbit $\mathcal P$ as in [FirstUnitCoefficient](FirstUnitCoefficient.md). Put
$$
       a=c+1,\qquad a_0\le c<C,\qquad v=C-c,\qquad |a|\le b/5 .
$$
Here $a_0,C$ are the full-cycle coefficients in [RaisedCoefficient](../rivers/RaisedCoefficient.md). The main case is $c=c_{\mathcal P}$. No activity assumption is needed in this note.

Write $P=b^h$, $H=Dh$ and
$$
 \sigma_h(x)=
 \begin{cases}
  s(x),&0\le x<P,\\
  H-1-s(-1-x),&-P\le x<0.
 \end{cases}
$$
The signed rule at this coefficient is
$$
 x(i+1)=x(i)+\sigma_h(x(i))+a-s(i)+D\lambda_i,\qquad
 x(i)-i+a-1\equiv2^i p\pmod D,\quad p\in\mathcal P,\quad
                   \lambda_i\in\mathbb Z_{\ge0}.                    \tag{1}
$$

**Property $\mathcal L(a)$.** For every sufficiently large $h$, every start at clock zero, one or two with $-2H\le x<P$ and every $E=dP/b$, $1\le d\le b$, reach $E$ by its own clock or satisfy $x(E)\ge E-O_b(1)$. The path must stay inside the signed chart up to this stop. An initial value at least $E$ already counts as a hit. The bound concerns all choices of boosts in (1).

We give a finite certificate at **one** order, with a converse for $\mathcal L(a)$. A different sufficient test uses a much smaller order. Neither statement asserts that the tests always succeed at $c_{\mathcal P}+1$. Arbitrary boosts in the converse are essential.

## 1. One integer per phase and clock

Use a mesh $S=b^k$, $K=Dk$, choosing $k$ large enough that multiplication by $2^S$ preserves $\mathcal P$. Fix a starting clock $t$, lower endpoint $-F_*$ and allowed terminal deficit $N$. For each $p\in\mathcal P$ write $[\,\cdot\,]_D$ for the least nonnegative residue and form
$$
 \begin{split}
 M(t)&=-F_*+[2^t p+t-a+1+F_*]_D,\\
 M(i+1)&=\min_{\substack{M(i)\le z<S\\z\equiv M(i)\bmod D}}
                \big(z+\sigma_k(z)+a-s(i)\big) .
 \end{split}                                                       \tag{2}
$$
Stop successfully at $M\ge S$, and fail at $M<-S$. At clock $S$, if neither has occurred, require $S-1-M(S)\le N$. The test passes when every required phase passes.

This is the exact test for all signed paths from clock $t$ with initial height at least $-F_*$ in the chart, arbitrary boosts and the indicated terminal allowance. Indeed the set of reachable states that have not yet hit $S$ is a progression from $M$ to below $S$. Each admissible input gives an entire progression of outputs by varying the boost. All have the same residue by (1), since $\sigma_k(z)\equiv z\bmod D$. Their union therefore begins at the minimum in (2). A first failure of the lower chart is witnessed by a reachable output as well. For the minimum it suffices to try $z\le M(i)+K+1$, by $-1\le\sigma_k(z)\le K$. Thus only $O(k)$ candidate values are needed per clock and phase.

**Theorem 1.** Property $\mathcal L(a)$ holds if and only if, for **some** integer $j\ge6b$, the test passes with
$$
          k=b^j,\qquad t\in\{0,1,2\},\qquad F_*=2K,\qquad N=K.        \tag{3}
$$
If $\mathcal L(a)$ holds, it passes for **all** sufficiently large $j$. In the forward implication it is enough to assume the property just at $E=P$.

A successful test gives a finite witness. The theorem supplies no terminating negative decision procedure when all the tests fail. Compare [ExactLiftDeadline](ExactLiftDeadline.md), which tests the unboosted rule at several signed orders and uses a different set of starting conditions.

## 2. Waiting after a hit

At a matched positive level $B$ (a multiple of $S$), write $n=\nu_b(B)$, the number of trailing zero digits. At the origin use $n=h$. We recall the waiting argument of [TwoUnitTransfer, Section 2](TwoUnitTransfer.md). Suppose that $B$ is attained at a clock $i\in[B-b^n,B]$ before the final hit of $E$. If there is a fall from $x\ge B$ to $x'<B$ at $i<B$, take the highest differing digit $n'$ of $x,i$ and the next multiple $B'$ of $b^{n'}$ after $i$. Then
$$
                    n'\ge n,\qquad B\le B'\le x<E,\qquad
                    \nu_b(B')=n'.
$$
Watch $B'$ instead. Its new deficit $r=B'-1-x'$ is at most $Dn'+|a|+2$. While below it and before its own clock the current deficit satisfies
$$
           r'\le F(r)-a-s(B'-1-i).                                  \tag{4}
$$
This uses the two complements in the final $b^{n'}$ positions and clocks. The ordered phase $r-(B'-1-i)-a+1$ on the continuing portion is the negative of the phase in (1). At a return one resumes waiting. Hence any reverse bound from floor $Dn+|a|+2$ smaller than $b^n-1$ guarantees a matched start at this or a higher level, with deficit at most that bound. The proof also verifies its own digit ranges by first crossing.

Here is an explicit bound sufficient for (3). For the unrestricted decreasing-clock upper peak $R_d(H')$ with floor $H'$ and restarts in [AnyStride](AnyStride.md), at stride one, we have for $d\le4b/5$
$$
 R_d(H')<b^{m_0+4(d+\lceil D/2\rceil+3)_+},\qquad
         m_0=\max(20,\lceil\log_b(3bH'+1)\rceil).                   \tag{5}
$$
For the unrestricted reverse envelope this bound may be proved on actual upper paths with restarts. In fact from a floor, at each step every nonnegative height up to the envelope is attainable. This follows by choosing a maximizing input below the previous ceiling and then lowering the new output, or by restarting. Hence bounding every such path bounds the envelope as well.

Indeed the starting bound at $d\le-\lceil D/2\rceil-3$ follows from [SpeedB, Section 1](SpeedB.md). Suppose all coefficients through $d-1$ have bound $<b^m$. At $d$ induct on the depth $l$ of the descending clock list below $b^l$, allowing segments. Through $l\le m+2$, [ExactLiftOneMore, (9)](ExactLiftOneMore.md) gives $O(H'+b^{m+3})<b^{m+4}$. For $l>m+2$, every nonfinal child has coefficient at most $d-1$ by removing its positive clock prefix. An inherited height $r<b^m$ at the left endpoint of a child cannot violate this bound before returning to the floor, stopping, or restarting. Indeed, with $u$ increasing from zero by clock complementation in that child, the complement $y=b^m-1-r$ obeys
$$
                  y'\ge F(y)+D(l-1-m)-d'-s(u),
$$
with the adjusted $d'\le d$. The coefficient is at least $2D-4b/5\ge\lceil b/2\rceil+8$. By SpeedB, part 1, $y$ stays nonnegative and would reach $b^m$ by $b^{m-1}+1$ if uninterrupted. The uniformity for $m\ge20$ is the one checked in [ExactLiftMargins, Section 4](ExactLiftMargins.md). Thus the inherited part ends inside a complete child. From the floor the bound through $d-1$ applies on every nonfinal child, and the induction on depth applies on the last child. A partial first child starts from the floor. This proves (5).

Now let $n\ge b^{6b}$, $H'=Dn+|a|+2$, $W=b^l\le H'<bW$ and $t_*=H'/W$. Round the floor up to
$$
 Y=\begin{cases}
   W+\lceil b/2\rceil W/b,& t_*\le3/2,\\
   \lceil t_*\rceil W,& 3/2<t_*\le b/2+1,\\
   bW,&t_*>b/2+1 .
 \end{cases}
$$
Then $H'\le Y\le(2-2/b)H'$ and $s(Y)\le b/2+2$. Every nonnegative excess over $Y$ in (4) starts at most at $D(l+1)+|a|+2$ and has upper coefficient $-a+s(Y)\le4b/5$. By (5) its peak is at most
$$
             b^{(26/5)b+O(1)}(l+1)=o(H'/b)
$$
uniformly since $l\ge6b$. This includes starts at $Y$ itself. We have proved
$$
                   R_{-a}(Dn+|a|+2)\le 2Dn-1\quad(n\ge b^{6b}).     \tag{6}
$$

## 3. The three-clock comparison at larger orders

Assume (3) passes. Take $h\ge k+1$ and apply the following argument from $B=0$ and at every matched start $B<E$. Write $i$ for local time and $z=x(B+i)-B$. At the origin allow $t=0,1,2$, otherwise use $t=0$. The incoming height satisfies
$$
                              z(t)\ge-2Dn                            \tag{7}
$$
by hypothesis, (6), or the terminal condition of the preceding test. Stop the cell whenever $z\ge S$. On $[0,S)$ in local time the actual rule until this stop is (1) at signed order $n$ with phase $2^Bp$. For a negative position it has the extra boost $D(n-k)$ over the order-$k$ rule whenever $z\ge-S$. This is immediate at the origin and follows by complementation below $B$ elsewhere. Thus once $z\ge M$ the test applies for the rest of the cell.

We show attachment by local clock $t+3$ at the latest. At order $k=b^j$, the least input in (2) is $-2K+\delta$ with $0\le\delta<D$. Its first deficit has digit sum
$$
                 s(2K-1-\delta)=s(2D-1)+Dj-s(\delta).
$$
With zero boosts the first output is $-K-Dj+O(b)$, and the second is at most $-Dj+O(b)<0$. Both remain in the chart by the digit bound. Consequently $M(t+2)\le0$, and by choosing a residue representative in $[0,D)$ there we have
$$
                         M(t+3)\le3b.                               \tag{8}
$$
This use of the entire reachable progression is the reason for the particular mesh in (3).

On the actual path the first two steps from (7) give
$$
                 z(t+1)\ge-Dn-O_b(1+\log n),\qquad
                 z(t+2)\ge-O_b(1+\log n).
$$
Indeed on negative inputs the digit cost of the deficit is at most $D(1+\log_b(2Dn+2))$, and nonnegative inputs lose at most $|a|+5$. The same explicit bound shows these estimates are uniform for $n\ge b^{6b}$. If $z(t+2)<M(t+2)$, it is still negative, and the next step gives $z(t+3)\ge Dn/2>3b$. This proves attachment using (8), unless the cell has already stopped.

At an early hit of $B+S$ use Section 2 or stop if $E$ has been reached. Otherwise the new matched deficit is at most $K$, giving (7) for the next level. The clock advances to a higher level on each pass, and $E$ is a multiple of $S$. At the last level a miss has deficit at most $K$, independently of $h$. This proves $\mathcal L(a)$. Conversely apply the property with $h=k$ and $E=P$ for arbitrarily large $k=b^j$. The uniform terminal deficit is eventually below $K$. The exactness assertion of Section 1 now proves the converse of Theorem 1.

## 4. A smaller order with a delayed start

Let $h_0\ge20$ be the exponent in [FasterMargin](FasterMargin.md), enlarged to 20 if needed. Set
$$
 \begin{gathered}
 r=h_0+2+3(v-2)_+,\qquad T=b^{r-1},\qquad F_*=Dr+|a|+1,\\
 k\ge\max(6r,\lceil\log_2 b\rceil),\quad
                        N_k=\lfloor DkT/8\rfloor .
 \end{gathered}                                                      \tag{9}
$$
The clock rotation preserves $\mathcal P$ at this order.

**Theorem 2.** It suffices for $\mathcal L(a)$ that (2) pass at one order (9) with $t=T$ and $N=N_k$. The smallest permitted $k$ is $O(\log b+v)=o(b)$. The test therefore uses $b^{o(b)}$ clocks per phase at that choice. In fact it certifies the bound also from any clock through $T$ with height at least $-F_*$. Conversely, if the latter enlarged property holds, the delayed test passes at every sufficiently large $k$.

For the proof, in (4) the full-cycle negative-phase estimate of [ExactLiftMargins, Section 4](ExactLiftMargins.md) applies. Its starting coefficient is $d_0=1-C$, so $-a-d_0=v-2$. The explicit bound in the proof of (8) there, starting at floor $2Dn$, gives a peak below
$$
          L_n=b^{\max(h_0,\lceil\log_b(2Dn)\rceil)+2+3(v-2)_+}
                           \le N_n=\lfloor DnT/8\rfloor              \tag{10}
$$
for every $n\ge k$. If the first term gives the maximum then $L_n=bT$, and otherwise $L_n\le2Dn\, b^{r+1-h_0}$. These verify the second inequality. Also $N_n<b^n-1$.

Use the same matched starts, now with a deficit at most $N_n$ instead of (7). On a negative portion with $w=-1-z$, the local rule up to the next hit gives
$$
                    w'\le F(w)+1-Dn-a+s(i).
$$
For $w\le N_n$ and $i<T$, we have $s(w)+s(i)+1+|a|\le Dn/2$. Indeed $\log_b(N_n+1)\le r+1+\log_b n$ and $n\ge6r$, with $r\ge22$. Thus the deficit decreases by at least $Dn/2$ while needed. From (10), or the original $-2Dh$ bound at clocks zero, one or two, the initial negative run ends by clock $T/2$. Any fresh negative position before $T$ is at least $-F_*$ on entry and increases while negative. The same last assertion applies to an original entry at any clock through $T$ with the enlarged starting condition. Hence $z(T)\ge-F_*$ unless the cell has stopped. The order-$k$ test applies from this clock since any extra negative-side coefficient is an allowed boost. Its terminal allowance is $N_k\le N_{n'}$ at the next order $n'$. The waiting and final-cell arguments of Section 3 prove sufficiency. Necessity for the enlarged property follows from (2) at $h=k$ since $N_k\to\infty$ at the fixed base. $\square$

## 5. Consequence for the physical exceptional window

When either test passes at $c=c_{\mathcal P}$, the second alternative of [ResetWindows, (3)](../rivers/ResetWindows.md) is impossible on this orbit. Indeed at clock $(q-1)Q$ the position is positive and the reset has already occurred. Remove this clock prefix, keeping the position. The remaining comparison is (1) at $c+1$, with horizon $E=(b-q+1)Q$, and the last nonnegative portion continues through that deadline. A hit of $E$ would forbid a fall to the exceptional endpoint below $0.8P$ by [AnyStride](AnyStride.md) applied to the complement below $P$. A miss within $O_b(1)$ is equally impossible since $q=o(b)$. Thus the first-layer charge there suffices at every occurrence of this orbit. Also the signed table proof of [LowerTerminal, Section 2](LowerTerminal.md) works at $c+1$ using $\mathcal L(a)$ in place of the two-unit input.

The [integer checks](verify_one_gap_test.py) compare the minimum in (2) with explicit reachable sets, test the three-clock entry and the pivot rounding, and check the scale inequalities in (9)–(10). They do not perform the tests at the asymptotic mesh sizes.
