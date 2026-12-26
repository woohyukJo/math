# Initial states forced by the terminal records

Use [FirstUnitCoefficient](FirstUnitCoefficient.md) at its least exact unit-speed coefficient $c=c_{\mathcal P}$, on one minimal stable rotation orbit $\mathcal P$ in a sufficiently large radix. Write $D=b-1$, $s=s_b$, $F(x)=x+s(x)$ and
$$
 x(t+1)=F(x(t))+c-s(t),\qquad x(t)-t+c-1\equiv 2^t p\pmod D . \tag{1}
$$
We call a start successful if it stays nonnegative forever and $x(t)/t\to1$. For $p\in\mathcal P$ let $E_p$ be the unique record with tag $p$ at coefficient $c$. A cut used to start the next cell has outgoing normalized phase equal to its **deadline tag**.

**Theorem.**

* If $E_p=[e]$ is a miss, every sufficiently large start in (1) with phase $p$ at clock zero or one is successful.
* If $E_p=(\tau,w)$ is an early hit, there are successful starts at clock two with phase $p$ within $O_b(\log X)$ of every sufficiently large height $X$. At clock zero there are arbitrarily large successful starts with phase $p$.

For the original river the first part removes the large-input condition completely on the indicated phases. The second part is an existence and spacing result. It does not cover every possible early hit phase at clock zero.

## 1. When a signed continuation is an ordinary one

By [StableRecords](StableRecords.md) and FirstUnitCoefficient the transfer $G_n$ at every sufficiently large order $n$ is a permutation of the terminal records. Put $B=b^n$ and $H=Dn$. With local time $u$ and signed position $z$ the transfer has rule
$$
 z'=z+\sigma_n(z)+c-\sigma_n(u),\quad
 \sigma_n(l)=
 \begin{cases}
 s(l)&(0\le l<B),\\
 H-1-s(-1-l)&(-B\le l<0).
 \end{cases} \tag{2}
$$
It runs from the chosen record through the next hit of $B$ or clock $B$. Suppose at a clock $i\in\{1,2\}$ the state is
$$
                       z_i=H+O_b(\log n). \tag{3}
$$
Then the path from this point is successful for the ordinary rule (1).

We protect the ordinary updates through a near-linear time, then use the late-entry estimate. More precisely we only require protection until
$$
 U=n\exp\!\big(C_1\sqrt{(1+\log\log n)\log(2+\log\log n)}\big), \tag{4}
$$
with a sufficiently large fixed constant. At $c>a_0$ the linear delay in [FirstUnitCoefficient, Section 3](FirstUnitCoefficient.md) suffices. At $c=a_0$ the threshold of GrowthEquivalence for every fresh entry of size $H+O_b(1)$ is below $U$.

Take a power $W$ between $bU$ and $b^2U$. Until reaching $W$ or giving a negative output, the complement $W-1-z$ follows the reverse rule with coefficient $-c$ and decreasing clock $W-1-u$. By [AnyStride, (2)](AnyStride.md) its possible increase is at most
$$
                O_b\!\left(W b^{-\gamma\sqrt{\log_b W}}\right)=o(n)
$$
for a fixed $0<\gamma<\sqrt{2/D}$. Thus there is no loss on this part through time $U$. If the trajectory reaches $W$ early, any later fall below $W$ before $U$ gives deficit at most $O_b(\log W)$ by the clock cost and nonnegativity of the state digit sum. The same reverse estimate on every run below $W$ excludes a negative output through $U$.

A later negative output before the next record would force a fresh nonnegative entry at a clock above $U$ and height at most $H+O_b(1)$. From each such entry (1) applies until the next loss or first hit of $B$. If $c=a_0$ the late bound gives peak $O_b(n)$. Otherwise the linear-delay version of FirstUnitCoefficient, (5), gives peak at most
$$
                        3(c-a_0)B/b+O_b(n)<B/2 .
$$
This would exclude the next record. Thus the path stays nonnegative and is an ordinary comparison through that record. Its starting height (3) fits the polynomial allowance at scale $n$, so the indefinite continuation theorem applies to its ordinary coordinates. This proves the claim.

## 2. All sufficiently large inputs from a miss

For $E_p=[e]$, start (2) at $u=0,z=-1-e$. The next input is
$$
                          z_1=Dn+c-2-F(e). \tag{5}
$$
It satisfies (3). As $n$ varies over all sufficiently large integers this is exactly the full tail of the progression at clock one, because
$$
                      z_1+c-2\equiv 2(c-2-e)=2p\pmod D .
$$
Every sufficiently large clock-zero input maps into that progression at a sufficiently large height. This proves the first conclusion.

## 3. Starts obtained from an early record

For $E_p=(\tau,w)$ start at $u=-\tau,z=w$. Immediately afterwards the depth $v=-1-z$ is
$$
 v=H-2-c-F(w)-s(\tau-1).
$$
For each remaining step before clock zero take $v'=F(v)-c-s(-1-u)$. Thus the depth at zero is $H+O_b(\log n)$ and
$$
 z_1=H+c-2-F(v)=O_b(\log n).
$$
Whenever $z_1<0$ we have
$$
                   z_2=H+c-3-F(-1-z_1)=H+O_b(\log n) . \tag{6}
$$
This gives successful starts at clock two by Section 1.

The gaps in $n$ for which $z_1<0$ are bounded by a fixed constant. In fact in the formula for $z_1$ the sum of the $\tau$ digit sums from the first depth up to clock zero is subtracted from a fixed constant. It suffices that the **first** of these digit sums exceed a fixed bound. For any fixed $r$ the first depth runs through all residues modulo $b^r$ in $b^r$ consecutive choices of $n$ since $(D,b)=1$. Take the low digits all maximal, with $Dr$ above the bound. This proves the asserted proximity at clock two.

For existence at clock zero fix $p$ and take the least nonnegative representative $x_*$ of $p-c+1\bmod D$. We will construct $H=Dn$ so that the clock-zero input $H+x_*$ and the transfer from $(\tau,w)$ agree after updating from clock two. Choose a large multiple $M$ of $2D$, the repunit $J$ of length $M$, and put
$$
               L=J b^\lambda,\qquad H=L+M/2.
$$
For $b^\lambda>C_2 M$ with a sufficiently large fixed $C_2$, the same calculation as in [RecurringPassages, Section 3](../rivers/RecurringPassages.md) gives
$$
        z_1=-\tau M+O_b(\log M),\qquad
        z_2=L+(1/2-\tau)M+O_b(\log M).
$$
Each low part in the depth calculation is positive and $O_b(M)$, so $z_2-L$ is independent of $\lambda$. From the ordinary start $H+x_*$ the first two steps give
$$
                   x(2)=L+(1/2+2)M+O_b(\log M)
$$
with the same independence. Thus $z_2=L-f$ and $x(2)=L+j$ with $f,j$ positive of order $M$. Both have phase $4p$ at clock two in the sense of (1), hence $f+j\equiv0\bmod D$. Choosing
$$
                         \lambda=\frac{2+F(f-1)+F(j)}D
$$
is integral and valid for all large $M$. It gives $F(L-f)=F(L+j)$ by complementation, so there is equality at clock three. Here (6) satisfies (3) since $\log n\gg_b M$. The constructed clock-zero starts are successful by Section 1. $\square$

## 4. Consequence for a putative exceptional river

Take $P=b^h$, $Q=P/b$, $q=3+C-c$ and the constants of [RaisedCoefficient](../rivers/RaisedCoefficient.md). After subtracting $qQ$ in block 3 suppose that the clock-zero depth is nonnegative, that there is no further repetition and that the path remains nonnegative to $E=(b-q)Q$. If this start is successful, then the depth at $E$ is large enough for the left entrance of block 2.

For a proof write $l=3(c-a_0)$ and $d=b-q-l-2>0$. At $dQ$ the gap below $dQ$ is at most $h^5$ if positive. Otherwise the excess over $dQ$ on $[dQ,bQ)$ is delayed by $\gg_b h^4$ and begins at height $O_b(h)$. The upper bound from FirstUnitCoefficient, (5), applies exactly after matching prefix subtraction up to $bQ$, before any possible attainment of $bQ$. Consequently
$$
                 x(bQ)\le(d+l)Q+O_b(h)\le bQ-Q.
$$
At every later power use the same delayed bound for the excess over that power, starting with this gap. The gap at the following power is again a fixed positive fraction, since $(1+l)/b<1/2$. This contradicts success. This argument uses the mathematical continuation of (1) beyond $E$, independently of the physical change of drift there.

Until $E$ the actual depth is below $P$, so the complement $P-1-x$ obeys the decreasing rule of coefficient $-c$. Its peak from the bound at $dQ$ is at most $P-dQ+o(P)$ by AnyStride. This gives an offset at most $(q+l+2)Q+o(P)$ in the next block, within the left range since $q+l+2<M$ for large $b$.

Therefore any obstruction left by [FirstUnitCoefficient, Section 5](FirstUnitCoefficient.md) must use a phase $p$ **whose record is early**. At that phase the large clock-zero input would have to fail unit speed despite all the successful starts just constructed. A phase with a recurring miss cannot cause this obstruction.

## 5. The surplus at consecutive cuts

There is also a necessary condition involving only a finite portion of the physical path. Keep the translated path in Section 4 and suppose its terminal depth gives neither entrance of RaisedCoefficient, (5). Put $R=Q/b$, and use the integer allowance $J_b$ there. Then
$$
         x(jQ)>jQ+J_b R
          \qquad (0\le j\le J_b-l-2). \tag{7}
$$
Moreover for each $0\le j<J_b-l-2$ the level $(j+1)Q$ is already attained at $jQ$ or is attained before $jQ+(\Delta+2)R$.

Indeed, if the bound in (7) fails at $j$, on the next cell of length $Q$ the nonnegative excess over $jQ$ has initial height at most $J_b R$ or starts from a crossing of height $O_b(h)$. Thus the upper cell estimate in FirstUnitCoefficient gives
$$
                        x((j+1)Q)\le(j+1)Q+O_b(h).
$$
Use the last nonnegative portion above $(j+1)Q$ on the remaining clocks, if the path ends that high. Subtract $(j+1)Q$ in both coordinates. The updates remain exact, since both original inputs are below $P$. The starting height is $O_b(h)$ and the phase rotation is allowed. Use FirstUnitCoefficient, (2), with $B=Q$ and $d=b-q-j-1\ge2$. In the continuing case the terminal depth is $P-qQ+O_b(h)$. Otherwise it is at most
$$
                  (j+2+l)Q+O_b(h)\le J_bQ+O_b(h),
$$
using the proof of that result with the actual constant $l$ at $c$. Both are admitted, a contradiction.

For the last assertion suppose the level $(j+1)Q$ is first attained at or after $jQ+(\Delta+2)R$ in this cell. On each remaining $R$-cell of index $i\ge\Delta+2$, the ordered upper coefficient of the nonnegative excess over $(j+1)Q$ is $c+1-i<a_0$. Each new entry is $O_b(h)$. The subcritical peak and induction on the finitely many cells give $x((j+1)Q)\le(j+1)Q+O_b(h)$, contradicting (7) at $j+1$. The same contradiction is immediate if there is no attainment in this cell.

The [finite checks](verify_record_launches.py) test the progression and collision identities and the prefix relations. They do not decide infinite survival by simulation.
