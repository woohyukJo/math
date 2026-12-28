# A single power, a fixed subcritical coefficient and a longer row test

Fix a sufficiently large base and the label and rotation orbit of [InnerRows](InnerRows.md). Write $D=b-1=2^\alpha m$, $s=s_b$ and $F(x)=x+s(x)$. Take any fixed $A<a_0$ with $a_0$ the ordered upper threshold on the whole negative stable cycle. Put
$$
 P=b^r,\qquad d=P-Dr-A,\qquad T_d(x)=F(x)+d,\qquad
              E(r)=\sqrt{r\log\log(10+r)} .
$$
Fix $0<\eta<1$. Constants may depend on the fixed data. We use $\log_b^*$ with threshold 1.

**Theorem (hand proof candidate).** At all sufficiently large exponents $r$ supplied by [InnerRows, (1)](InnerRows.md), there are $\nu,N$ with
$$
          r+c_b\sqrt r\le\nu\le r+O_b(E(r)),\qquad
                          N=b^\nu+P-O_b(r)
$$
and constants $\delta,c_1>0$ such that the exact equivalence
$$
 \boxed{\quad
       T_d^{N-i}(x)=T_d^{N-i'}(x')
       \quad\Longleftrightarrow\quad
          2^{-i}(x+d)\equiv2^{-i'}(x'+d)\pmod m
       \quad}                                                       \tag{1}
$$
holds on **all** the rows
$$
         0\le i\le(1-\eta)b^\nu,\qquad x\ge0,\qquad
           -c_1 P b^{-\log_b^* r/D}\le x-iP\le\delta P.             \tag{2}
$$
As in InnerRows the corrected negative phases must have their stable lifts in the chosen rotation orbit. If several rotation orbits on this label are regular at the inner height the result is simultaneous on them. For every fixed external drift residue one may choose a fixed $A<a_0$ giving that residue for $d$, since $d\equiv1-A\bmod D$.

In particular the ratio of the allowed number of rows to the row length tends to infinity faster than every power of $r$. The right width has a fixed positive ratio to the step scale. The left width loses only $\log_b^*r/D+O_b(1)$ places. We pay for this with additional time and the sparse choice of exponents. No second drift is chosen independently.

## 1. Bringing both sides through a power at a prescribed drift

We prove a first-crossing statement valid at **every** sufficiently large $r$. It is here that we use $A<a_0$ in place of the growing margin of [LateRows](LateRows.md). The coefficients of that note need not have this form. We describe the change of argument.

Use the displacement $y=x-iP$ in the actual row at index $i$, with $z=-1-y$ when $y<0$. Write $C=Dr+A$. The rules from InnerRows are
$$
         y'=F(y)+s(i)-C\quad(y\ge0),\qquad
         z'=F(z)+A-s(i-1)\quad(y<0).                                \tag{3}
$$
They apply for $-P\le y<P$, with no restriction $i<P$ in the digit identities. Through $i<b^{2r}$ every change of sign has new magnitude $O_b(r)$. Every negative run from such a change has depth $O_b(r)$ by [GrowthEquivalence](../comparison/GrowthEquivalence.md). More generally there is a fixed $C_*$ such that from any negative start of depth $\le W$ the depth is bounded by $C_*(W+r)$ before the next switch. This includes any initial nonstable steps, as in InnerRows.

Set $H=100D(r+2)$. Use the same ceiling $M$ and cost $J$ as in [FirstExcursion](FirstExcursion.md), so $H\le M<(b+1)H$ and $J=\log_b^* r+O_b(1)$. Choose
$$
                u=r-\lceil J/D\rceil-6,\qquad R=b^u .
$$
Thus $R=o(P)$ and $R\asymp_b P b^{-\log_b^* r/D}$. Use the envelope
$$
             U_0=M,\qquad
       U_{i+1}=\max(M,G(U_i)+1+s(i)-C),\quad
                      G(v)=\max_{0\le w\le v}F(w).                 \tag{4}
$$
Write $\nu+1$ for the first exponent for which this envelope reaches $R$ using inputs below $b^{\nu+1}$. By Section 2 of FirstExcursion, $\nu$ has the claimed bounds. Its proof only uses that $Dr-C$ is $O_b(r^{1/3})$ in absolute value, even with the additional coefficient unit in (4). Indeed the reverse costs at the two comparison lengths are $Dn-C+1$. No negative-side bound from that note is needed here.

Through the output at $b^\nu$ every fresh positive run stays below $R$ by (4). The extra unit gives another useful property. From any initial $0\le y\le Y$ with $Y$ a power of $b$ smaller than $P/2$, every continuous positive run stays below $Y+R$. On the excess over $Y$ use subadditivity and $s(Y)=1$, and a fresh crossing from below $Y$ gives excess below $M$. These arguments can be stopped at a first failed chart bound. All positive bounds used below are strictly below $P$ for large $r$.

## 2. A linear interval on the right

Choose a fixed $q\ge2$ with $2 b^{1-q}<\eta$. Use
$$
                      i_0=b^\nu-b^{\nu+1-q}.
$$
All starts in (2) precede this row. Its digit sum is $D(q-1)$. Take $k_0$ a sufficiently large fixed integer that $D k_0+A-D(q-1)$ is at least the increasing-clock constant $A_0(b,1)$ of [AnyStride](../comparison/AnyStride.md). Put $Y=b^{r-k_0-1}$, decreasing it by increasing $k_0$ if needed to have $Y<P/2$, and take $\delta=Y/P$.

If an initial nonnegative run persists to $i_0$, then $y<Y+R<bY$ there. At successive clocks $i_0+j$ the complement $v=bY-1-y$ satisfies
$$
                 v'\ge F(v)+Dk_0+A-D(q-1)-s(j).
$$
As in Section 1 of InnerRows, it stays nonnegative and reaches $bY$ in at most $2bY$ steps. These steps fit since $\nu-r\to\infty$. Thus every initial positive run switches, and all later positive runs have the smaller bound $R$.

## 3. A left interval with an iterated logarithm in the exponent

Use $E_q=R/b^{q+2}$ and choose $c_1$ small enough in (2) that $C_*(c_1 P b^{-\log_b^*r/D}+r)<E_q/2$. This is possible by the estimate for $R$. On an initial negative run, $v=E_q+y$ is strictly between $0$ and $E_q$, and by (3)
$$
              v'=F(v)+D(r-u+q+2)+s(i-1)-C .                        \tag{5}
$$
The witness of (4) above supplies a nonnegative path $p$ from height $\le H$ to at least $2E_q$ in a single $q$-digit piece as in [LateRows, Section 2](LateRows.md). Indeed split its first ascent by the $q$ leading digits of the input. One piece has gain at least $(R-M)/b^q>3E_q$. The least multiple of $E_q$ above or at the starting height has digit sum at most $D(q+2)$. Use the final uninterrupted part above that pivot, with the maximizing inputs of $G$ as in Section 4 of FirstExcursion.

Copy it into the final interval $[i_0,b^\nu)$ using the same low clock $t$, with no stride adjustment. In particular
$$
                     s(i_0+t-1)\ge D(q-1)+s(t)-1
$$
for all those inputs, by subadditivity including $t=0$. The cost of the original time prefix is at most $Dq$. Thus (5) has advantage over the upper rule for $p$ at least
$$
          D(r-u+q+2)+D(q-1)-1-D(q+2)-Dq-1
                        =D(r-u-1)-2\ \ge J .
$$
The last subtracted unit pays for (4). Tracking $p-v$ with ceiling $M$ now forces a switch by the last copied output. In fact a nonnegative gap up to $M$ stays at most $M$ by the defining ceiling and a negative gap uses $s(p)\le Du<M$. Since initially $p\le H$, a run staying negative would give $v\ge2E_q-M>E_q$ at the end.

On the last $r^2$ inputs below $b^\nu$, $s(i)$ exceeds $C$ and $s(i-1)\ge Dr$ for large $r$ by the lower bound on $\nu$. A negative depth already reduced to $O_b(r)$ disappears in boundedly many steps. No negative run can begin there. This also covers an initial run whose switch takes place within these last steps. Therefore all starts in (2) have first offset at $P b^\nu$ in
$$
                            0\le y<R                                \tag{6}
$$
after exactly $b^\nu-i$ steps. No earlier center can reach the boundary with $y<P$.

## 4. Finishing without changing the physical rule

The computation in (6) used all sufficiently large $r$. Now impose (1) of InnerRows using the chosen regular orbit. The block starting at $P b^\nu$ and of width $P b^\nu$ has drift $d+1=P-Dr-(A-1)$ on its offsets. This is still subcritical. By (6) all offsets belong to the positive linear interval on row zero of InnerRows with this new coefficient. Their negative phase lifts belong to the same orbit since the shift in the starting time is $b^\nu$, divisible by $g$ for large $r$.

Apply (3) there. The local meeting takes $P-O_b(r)$ further steps, less than $P^2$ in position, which fits in the new block. Its time added to $b^\nu$ defines $N$. The phase at the preceding crossing is $2^{b^\nu-i}(x+d)$, giving (1). $\square$

The [checks](verify_long_power_rows.py) cover the extra unit, the starting ceiling for arbitrary fixed $A$, the translated end of the clock and the two stage counts. The windows still omit possible entrances, and equality of corrected phases is essential to (1).
