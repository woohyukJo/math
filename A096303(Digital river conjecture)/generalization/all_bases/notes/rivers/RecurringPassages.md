# At most one recurring terminal record per phase below the maximal threshold

Use the hypotheses of [PhaseBridgeSeveral](PhaseBridgeSeveral.md), with the estimates of [PhaseBridgeSubdivisions](PhaseBridgeSubdivisions.md). Write $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$, $F(x)=x+s(x)$, and take the **maximum** coefficient $A$. Fix one comparison set $\mathcal P$ with upper threshold $a<A$. Use its stable lift modulo $D$. Thus $c=A-a>0$. Assume the exit hypothesis at $a$. We make no separate exit assumption at $A$ on this set.

For $P=b^h$ consider
$$
 x(t+1)=F(x(t))+A-s(t),\qquad
 x(t)-t+A-1\equiv 2^t p\pmod D,\quad p\in\mathcal P. \tag{1}
$$
Allow initial clock and height in $[0,h^4]$. Use only paths nonnegative up to the first hit of $P$ or through clock $P$, whichever comes first. The following records distinguish the two ways to finish.

* An early hit at $P-\tau$ with value $P+w$ gives the record $(\tau,w)$, with tag $\xi=2^\tau(\tau+w+A-1)\bmod D$.
* No hit by clock $P$ gives the record $[e]$, $e=P-1-x(P)\ge0$, with tag $\xi=A-2-e\bmod D$.

Both formulas give $2^P p$ modulo $D$. All records lie in a fixed finite list, by Sections 2–3 of PhaseBridgeSeveral. In particular the leads $\tau$ are positive. Call a record recurring if it occurs for arbitrarily large $h$. Denote their set by $\mathcal E$.

**Theorem.** For every sufficiently large $h$ the possible records are exactly $\mathcal E$. There is exactly one member of $\mathcal E$ for each tag of $\mathcal P$. In particular a fixed phase cannot keep producing both an early hit and a bounded positive offset.

This is a rigidity result about the exact equation at the higher coefficient. We do not assume that a terminal gap above zero never occurs. Section 5 explains the application to the physical alternatives and the resulting bound for the number of rivers.

## 1. Bounds before the terminal time

We give details of the estimates used on a much shorter last interval. The bounds apply also to the signed comparison of [PhaseBridgeSeveral, Section 4](PhaseBridgeSeveral.md) from the early entry or initial reset of the final block and before a hit, with entries of polynomial size in $h$ at early clocks. For signed paths, a return to (1) after a negative input has height $O_b(h)$. There is no repetition in the portion except for the stopping hit, if any.

Let $n$ be sufficiently large and $h\ge n+3$. Set $B=b^n$. On
$$
                     P-2B\le t\le P
$$
through the last input before stopping, one has
$$
                     t-C_1 n\le x(t)\le t+C_1 n . \tag{2}
$$
The constants are independent of $n,h$.

For the upper estimate, use the interval argument of PhaseBridgeSeveral, Section 2. On intervals of length $b^{h-1}$ the excess over the matching left position pivot has the same ordered upper comparison. Entries of polynomial size cannot reach the next pivot before local clock $(\Delta+5)b^{h-2}$, by PhaseBridgeSubdivisions. Afterwards the excess over the next pivot uses a coefficient below $a$ on each of the remaining $b^{h-2}$ pieces. This gives $O_b(h)$ excess past the right endpoint, including if the input was a crossing from below. Iterate this argument in the nested last intervals down to length $bB$. At spatial and clock length $b^l$ the entry bound to the last interval is $O_b(l+1)$. Indeed a fresh crossing within this interval gains at most $D(l+1)+|A|+2$ since the clock prefix is the complement of those low places. One may take the upper bound on every nonnegative excess portion, including restarts, as in [CriticalPassages, Section 2](../comparison/CriticalPassages.md). For the initial signed portions the same first subdivision works, since a fresh crossing into the positive comparison is $O_b(h)$.

In the interval of length $bB$, apply [LogarithmicError, Section 1](../comparison/LogarithmicError.md) with speed one, $\beta=(\Delta+5)/b$ and one prefix digit. Its first hypothesis is exactly the crossing exclusion just used. The second holds since $A+1-(\Delta+5)<a$. This gives the upper estimate of (2). A negative excess already satisfies it. The same argument shows that before the interval of length $bB$ the path cannot reach $P-B$: in the preceding subdivisions its peak before each last subinterval is at most the left endpoint of that subinterval plus $O_b(l+1)$, with $l$ its exponent.

For the lower estimate use the shortening argument of PhaseBridgeSeveral, Section 3. The path is present at the required starting time $cP/b^2$ unless it has already hit. Hits are within a fixed number of clocks of $P$. All the reductions to a fixed shift $cS$ finish before $P/2$ for large $b$, where $S$ is a fixed sufficiently high power of $b$. Thus the aligned waiting bound of [PhaseBridgeDelay, Section 3](PhaseBridgeDelay.md) applies from then on with that shift. At an aligned time $t$ in the range of (2), with $S\mid t$, there is a watched multiple $V$ of $S$ satisfying
$$
              t-cS\le V<P,\qquad x(t)\ge V-1-5D\nu_b(V)/4 . \tag{3}
$$
Here the path has not yet attained $P$. The upper bound on $V$ follows because watched levels are attained or are the current shifted aligned target below $P$. In the indicated range $\nu_b(V)\le n+O_b(1)$, since $P-V\le 2B+cS$ and $V<P$. This argument works also with $2B+S$ in place of $2B$. Between consecutive aligned times there are only $S$ steps. While below $P$ and within $3B$ of it the identity $s(x)=Dh-s(P-1-x)$ bounds the loss on each step by $O_b(n)$, since $s(t)\le Dh$ before $P$. For $n$ large the estimate validates the stated region by first crossing. This proves the lower estimate on the intermediate clocks as well.

## 2. A map on the recurring records

Put $C=P-B$ and $I=P-2B$. At clock $I+n^2$ subtract $I$ from time and state. The new input is nonnegative and at most $2n^2$ by (2). It stays nonnegative until clock $C$ and the comparison is exact up to its first hit of $B$ in local coordinates. Indeed $s(I+t)=s(I)+s(t)$ for $0\le t<B$, and the state prefix also adds exactly while the local input lies in $[0,B)$. The phase is allowed since translation by $I$ is an allowed rotation. No earlier input reached $C$, by the preceding upper estimate. Thus the portion through clock $C$ supplies a record at exponent $n$. Likewise subtraction of $C$ at clock $C+n^2$ supplies the original terminal record at exponent $n$. The entire interval between these starting points is present for large $n$ because of the fixed lead bound. On the two local portions the shifts in the normalized phase are multiplication by $2^I$ and $2^C$, respectively, and $g$ divides both $I$ and $C$. Both local initial sizes are within $n^4$.

Consequently every recurring record is present at every sufficiently large $n$, by choosing $h$ arbitrarily large. The other records disappear eventually since the original list is finite. Moreover each terminal record $E\in\mathcal E$ can be obtained from a record $E'\in\mathcal E$ at the preceding cut $C$. We now check that this transfer depends only on $n$ and $E'$.

In coordinates $u=t-C,\ z=x-C$ define
$$
 \sigma_n(l)=
 \begin{cases}
 s(l),&0\le l<B,\\
 Dn-1-s(-1-l),&-B\le l<0 .
 \end{cases}
$$
The local rule is
$$
 z'=z+\sigma_n(z)+A-\sigma_n(u). \tag{4}
$$
Indeed $s(C+l)=s(C)+\sigma_n(l)$ on this range since $\nu_b(C)=n$. From a record $(\tau,w)$ start at $u=-\tau$, $z=w$. From a record $[e]$ start at $u=0$, $z=-1-e$. Continue to the first hit of $B$ or to $u=B$. Formula (2) guarantees valid inputs for the actual transfers, including any temporary negative $z$. These instructions are deterministic and do not involve $h$.

Every member of $\mathcal E$ has an incoming transfer, for each sufficiently large fixed $n$. A partial function on a finite set with this property must be a permutation. Thus for **every sufficiently large integer $n$** (4) gives a permutation $G_n$ of $\mathcal E$. On tags it acts as multiplication by $2^B$. In particular two distinct records in this set may never have the same state at the same local time before their final stops.

## 3. Colliding two records of the same tag

Write $H=Dn$ and consider only the first few steps of (4). We can choose any sufficiently large $H$ divisible by $D$. We show that for two different records with the same tag there are arbitrarily large choices on which the two states become equal at the same clock. This contradicts Section 2.

For $z<0$ write $v=-1-z$. An early record gives at $u=-\tau+1$
$$
                 v=H-2-A-F(w)-s(\tau-1).
$$
For the remaining steps with $u<0$ the update is
$$
                 v'=F(v)-A-s(-1-u).
$$
These depths are positive up to and including clock zero for large $H$. For either kind of record, at clock zero take this $v$ or the specified $e$ of $[e]$. The next two states satisfy
$$
 z_1=H+A-2-F(v),\qquad
 z_2=
 \begin{cases}
 H+A-3-F(-1-z_1),& z_1<0,\\
 F(z_1)+A-1,&z_1\ge0 .
 \end{cases} \tag{5}
$$
All the inputs considered below are $O_b(H)$ in magnitude and lie strictly inside the range of (4).

**Equal leads or two records of the form $[e]$.** For equal leads the numbers $w$ agree modulo $D$. In fact $\tau+w+A-1$ lies in the stable subgroup, on which multiplication by $2^\tau$ is injective. Likewise two offsets $e$ with equal tags agree modulo $D$. In the first case we compare the two depths just after the initial step, and in the second case the two values of $z_1$. In either comparison the numbers are $H+c_1,H+c_2$, with constant difference divisible by $D$.

If the difference vanishes we are done. Otherwise put $g_0=|c_1-c_2|$ and
$$
 q=\frac{g_0+1+s(g_0-1)}D,\qquad X=L b^{q+1}+b^q-g_0 .
$$
Here $q$ is integral and $b^q>g_0$ since $g_0$ is a positive multiple of $D$. We have $s(X)-s(X+g_0)=Dq-s(g_0-1)-1=g_0$. Choose arbitrarily large $L$ in the residue class making $H=X-\min(c_1,c_2)$ divisible by $D$. The next step uses the equal values $F(X)=F(X+g_0)$ with the same remaining terms, including the case $\tau=1$ where (5) applies to the depths. This gives the collision.

**Different leads or different kinds.** Assign the integer $\gamma=-\tau$ to an early record and $\gamma=1$ to $[e]$. Order our records by $\gamma_1<\gamma_2$. Choose a large positive multiple $M$ of $2D$ and $U>0$ divisible by $D$, with $U=O_b(M)$ and
$$
 U+\gamma_1M\le-M/2,\qquad U+\gamma_2 M\ge M/2 .
$$
For two early records use $U=-(\gamma_1+\gamma_2)M/2$. When the second record is $[e]$ take $U=M/2$. Let $J$ be the base-$b$ repunit with $M$ digits. Set
$$
                   L=J b^\lambda,\qquad H=L+U.
$$
This is divisible by $D$ for every positive $\lambda$.

For all $b^\lambda>C_2 M$ with $C_2$ sufficiently large, (5) gives
$$
                     z_2=L+U+\gamma M+O_b(\log M). \tag{6}
$$
The difference $z_2-L$ is **independent** of $\lambda$ in this range. Indeed on the early branch the first depth is $L+U+O_b(1)$. Each of the next $\tau-1$ steps adds $M+O_b(\log M)$ because the low part is positive and below $b^\lambda$. Thus $z_1=-\tau M+O_b(\log M)$, which gives (6) by the negative branch. On the other branch $z_1=L+U+O_b(1)$, so its digit sum is $M+O_b(\log M)$ and again (6) follows.

Write the two results as $L-f$ and $L+j$, with $f,j$ both positive and of order $M$. The residue $z-u+A-1$ doubles in (4), so at $u=2$ both residues are $4\xi$ and $f+j\equiv0\bmod D$. Since $J$ ends in $1$,
$$
 F(L-f)-F(L+j)=D\lambda-2-F(f-1)-F(j).
$$
Choose
$$
                   \lambda=\frac{2+F(f-1)+F(j)}D .
$$
It is integral by the congruence, and grows at least linearly in $M$, so the required separation holds for all large $M$. The two states coincide at $u=3$, as desired. This proves the uniqueness assertion. $\square$

## 4. Which tags occur?

In fact **every tag in $\mathcal P$ occurs** under the stated hypotheses. For a prescribed $\xi$ take $p=2^{-P}\xi$ in the stable lift, in $\mathcal P$ since $g\mid P$. At clock zero choose the least nonnegative residue of $p-A+1$ as initial height. Run (1), continuing any negative input by the signed rule
$$
       x'=x+Dh+A-s(t+1)-s(-1-x).
$$
The residue identity of (1) persists on these steps. Use the same stopping convention at $P$. This is exactly the signed comparison for the final block. Its negative magnitudes are bounded by the reverse estimate of [PhaseBridgeDelay](PhaseBridgeDelay.md). Thus a new nonnegative portion starts at height $O_b(h)$. The early hit bound and the shifted lower estimate of PhaseBridgeSeveral apply. We obtain a terminal record of tag $\xi$, with (2) holding on the last interval. The projection at $C+n^2$ in Section 2 gives a record of the ordinary nonnegative comparison at exponent $n$ with the same tag. Taking $n$ arbitrarily large proves the claim. This argument uses the signed continuation to exhibit records. It does not assert survival of every original nonnegative trajectory.

The same projection applies to the actual signed terminal portions in PhaseBridgeSeveral, uniformly in their early entries. In particular the unique records describe all those exits when $h$ is large. To see uniformity one can fix any sufficiently large $n$ where the recurring set has stabilized and then take $h\ge n+3$ sufficiently large for the signed estimates. On the recurring list the action of $G_n$ is now completely specified by
$$
                         E_\xi\longmapsto E_{2^{b^n}\xi}.
$$
A positive offset need not have a positive offset as its successor.

## 5. Consequence for the number of rivers

Use the notation of [RepeatedPassages](../common/RepeatedPassages.md), with cycle length $\ell$, $g$ subsets of size $\ell/g$ and $\mathcal M=\{r:a_r=A\}$. Let $p_+$ be the number of tags in the lower sets whose unique record is of the form $[e]$. Under the hypotheses of PhaseBridgeSeveral the number of meeting classes on this label at any fixed external drift is at most
$$
 \boxed{\quad \min\left\{\frac{\ell}{g}|\mathcal M|,\ 1+p_+\right\},
             \qquad p_+\le\frac{\ell}{g}(g-|\mathcal M|). \quad} \tag{7}
$$
The first bound is that of RepeatedPassages. For the second, realize the entire finite list of early records by [PhaseBridge](PhaseBridge.md) with arbitrarily large height. The preceding three blocks have the required drifts, and any fixed finite set of starts enters them within the prescribed bounds, as in [PhaseBridgePowers, Section 6](PhaseBridgePowers.md). Every early record leads to a common point. All remaining arrivals lie in the $p_+$ singletons $Y+e$, because a maximal set requires only early records. This proves the second bound by applying it to a hypothetical larger finite collection of disjoint orbits.

The [integer checks](verify_recurring_passages.py) illustrate the two collision constructions, the signed rule at a cut and the action on tags. They do not verify the exit hypothesis or the assertion that any specific list recurs.
