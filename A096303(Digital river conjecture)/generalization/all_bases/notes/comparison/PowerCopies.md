# Exact copies at powers and at clocks of small digit sum

Keep [CenteredDigits](CenteredDigits.md), using $\bar s$ on digits $-1,\ldots,b-2$ and $s$ for ordinary digit sum. Write $D=b-1$, $a_n=(b^n-1)/D$, $T_n=b^n-a_n$ and $\sigma$ for doubling on the given nonzero stable cycle $\mathcal P$. Take $L$ in the band of [GridTransport](../rivers/GridTransport.md). At index $L$ the comparison is
$$
 X(t+1)=X(t)+\bar s(X(t))+C+L-\bar s(t),\qquad
 X(t)-t+C+L-1\equiv\sigma^t p\pmod D,\qquad p\in\mathcal P .         \tag{1}
$$
Use $L$ with $L+1$ in the band. All orders are sufficiently large at the fixed sufficiently large base.

**Theorem.** Put $s_*=\lfloor1.47K\rfloor-L$. Every solution from a fixed finite start has
$$
                X(t)=2t+O_b(1)\qquad(t\to\infty,\ s(t)\le s_*).     \tag{2}
$$
The dependence of the threshold on the starting point is allowed. In particular this holds at **every** sufficiently large power, with an error independent of its order.

More precisely, for $t>0$ as in (2) put $n=\nu_b(t)$, counting whole factors of $b$. As $n\to\infty$ we have
$$
                    X(t+i)=2t+Y(i)\qquad(-a_n\le i\le T_n),        \tag{3}
$$
where $Y$ solves (1) with index $L+s(t)$ and phase $\sigma^t p$. It starts at $-a_n$ with $Y(-a_n)+a_n$ in the actual domain $\mathcal D_{n,L+s(t)}$ of GridTransport. Its value at zero belongs to a **fixed finite set** independent of $n,t$. It has one of the $R_{L+s(t)}$ grid tails of CenteredDigits. The chosen solution can vary with $t$.

At bounded period there is a stronger version. For each fixed $0<\epsilon<1$, in all sufficiently large bases in terms of this bound and $\epsilon$, the restriction of (3) to
$$
                        -b^{(1-\epsilon)n}\le i\le T_n             \tag{4}
$$
holds with $Y$ one of the unique two-sided solutions (6) of CenteredDigits. Thus the entire copy on (4) is specified by one integer $m$ and the phase. These results concern a comparison, with no assertion of linear growth of the original digital river.

## 1. A finite set at the central clock

For a comparison at index $J$ in the band start at time $-a_n$ with a translated state in $\mathcal D_{n,J}$. The possible states at time zero belong to a fixed finite set for all sufficiently large $n$. This follows from the negative-clock descent in CenteredDigits, Section 2. In detail, write $B=b^n$, $V=B/b$, $W=V/b$. At the next clock $-a_{n-1}$ the translated state at this new order belongs to the corresponding interval enlarged by $O_b(n)$ on either end, by (8)–(9) of [GridDescent](../rivers/GridDescent.md). Replace a state in that enlargement by an input within the interval in the same phase. It gives agreement before $-a_{n-2}$ by Section 1 there, with the uniform constants of [UniformGrid](../rivers/UniformGrid.md). Hence this replacement does not change the state at time zero.

Continue to one fixed order above all needed cutoffs. Its domain is finite, proving the assertion. Each resulting trajectory is in a grid tail by the bijections at $T_n$ of CenteredDigits. No assertion about the size of the finite set in terms of $b$ is needed.

## 2. A single nonzero digit

Take $t=kB$, $1\le k\le s_*$. At $T_n$ write
$$
                             X(T_n)=2B-a_n+v .
$$
By (3) of CenteredDigits, $v\in\mathcal D_{n,L+1}$ for large $n$. At clocks $B+i$ subtract $2B$ in space. The identities
$$
  \bar s(B+i)=1+\bar s(i),\qquad
  \bar s(2B+y)=2+\bar s(y)
$$
hold on $-a_n\le i<T_n$ and $-B\le y+a_n<3B$. These follow directly from (4) of CenteredDigits, since the higher digits are still in the alphabet. Thus the translated solution uses $L+1$, and on the chart starting at $-a_n$ it has input $v$. The two-removal estimate of GridTransport keeps it in the stated range. Its final value at $T_n$ is $2B-a_n+M_{n,L+1}(v)$.

Induct over $1\le j\le k$. At $jB-a_n$ the translated state $X(jB-a_n)-2jB+a_n$ is in $\mathcal D_{n,L+j}$ by the preceding step and the inclusion (1) of GridTransport. In the two digit identities replace $1$ and $2$ by $j$ and $2j$. They hold since $2k+3<b-1$. This gives (3) at $kB$, and Section 1 gives the finite set at its center. The new normalized phase is $\sigma^{kB}p$ because $kB\equiv k\bmod D$.

## 3. Several digits

Remove the largest place of $t$ first, writing $t=kB+v$ with $0<v<B$. The copy at $kB$ is available from time zero up to $T_n$ on its own clock, where $n$ denotes the exponent of this leading place in this paragraph. Its starting value is from the finite set in Section 1. If the least nonzero place of $v$ is $r<n$, then
$$
                 [v-a_r,v+T_r]\subseteq [0,T_n].
$$
Indeed $v\ge b^r$ and $v+T_r\le(s_*+1)B/b<T_n$. Apply the result for one fewer nonzero digit to that copy, taking a common cutoff over its finite possible initial data. The index increases by $s(v)$ and its phase advances another $v$. This gives (3), including the initial domain assertion. Only boundedly many steps at the given base are required.

For (2), choose a cutoff $r_0$ that works for (3) and write $t=w+u$ with $b^{r_0}\mid w$, $0\le u<b^{r_0}$. For large $t$ we have $w>0$. When $u<T_{\nu_b(w)}$ the claim follows by iterating from a finite set through a bounded number of steps. In fact $u\le s_* b^{r_0-1}<T_{r_0}$. This proves the uniform error in (2).

## 4. Selecting a two-sided copy

At a fixed bound on $\ell=|\mathcal P|$ the parameter $\beta=\Xi+\Lambda$ is bounded below. For $Y$ in (3) apply the same descent as in Section 1. Use [RepeatedCells](../rivers/RepeatedCells.md) with fixed interior margins covering all the values of $(J-m)/K$ from our band. Its exceptional sets have upper mean cardinality $O(\ell/(\beta^2\log b))$ by UniformGrid. The proportion of orders with a nonempty exceptional set is bounded by the same expression in upper density. This can be made smaller than $\epsilon/4$.

Consequently for all sufficiently large $n$ some $j$ with $(1-\epsilon/2)n<j\le n$ has an empty exceptional set at order $j-2$. Descend to order $j$, allowing the replacements of Section 1. In (8) of GridDescent at this order the last remainder is now either small or within $O_b(j)$ of the upper end. More explicitly with $W=b^{j-2}$ it lies in
$$
           [-O_b(j),M K W/b]\ \cup\
                     [W-O_b(j),W+O_b(j)]
$$
for the fixed $M$ of RepeatedCells. Thus the input at order $j-1$ is at a grid point up to $O_b(j)$ or a small positive displacement at most $MK W/b$. Since $K/b=o(1)$ this lies in the agreement range of GridDescent, Section 1. It gives the same trajectory as an endpoint input of that phase by the fourth short cell, before $-a_{j-2}$. The replacements made at earlier stages also agree by this time.

The grid point corresponds to the two-sided trajectory of CenteredDigits, Section 4. In fact at $-a_{j-1}$ that trajectory differs from the exact grid by $O_b(j)$ with the same phase, so the very same agreement applies. Since $a_{j-2}>b^{(1-\epsilon)n}$ eventually, (4) follows. $\square$

## 5. A finite action on the distinct tails

For all large $n$, translation by $b^n$ in time and subtraction of $2b^n$ in space as in (3) gives an injection from the $N_L$ tails at $L$ into the $R_{L+1}$ grid tails at $L+1$. Take one representative per tail, which is possible by finiteness in CenteredDigits. Representatives of the same tail agree on all the translated intervals once $n$ is sufficiently large for that fixed pair. Different tails have different states at the translated deadline. Those states are in the grid image at $T_n$, on which distinct elements have distinct futures by the bijection in CenteredDigits. This proves injectivity. It does not require that a single $n$ work for arbitrarily late choices of representatives.

Let $\iota_{n,L}$ denote the restriction to the $R_L$ grid tails. It is independent of the representatives once $n$ is sufficiently large for two fixed selections. If $R_L=R_{L+1}$ this is a bijection. For $t$ as in (3) the action on the grid tails is the composition of $\iota_{n,J}$ for the nonzero digits in **decreasing** order of their exponents, once per unit in the digit. The index $J$ increases by one at every application. For a repeated digit this follows from the exact successive cells of Section 2 and the definition of the states at $T_n$. For different digits use Section 3. At clock zero each copy starts in a fixed finite set. Hence the time after which it agrees with the selected representative of its grid tail is bounded over all possibilities at this base. Taking the least nonzero exponent sufficiently large justifies each substitution.

The [checks](verify_power_copies.py) verify the centered digit identities for several units, the clock intervals, and the finite-set action on translated trajectories. They are separate from the limiting rank and density arguments.
