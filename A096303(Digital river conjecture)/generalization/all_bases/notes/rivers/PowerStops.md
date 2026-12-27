# Prescribing displacements by waiting at successive powers

Let $b\ge4$, $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$, $F(x)=x+s(x)$. Fix a nonzero doubling cycle $\mathcal C$ modulo $m$ of length $\ell$. Use the constants of [StationaryCycles](StationaryCycles.md), in particular
$$
              A=L+1,\qquad f_A(x)=F(x)-A,\qquad
                  P=b^p,\qquad \mu=Dp/2 .
$$
Take $p\to\infty$ at the fixed base. All constants and the asymptotic errors may depend on the fixed data. We use a **fixed finite list** of inputs $i=1,\ldots,t$ with $t\ge1$.

**Theorem.** Fix real $a_i\ge0$ and desired residues $\kappa_i\bmod\ell$. At a descending index $j=N-l$, with fixed $l\ge0$, let the inputs be
$$
                       y^{(i)}=(1+a_i)P+o(P).
$$
Suppose $y^{(i)}-A\bmod D$ is on the stable lift of $\mathcal C$, and different desired residues have different initial phases modulo $m$. There are a fixed positive integer $M$ and
$$
                          N=\lfloor (M-1)P/\mu\rfloor
$$
for which using one sequence of adjustments in
$$
           y_{j-1}=F(y_j)-A+S_j,\qquad j=N-l,\ldots,1               \tag{1}
$$
gives, for each input,
$$
        \boxed{\quad y_0^{(i)}=(M-k_i)P+o(P),\qquad
            1\le k_i\le(2t+1)\ell,\qquad k_i\equiv\kappa_i\bmod\ell .
             \quad}                                                 \tag{2}
$$
The $k_i$ are chosen during the proof. The constant $M$ can be chosen before seeing the errors in the initial values. All positions are positive and $O(P)$. All adjustments are multiples of $D$. Only a bounded number are nonzero; they use $j>N/2$ with $b\nmid j$. Each is bounded except for possible $O(p)$ adjustments at $j\equiv-1\bmod b$.

Thus the prescribed changes of phase index cost **only $O(\log P)$ digits** in one multiplier, as proved in Section 4. This is a different requirement from [SparseSteps](SparseSteps.md): the freedom to add periods to the desired displacements is important. The application to unequal-time meetings is [PowerPrograms](PowerPrograms.md).

## 1. Waiting and releasing

Use $V,B$ from StationaryCycles, Section 2, and write $R$ for a fixed multiple of $V$ larger than $B+A+1$. At every sufficiently large power $Y$, the cycles of $f_A$ of our label in $[Y,Y+B)$ are exactly the translates of cycles at $L$. In particular we have a periodic point of each stable phase in this interval. From $Y+R$ upwards one cannot revisit these cycles: the barrier at $Y+R$ keeps the position at least $Y+R-A>Y+B$. At any prescribed index one may release a site on such a cycle by adding a fixed multiple of $D$ larger than $R$ to the ordinary output. This affects every other site by the same bounded amount.

In a segment where we wish all sites to travel, follow $f_A$. At each index $j\equiv-1\bmod b$ add this release amount if any site currently belongs to a cycle of the label. We call this free travel. We will use it for adjustments only while $j>N/2$. If all positions are in $[cP,C P]$ for fixed $0<c<C$, only boundedly many powers can support cycles there. Each site on each such power can cause at most one release. A repeated value between adjustments lies on a cycle, so at most $b$ additional steps are taken on that cycle before an adjustment or the end of the segment. By (2) of StationaryCycles we have, on any such segment of $n\le N$ steps and simultaneously at every intermediate time,
$$
                           y_n-y_{\rm start}=n\mu+o(P),             \tag{3}
$$
where the subscript $n$ here counts elapsed steps. This remains true with a bounded number of extra steps of size $O(p)$. For a site on an uninterrupted segment without the release rule, the upper bound in (3) always holds.

The fixed bounds on positions used here can be imposed by first crossing. Indeed each downward excursion at fixed subtraction loses at most $V+A$ from any earlier input by the barrier. Positive additions do not spoil this bound. A bounded number of $O(p)$ adjustments may lower the initial floor by $O(p)$. Hence our starts stay above $P/2$ eventually. For an upper bound take a fixed sufficiently large $C$ depending on $M$ and the initial constants. Below $CP$ each ordinary increase is at most $2Dp$ for sufficiently large $p$. The total ordinary increase through $N$ steps is thus at most $4MP$. Before a putative first failure of the bound there can be only $O_{b,C,t}(1)$ releases per free segment. We use only boundedly many such segments. With $C>4M+3+\max a_i$ the additional $O_{b,C,t}(p)$ changes cannot violate the bound.

## 2. Putting a chosen site on a cycle

Consider a power $Y$ and a nonempty set of sites, all at or above $Y$, with the least of them at $Y+O(p)$. Assume $j\equiv-1\bmod b$ and $j-1>N/2$. We show how to use two steps such that at least one of these sites is placed on a translated cycle at $Y$, and every site in the set is either on that same point or at least $Y+R$.

Form the provisional first outputs $f_A(y)$ of this set. Sort them and take the first group, continuing from the minimum until a gap larger than a fixed $G>R+2D+A$ occurs. Let $x$ be the greatest output of the group. It is $Y+O(p)$ because the group spans at most $tG$. Add a common multiple of $D$ at this first step to move $x$ to
$$
                         Y+\gamma b^r,\qquad 1\le\gamma\le D ,
$$
where $r$ is a sufficiently large fixed integer and $\gamma$ gives the required residue. The adjustment is $O(p)$. All the sites equal to $x$ now agree. The next ordinary output from that point is $Y+\gamma b^r+1+\gamma-A$.

For a lower point in the group at distance $1\le u\le tG$, the next output exceeds this one by
$$
                           Dr-1-u-s(u-1).
$$
Indeed $b^r>tG$ and subtraction of $u$ borrows from the digit $\gamma$. Choose $r$ making this difference greater than $R$. For a point above the group the next output exceeds the chosen output by at least $G-1-\gamma>R$, using only nonnegativity of its digit sum. Thus all the other outputs are high enough relative to the chosen one.

On the second step use a bounded multiple of $D$ to place the chosen output on a periodic point of the same stable phase above $Y$, possible by Section 1. This is an allowed index since $b\ge4$. All other sites in the set, except those already identified, are now above $Y+R$. Identified sites must have the same requested residue by doubling modulo $m$. Sites outside the set receive exactly the same two adjustments. In the construction those sites will be far below $Y$.

## 3. Scheduling the stops

Choose powers
$$
                Y_a=m_a P,\qquad m_a=b^{c+a},\quad 1\le a\le t,
                 \qquad M=\lceil5m_t/2\rceil .
$$
Take $c$ a sufficiently large fixed integer, for instance large enough that $m_1>100(10+\max a_i+(2t+1)\ell)$. Use elapsed time $n$ from the beginning at $N-l$, and put
$$
                              H(n)=P+n\mu .
$$
A site not yet assigned has position $H(n)+a_iP+o(P)$. An assigned site has position $H(n)-k_iP+o(P)$. We maintain these formulas between stops. Both are true at the start or after free travel by (3).

At stop $a$, suppose some sites are still unassigned. During free travel take the **first** input index $j\equiv-1\bmod b$ at which every unassigned site is at or above $Y_a$. Stop before making a release at that index. By (3) the least unassigned position is then $Y_a+O(p)$, and, writing $a_*=\min a_i$ over the unassigned sites,
$$
                          H(n)=Y_a-a_*P+o(P).
$$
For the $O(p)$ assertion use a still lower site at the preceding test, at most $b$ steps earlier, and the step size bound. The preceding stop leaves all sites far below $Y_a$ by the factor $b$ in successive powers. Existence also follows from (3), since free travel through $H(n)=Y_a+P+O(p)$ already puts every unassigned site above the test. The time budget is checked below.

Apply Section 2 to the unassigned sites. Those placed on the cycle have $a_i=a_*$, since they were within $O(p)$ of the least one and the list is fixed. Give these sites the same value
$$
                  k=2(t-a+1)\ell+[\kappa_i]_\ell ,
$$
where the bracket denotes least nonnegative residue. Every earlier assigned $k'$ satisfies $k'\ge k+1$ by construction. The earlier assigned sites are now at $Y_a-(k'+a_*)P+o(P)$, well below the power.

Leave the selected sites on their cycle, with no adjustments, for
$$
                          (k+a_*)P/\mu+O_b(1)
$$
steps, rounding to end at an input index $-1\bmod b$. Until then the earlier assigned sites stay below $Y_a-P/2$ by the upper estimate in (3), even allowing the two preparation steps. They also stay far above the preceding power by the choice of $m_1$ and the barrier. The remaining unassigned sites start above $Y_a+R$ and cannot return to its cycles. They stay below the next power by the same upper estimate and the spacing. None of these travelling sites can therefore repeat a value. This proves the full formula (3) for them during the wait. At the end $H(n)=Y_a+kP+o(P)$, whereas the chosen positions are $Y_a+O(1)$. Release these sites by one common bounded addition and mark them assigned. The two required formulas are restored, also after this release.

There are at most $t$ stops. They all fit before half the indices have been used: the last release has $H(n)\le (m_t+(2t+1)\ell)P+o(P)$, whereas by $j=\lfloor N/2\rfloor$ the comparison value of $H(n)$ is $(M+1)P/2+o(P)$. The same slack verifies the existence tests and the rounding of each wait. Once all sites are assigned, continue free travel until $j=\lfloor N/2\rfloor$. At this point all sites are above $Y_t+R$, even if fewer than $t$ stops were used. There are no further adjustments. By the upper estimate of (3), no site reaches $bY_t$ through the end since $MP+o(P)<bY_t$. Hence there are no cycles in this last part and (3) applies. Now $H(N-l)=MP+o(P)$, proving (2).

## 4. Reading the adjustments from one multiplier

Choose $B_0=b^{p+c_0}=C_0P$ with $C_0$ a fixed power of $b$ greater than $10M$, large enough to contain all positions in the proof strictly below $B_0$. For $1\le j\le N$ set $S_j=0$ on unused indices and require
$$
                 s(jZ)-v=-A B_0-s(jA)-A+S_j .                      \tag{4}
$$
This makes $r_j=j A B_0+y_j$ obey $r_{j-1}=F(r_j)+s(jZ)-v$, since $s(j A B_0+y_j)=s(jA)+s(y_j)$. The same identity holds on the preliminary indices whenever their low parts are in $[0,B_0)$, with extra terms added to the low updates as appropriate.

The following implementation gives
$$
 \begin{gathered}
       Z>0,\qquad \log_b Z=O_b(p),\qquad
                 v=A B_0+A+O_b(p),\\
                 Z\equiv-A,\qquad v\equiv2A\pmod D .               \tag{5}
 \end{gathered}
$$
One complementary slot of [WindowChange, (1)](WindowChange.md) gives $-s(jA)$ plus a constant multiple of $D$. The bounded adjustments are individually supported at indices $j>N/2$ not divisible by $b$ and thus use the single columns of [MultipleSums](MultipleSums.md). The larger ones, at indices $-1\bmod b$, are coprime to $b$ and use the single-coordinate formula of [SparseSteps, Section 4](SparseSteps.md), at digit cost $O_b(p+\log N)$ each. There are only boundedly many adjustments of either kind. Concatenate these slots with disjoint padding for all products up to $N$. Add $A B_0+A$ to the constant baseline to get $v$. Taking $j=1$ in (4) and reducing modulo $D$ gives the residue of $Z$. The residue of $v$ follows from $B_0\equiv1\bmod D$. This proves (5). $\square$

The [checks](verify_power_stops.py) use actual iterations of (1), including the residue of the selected periodic orbit, the carry separating the lowest group, and the sparse adjustments. The constants in the result are asymptotic at a fixed base. No order cutoff for a row theorem is used here.
