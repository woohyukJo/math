# Exact passages and near misses at the fastest upper speed

Let $b\ge3$, $D=b-1=2^\alpha m$, $m$ odd, $s=s_b$ and $F(x)=x+s(x)$. Use the unit-clock ordered upper threshold $a$ of [GrowthEquivalence](GrowthEquivalence.md) and its fastest speed $V=b^v$, $v\in\mathbb Z$. Take a phase set $\mathcal P$ as there, modulo $m$ or in the stable subgroup modulo $D$. Thus $2^{b^n}$ permutes $\mathcal P$ for all sufficiently large $n$. Use the **exact** rule
$$
 x(t+1)=F(x(t))+a-s(t),\qquad
 x(t)-t+a-1\equiv 2^t p,\quad p\in\mathcal P . \tag{1}
$$
The congruence throughout is in the chosen modulus. Stop on a negative output. No early exit or exact survival assumption is made.

## 1. A finite set that admits indefinite continuation

At scale $n$ write $B=b^n$, $L=b^{n+v}$, so $L=VB$. Allow a nonnegative starting height at most $n^{12}$ at **any** clock in $[0,B]$. Stop at the first hit of $L$ or at clock $B$, if no negative output occurs first. Retain the following records.
$$
\begin{array}{ll}
 (\tau,w):&\text{a first hit at }B-\tau\text{ with value }L+w,\quad \tau,w\ge0,\\
 [e]:&\text{no hit and }x(B)=L-1-e,\quad 0\le e\le n^5 .
\end{array} \tag{2}
$$
The tag $2^Bp$ equals $2^\tau(\tau+w+a-1)$ or $a-2-e$, respectively. In particular it is determined by the record. Let $\mathcal D_n$ be the set obtained, without multiplicities.

**Theorem.** For all sufficiently large $n$ the sets $\mathcal D_n$ are one fixed finite set $\mathcal D$, possibly empty. Every recorded path at such an $n$ extends by the exact rule to an infinite nonnegative path. At each later pair of aligned cuts $(j b^k,j b^{k+v})$, $k\ge n$, $1\le j\le b$, it has a record in $\mathcal D$ with respect to that cut. Here a hit means the first attainment of $j b^{k+v}$ by clock $j b^k$. Otherwise the record uses the value at $jB$. In particular, uniformly for these paths,
$$
                         x(t)=Vt+O_b((1+\log(2+t))^{2+o(1)})\qquad(t\ge B) . \tag{3}
$$
Constants may depend on the fixed comparison parameters. At $V=1$ with stable phases, if the records have no lead zero there is at most one record per tag. Here it suffices that the stabilized set omit lead zero.

This strengthens [CriticalPassages](CriticalPassages.md) for the exact rule. Including the near misses makes it possible to concatenate the passages. The proof first stabilizes the **number** of records. Inclusion of the lists with their growing deficit allowances is established only afterwards.

## 2. A regular cut before the last cell

Consider any path giving a record at scale $n+1$, so the spatial and clock targets are $bL$ and $bB$. Divide the clocks into $b$ intervals of length $B$. At the start of interval $i$, use the position pivot $iL$.

We recall precisely the estimates needed from [CriticalPassages, Section 1](CriticalPassages.md). On interval $i$ the excess above $iL$ is at most $L+O_b(n)$, and is strictly below $L$ through local clock $B/b$. Any nonnegative portion above $iL$ has entry $O_b(n)$ for $i\ge1$, by the previous end bound or the size of a crossing. An original start in this interval is below $iL$ for large $n$. The bounds apply until the path stops. They allow the initial polynomial $(n+1)^{12}$ by the last paragraph of that section.

For reference, the argument for the excess above the **next** pivot uses the exclusion at speed $bV$ to keep the gap at least $n^{20}$ by $B/b$. After removing the clock prefix $B/b$, the coefficient for that excess is at most $a$ since $s(i+1)-s(i)\le1$. The gap delays each crossing from below past the quadratic late bound at the critical coefficient for the $O_b(n)$ entry. This gives the $O_b(n)$ upper error.

Put $C=(b-1)B$, $U=(b-1)L$. In order to give the record at scale $n+1$, the path must have a record at the preceding cut $(C,U)$, with allowance $n^5$. Indeed it cannot reach $U$ before the interval starting at $(b-2)B$. If it reaches $U$ by $C$, use the last nonnegative portion above $(b-2)L$ up to the first hit, removing $(b-2)B,(b-2)L$. This gives a hit in $\mathcal D_n$ since both prefixes add exactly up to the last input. Here $b\ge3$ guarantees the entry estimate. A hit of $bL$ before clock $C$ is impossible.

Suppose instead that $U$ has not been attained. A start after $C$, or a gap $U-x(C)\ge n^4$, precludes the desired terminal record. Until crossing $U$ each gain is $O_b(n)$, so any crossing on the final interval is at local clock $\gg_b n^3$ and has excess $O_b(n)$. On every nonnegative portion above $U$ the ordered upper comparison at $a$ on this local clock applies by subadditivity. The late bound of [GrowthEquivalence, Section 1](GrowthEquivalence.md) then gives peak $O_b(n)$ above $U$. Even $bL-1-(n+1)^5$ cannot be attained there. This argument includes a start after $C$ because the starting height is below $U-n^4$.

Thus in the miss case $U-x(C)<n^4$. Removing the same two prefixes on the final nonnegative portion before $C$ gives a record $[e]\in\mathcal D_n$ with
$$
                              e<n^4 . \tag{4}
$$
Every translation used here preserves the phase condition since position and clock prefixes agree modulo $D$ and the clock shifts permute the allowed phases.

## 3. Counting before taking a limit

Write $u=t-C$, $z=x-U$. For an integer $k\ge1$ set
$$
 \sigma_k(y)=\begin{cases}
 s(y),&0\le y<b^k,\\
 Dk-1-s(-1-y),&-b^k\le y<0 .
 \end{cases}
$$
Since $C,U$ have orders $n,n+v$ respectively and equal leading digit sums, the rule between the two records is
$$
                  z'=z+\sigma_{n+v}(z)+a-\sigma_n(u). \tag{5}
$$
Start at $u=-\tau,z=w$ for a hit or $u=0,z=-1-e$ for a miss. Run to the first hit of $L$ or clock $B$. For the actual transitions the signed inputs stay in the displayed ranges. Indeed all leads and overshoots are bounded by CriticalPassages. The negative initial position is covered by (4). Before hitting $bL$ the complement $y=bL-1-x$ follows
$$
                     y'=F(y)-a-Dv-s(bB-1-t).
$$
It starts at $L+O_b(n^4)$ or less at the preceding record. The decreasing-clock estimate of [AnyStride, (2)](AnyStride.md) keeps it at most $L+o(L)$, in particular below $2L$. This validates the lower limit $z\ge-L$.

Every member of $\mathcal D_{n+1}$ therefore has a predecessor in $\mathcal D_n$. A predecessor fixes the time and state and hence determines at most one successor, by equality in (1). Thus
$$
                       |\mathcal D_{n+1}|\le|\mathcal D_n| . \tag{6}
$$
These finite cardinalities stabilize. For every sufficiently large $n$, **every** record in $\mathcal D_n$ must now be used as a predecessor in Section 2. In particular all its misses satisfy (4), with the smaller exponent.

Now remove $C,U$ on the last nonnegative portion above $U$ ending with the record at scale $n+1$. The entry bound is $O_b(n)$ whether this portion starts at $C$ or later. For a hit the portion gives exactly the original hit pair at scale $n$. For a miss its deficit satisfies $e<(n+1)^4\le n^5$ by applying (4) at the next scale and using stabilization. The same pair or miss therefore belongs to $\mathcal D_n$. This proves inclusion and hence equality by (6).

We have obtained a permutation $G_n$ of the fixed set $\mathcal D$ by applying (5) at every sufficiently large $n$. All its transfers have valid signed inputs and act on tags by multiplication by $2^B$. In the unit-speed case with stable phases and positive leads, [RecurringPassages, Section 3](../rivers/RecurringPassages.md) now applies verbatim. Its two collisions use only (5) with $v=0$ and the existence of these permutations for all large integer $n$. They prove the uniqueness assertion.

## 4. Continuing across higher carries

At an aligned cut $(jB,jL)$ with $j\ge1$ choose $k=n+\nu_b(j)$. Its two orders are $k,k+v$, and the two prefix digit sums are equal. The next interval of lengths $b^k,b^{k+v}$ uses $G_k$, which is defined on the arriving record. We use precisely the following increasing sequence of cuts. From $(B,L)$ continue through $(2B,2L),\ldots,(bB,bL)$ by applying $G_n$ at the first $b-1$ cuts. Then apply $G_{n+1}$ from $(bB,bL)$ up to the next multiple, and so on. In general at $(j b^k,j b^{k+v})$ with $1\le j\le b-1$ the two prefixes have identical weight $j$ and orders $k,k+v$. Formula (5) with index $k$ therefore holds until the next record, including the steps just **before** the current clock if the current record is early.

There is no choice of a new starting value here. A hit records its time and value, and the next transfer starts precisely there. A miss records the value at the deadline. Each transfer uses $z\ge-b^{k+v}$, so the actual state is nonnegative. It first reaches the next target or ends just below it. No preceding portion could have reached that target because earlier overshoots are bounded and distinct targets are separated by at least $L$. Moreover the same tag rule applies in every cell. The times tend to infinity, proving indefinite continuation. We use growing meshes at the larger carries. A fixed small mesh immediately after a very high carry need not have bounded overshoots.

For (3) work on one transfer at scale $k$. At local clock zero the state $z$ has magnitude $O_b(k)$ by boundedness of the preceding record and the digit costs on the bounded number of early steps. The same entry estimate holds at any crossing from below zero. For nonnegative portions before the next record, [LogarithmicError](LogarithmicError.md) applied on this translated cell gives $z\le Vu+O_b(k)$. The time and state prefixes agree in weight and the phase is allowed. The bounded early steps of the next transfer, which occur before its own clock zero, also have error $O_b(k+1)$ in absolute value about the line.

For the lower bound let $I_k=O_b(k)$ bound all absolute changes on the current transfer. Use the late threshold $U_0(H)$ of [GrowthEquivalence, (3)](GrowthEquivalence.md) and take
$$
       G=2I_k(1+U_0(I_k)),\qquad S=b^l,\quad 4G\le VS<4bG .
$$
Here $G=k^{2+o(1)}$ and $S\mid b^k$ for sufficiently large $k$. In a cell with local clock $[iS,(i+1)S)$, if $z<iVS-G$ at any input, then any subsequent crossing of $iVS$ in the cell has height at most $I_k$ and occurs past the late threshold on the cell clock. Nonnegative excesses above that pivot obey the ordered upper comparison at $a$, with the allowed phase. This uses the full position and clock pivots $(j b^{k+v}+iVS,j b^k+iS)$, whose digit sums are equal. The excess is therefore at most $O_b(I_k)$ on the rest of the cell. This restores the gap at the next cell, precluding even a bounded miss at the final cut. Consequently $z\ge Vu-O_b(G)$ everywhere on the transfer from local time zero. As $k=O_b(\log(2+t))$, this proves (3). $\square$

## 5. A dichotomy at the first aligned cut

For $2\le d\le b$ consider an exact path satisfying (1), from a height at most $n^{12}$ at any clock through $dB$. Suppose it is nonnegative up to the deadline $dB$. Then either
$$
 \begin{array}{ll}
 \text{(i)} & x(dB)\le L+O_b(n),\\
 \text{(ii)} & \text{the path has a record in }\mathcal D\text{ at }(dB,dL)
                 \text{ and }x(dB)=dL+O_b(n).
 \end{array} \tag{7}
$$
In (ii) it continues indefinitely as above. In fact if the first cut $(B,L)$ has a record, Section 4 applies. Otherwise the start is later than $B$ or the gap below $L$ at $B$ is greater than $n^5$. On $[B,bB)$ subtract $B$ from the clock. An excess above $L$ has upper coefficient $a$ since $s(B+u)=1+s(u)$ throughout and $s(L)=1$. Every crossing from below is late by the gap, as in Section 2. If the path starts in this interval the gap at entry suffices too. Thus (i) follows.

For sufficiently large $b$ let $a$ be the threshold of the whole stable cycle in [RaisedCoefficient](../rivers/RaisedCoefficient.md). Its fastest upper speed is at most one by [PhaseSpeed](PhaseSpeed.md). At speed one, (7) gives an alternative within $O_b(n)$ of the desired endpoint, with **no** early exit assumption. At smaller speed all heights from this polynomial floor by $d b^n$ are at most $d b^{n-1}+O_b(n^{12})$ by LogarithmicError.

In particular in Section 4 of RaisedCoefficient a first repetition at or after $qQ$, $q=3+\Delta$, gives an allowed entrance. If there is a later repetition, use the late conclusion there. Otherwise subtract $qQ$ from the clock. The last nonnegative portion from the reset or a sign change has polynomial initial height and coefficient $a$. Apply (7) at $B=Q$, $d=b-q$, or use the smaller-speed bound. This gives a final depth at most $Q+O_b(h^{12})$ or a depth $P-qQ+O_b(h)$. Both are covered by (5) there since $q<M$ with slack. Negative arrivals are already covered. The remaining open interval consequently shrinks to
$$
                            3Q<i<(3+\Delta)Q . \tag{8}
$$
For $\Delta=0$ this suffices. The argument does not force the large alternative of (7) for a path of arbitrary initial height comparable with $L$.

The [integer tests](verify_stable_records.py) check the signed transfers including changes of order, the predecessor count on finite samples, and the distinction between hits and near misses. They do not certify the asymptotic thresholds or an index of stabilization.
