# A decimal exit theorem in the cycle of 3 and 6

All digit sums in this note are decimal. Write $F(x)=x+s(x)$, and consider the local recursion
$$
 w_{i+1}=F(w_i)-s(i),\qquad w_i-i-1\equiv 6(-1)^i \pmod 9. \tag{1}
$$
The congruence is preserved. Call $w_i\ge i+1$ a checkpoint.

**Exit theorem.** Let $E=d\,10^n$, $1\le d\le9$, $n\ge0$. Start (1) at $0\le i_0\le2$, $i_0+1\le w_{i_0}<E$. It reaches $w_i\ge E$ at or before clock $E$, with no intervening negative value.

The initial clock matters. At $i=7$, $w_i=11$, for example, the next three values are $6,4,-1$. The proof will exclude that history at every scale at which it is dangerous. The assertion concerns one of the two phases of a local recursion. It does not yet identify the two decimal river representatives. See [the one-digit argument](../../all_bases/notes/comparison/Returns.md) for the small carry and for the reflection identity in other bases.

## 1. Reverse estimates from short words

During a long carry a useful comparison runs on a decreasing clock $j$. We give the estimates in some detail because retaining the residue is essential at small scales. All congruences below are modulo 9.

For $B\ge16$ let $A_c(B)$ be the supremum of the nonnegative outputs of finite descending runs. A run starts by an injection at any $j\ge0$, and can stop after any update, including the update at $j=0$. Write $x$ for the input and $x'$ for the output. We require
$$
 x\equiv j-1-3(-1)^j-c,\qquad
 x'\le \max(B,F(x))+c-s(j). \tag{2}
$$
The output has the prescribed residue for $j-1$. An injection uses only the term $B$ and the output congruence. Negative outputs are discarded. The bound is monotone in $B$.

Two simple translations will be used repeatedly.

* For $c'\le c$ write $c'=c-\delta-9a$ with $0\le\delta\le8$. Subtract $\delta$ from each state. While the result is nonnegative the desired upper update follows from $F(y+\delta)\le F(y)+2\delta$. A crossing from below $\delta$ counts as an injection since $F(x)\le 2\delta\le B$ there. The residues translate correctly. Consequently $A_{c'}(B)\le A_c(B)+8$. The same comparison holds in a single word with a prescribed starting ceiling, adding only $\delta$ to the new comparison's bound.
* For a pivot $P>0$ put $G(P-1)=\max_{0\le x<P}F(x)$. If $\max(B,G(P-1))\le P+s(P)+B'$ with $B'\ge16$, then
  $$
    A_c(B)\le P+A_{c+s(P)}(B'). \tag{3}
  $$
  Indeed an excess $x-P\ge0$ has the translated phase and $F(P+y)\le P+s(P)+F(y)$. Any first crossing, including a fresh injection, obeys the new injection bound.

### The basic ten steps

We prove
$$
 A_0(16)\le28,\qquad A_1(16)\le72,\qquad
 A_2(16)\le143,\qquad A_3(16)\le4043. \tag{4}
$$
Write $j=10q+t$, $9\ge t\ge0$ and $\lambda=s(q)-c$. The local coefficient is $-\lambda$ and the input residue is $t-1-3(-1)^t+\lambda$. This is a list of short upper trajectories. Each row starts with ceiling $V$ before $t=9$ and permits injection at any clock.

| $V$ | $\lambda$ | Output ceilings for $t=9,8,\ldots,0$ |
|---:|---:|---|
|28|0|13, 9, 11, 7, 9, 14, 16, 21, 23, 28|
|28|1|14, 10, 3, 8, 10, 6, 8, 13, 15, 20|
|28|$-1$|30, 26, 28, 33, 35, 40, 42, 47, 58, 72|
|72|$-2$|74, 79, 90, 95, 106, 111, 113, 118, 129, 143|
|72|7|65, 61, 54, 50, 43, 39, 41, 37, 39, 44|
|44|6|37, 33, 26, 22, 15, 11, 4, 0, 2, 7|
|143|15|127, 114, 98, 94, 87, 83, 76, 72, 65, 61|
|61|14|45, 32, 16, 3, $-4$, $-8$, $-6$, $-1$, 1, $-3$|

Here is a hand rule for the table. From the largest allowed input $v$ take $\max(16,F(v))-\lambda-t$ and round down to the output residue. Use 16 alone if there is no nonnegative input, even when an earlier ceiling was negative. For example, in the first row the initial input is at most 20, giving $22-9=13$. At $t=6$ the input is at most 11, giving $16-6=10$, rounded down to 7. The rule is valid because $F$ is nondecreasing on each residue below 1000. Adding 9 produces at most two carries within that range. Each carry subtracts 9 from the formal increment 18.

For $\lambda\ge1$, subtracting the representative $\delta$ of $\lambda-1$ as above gives a peak of at most $20+8$ for an initial input at most 28. Thus every ordinary block with $\lambda\ge0$ preserves 28. Increasing a listed $\lambda$ by any multiple of 9 only decreases the upper trajectory.

For $c=0$ every block is ordinary. For $c=1$ only $q=0$ is exceptional. For $c=2$ a nonfinal exception has $s(q)=1$ and gives at most 72. If $q=10^a$ with $a\ge1$, then $q-1,q-2$ have costs $7,6$ increased by $9(a-1)$, returning to 28. If $q=1$ only $q=0$ follows, giving the bound 143.

For $c=3$ treat $q\ge10$ first. A block of weight $s(q)=2$ gives at most 72. If $10\mid q$, the two following costs are again $7,6$ increased by a common nonnegative multiple of 9. Otherwise $q-1$ has weight 1. A block of weight 1 has input at most 72 and gives at most 143. For $q=10^a$, $a\ge2$, the following two costs are $15,14$ increased by $9(a-2)$. They return to 28. These cases also cover a run beginning inside any of the blocks, by the injection allowance. At $q=10$ the output is therefore at most 143. Over the final 100 updates the gain per step while below 10000 is at most $36+3$, including injections from 16. The bound $143+3900=4043$ is self-consistent. This proves (4).

### Extension to arbitrarily long words

For $P=100$ we have $G(99)=117$. Hence (3) gives $A_2(117)\le4143$. We also need
$$
 A_2(9(p+1))+8\le10^p \qquad(p\ge13). \tag{5}
$$
Here is a coefficient estimate for the phase in (2). Assume $B\ge16$, $B\le10^\ell$ and $A_2(B)+8\le10^\ell$, with $\ell\ge4$. Put $n=\lceil3\ell/2\rceil+1$. Then
$$
 A_3(B)\le10^\ell+(18n+3)10^n <10^{2n}. \tag{6}
$$

Partition into descending blocks of length $10^n$. An incomplete initial block starts by injection. Each nonfinal block has effective coefficient at most 2, and the local phase is correct since the block length is even and the translated digit sum agrees with its argument modulo 9. For an entering value at most $10^\ell$, the first $u\le10^\ell$ consecutive updates without using the injection term give total gain at most
$$
 (9\ell+3-9n)u+\sum_{j=0}^{u-1}s(j)\le(13.5\ell+3-9n)u\le-u .
$$
In a prefix starting at zero each digit has mean at most $9/2$ by its successive full periods and increasing last part. The estimate prevents a first violation of the input ceiling. At $u=10^\ell$ the output is negative or zero. In the latter case the next output can use the injection term. Thus nonfinal blocks preserve $10^\ell$ by the first translation and the bound on $A_2(B)$. For the last block use the gain bound $18n+3$ below $10^{2n}$, with the initial ceiling also covering $B$. This proves (6).

We claim $A_2(10^r)+8\le10^{6r}$ for $r\ge2$. The base $r=2$ is established. At $r\ge3$ use the pivot $10^r$ to bound $A_2(10^r)$ by $10^r+A_3(9r)$. For $3\le r\le13$ use (6) with $\ell=4$, $n=7$ to get $A_3(9r)<10^{10}$. In particular the stronger bound $A_2(1000)+8<10^{11}$ holds. For $r\ge14$, put $v=\lceil\log_{10}(9r)\rceil<r$ and take $\ell=6v$ by induction. Now $2n=18v+2\le6r-1$, using $v\le2+\log_{10}r$ and checking the increasing margin from $r=14$. This proves the claim. For $13\le p\le17$ use the stronger bound at 1000. For $p\ge18$, $6\lceil\log_{10}(9(p+1))\rceil\le p$ directly through $p=20$, then by $6(2+\log_{10}(p+1))\le p$ for $p\ge21$. This proves (5).

### Bounds used at a boundary of order $k$

Set $H=9k$. The consequence needed below is
$$
 1+A_0(H-2)\le
 \begin{cases}
 29 & k=2,\\
 83 & k=3,\\
 173& 4\le k\le13,\\
 344& 14\le k\le22,\\
 1154&23\le k\le111,\\
 8H& k\ge112.
 \end{cases} \tag{7}
$$
For the first five rows use (4), then (3) and (4) at pivots $10,100,200,1010$, respectively, always with $B'=16$. The maxima strictly below these pivots are $18,117,218,1026$. For the last pivot use $F(999)=1026$ and $F(1009)=1019$.

If $k\ge112$ put $p=\lfloor\log_{10}H\rfloor\ge3$, $Q=10^p$. Take $P=2Q$ when $H\le2Q$, and $P=10Q$ otherwise. The digit bound below $P$ permits $B'=9(p+1)$ in (3). The excess is bounded by $A_2(B')+8$, which is at most 4151 when $p\le12$ and at most $Q$ otherwise. Both give $1+A_0(H-2)\le8H$. In every case the right side of (7) is strictly below $10^k$.

## 2. Giving a long carry priority

At a checkpoint let $k$ be the highest differing position in $i,w_i$, units at position zero. If $k\ge1$, put $M=10^k$ and let $C$ be the next multiple of $M$ after $i$. Thus
$$
 i=C-u,\qquad w_i=C+z,\qquad
 1\le u\le M,\quad z\ge0,\quad C+M\le E .
$$
The last inequality uses $i<w_i<E$ and the single nonzero digit of $E$. The common higher prefix implies $s(w_i)=s(C)+s(z)$, even if $z\ge M$. Also $\nu_{10}(C)=k$.

**Priority rule.** If $k\ge2$, $u\le9k+10$, and $w_{i+1}<C$, follow the orbit until a checkpoint at or after $C$, ignoring earlier checkpoints during this passage. We claim there is one by $C+11$. At checkpoints outside this rule take the usual next step or the one-digit return of Section 3.

Put $r=C-w$. In the first update and thereafter at clock $C-u$ before the boundary, set $j=u-1$. The formulas are
$$
 r'=
 \begin{cases}
 9k-1-F(-r)-s(j),&r\le0,\\
 F(r-1)+1-s(j),&r>0.
 \end{cases} \tag{8}
$$
When $r>0$ the variable $x=r-1$ has $x\equiv j-1-3(-1)^j$ and satisfies (2) with $c=0$. A fresh crossing from $r\le0$ injects at most $9k-2-s(j)$. Thus (7) bounds all positive $r$ and keeps them strictly below $M$.

For completeness, after the first step the states with $w=C+z\ge C$ before the boundary satisfy $z\le s(j)$. Indeed a step from $r>0$ has output displacement at most $s(j)-1\le s(j-1)$ when $j\ge1$. The same holds from above if $F(z)\le9k-2$. For $k\ge3$ use $j\le9k+9$, $s(j)\le9+\lfloor(9k+9)/10\rfloor$, and $F(z)\le2s(j)$. At $k=2$, $j\le27$ and $s(j)\le10$. The only possible violation is $z=9$, excluded because $z\equiv-j+3(-1)^j$ whereas $s(j)=9$ or 10 would give $j\equiv0$ or 1. This completes the induction justifying both local formulas up to $C$.

At clock $C+j$, now with $j\ge0$, the formulas become
$$
 r'=
 \begin{cases}
 r-s(-r)+s(j),&r\le0,\\
 F(r-1)+2-9k+s(j),&r>0.
 \end{cases} \tag{9}
$$
At $j=0$ we have $r\equiv2$. Until the first nonpositive value, upper trajectories at $k=2,3,4$ from (7) are
$$
\begin{aligned}
 &29,\ 22,\ 9,\ 2,\ -11,\\
 &83,\ 67,\ 54,\ 38,\ 25,\ 9,\ -4,\\
 &173,\ 148,\ 126,\ 101,\ 70,\ 54,\ 32,\ 7,\ -15 .
\end{aligned}
$$
The third also bounds $5\le k\le13$. This uses monotonicity of $F$ on the allowed residue below 1000. For $14\le k\le22$ use $s(r-1)\le27$, and for $23\le k\le111$ use $s(r-1)\le36$. In each case ten positive-input steps would decrease $r$ by more than its starting bound in (7). For $k\ge112$ put $p=\lfloor\log_{10}(9k)\rfloor$. Then $s(r-1)\le9(p+2)$, and
$$
 10(9k-9(p+2)-10)>8\cdot9k.
$$
This proves first passage to $r\le0$ by $j=10$ in every case.

There may still be a lag. The congruence is $r+j+1\equiv3(-1)^j$. If $-j\le r\le0$ at $j\le10$, the possibilities are
$$
 (j,r)=(2,0),(4,-2),(5,0),(6,-4),(7,-2),(8,-6),(9,-4),(10,-8).
$$
The first pair goes to $(3,2)$ and then a checkpoint. The other pairs, up to the first positive $r$, lie on the following chains:
$$
\begin{aligned}
 (4,-2)&\to(5,0)\to(6,5),\\
 (6,-4)&\to(7,-2)\to(8,3),\\
 (8,-6)&\to(9,-4)\to(10,1),\\
 (10,-8)&\to(11,-15).
\end{aligned}
$$
At $k=2$ the three positive tails go respectively to $(7,-2),(9,-4),(11,-15)$. At $k\ge3$ each gives a checkpoint immediately. All these displacements are strictly inside the two neighboring blocks up to recovery, as are the first negative outputs of (9) since they are at least $2-9k$. This proves the priority rule.

## 3. Ruling out the exceptional one-digit history

We advance from checkpoint to checkpoint, stopping if $w\ge E$. For $k=0$ the gap $w-i-1$ doubles exactly. For $k\ge2$ outside the priority rule a checkpoint is preserved. Indeed if $w'\ge C$ the new gap is at least $-1$ and the residue forces it to be positive. Otherwise $u>9k+10$ and (8) gives $w'\ge C-9k+1>i+11$.

For $k=1$ use [Section 2 of the one-digit note](../../all_bases/notes/comparison/Returns.md). The loss with $u=1$ recovers at $C+1$. For $u=3$ and $C=100a+10$ with $a\ge1$ there is also recovery by $C+1$. During these short returns the lag $t-w_t$ never exceeds 11. The only remaining loss would have
$$
 i=C-3,\qquad w_i=C+1,\qquad
 C=10\quad\text{or}\quad C=100a+10l,\quad 2\le l\le9.
$$

Suppose this is the first such loss at an inspected checkpoint. The path includes clock $C-8$ since $i_0\le2$. Write $L=100\lfloor C/100\rfloor$. No earlier priority passage can include any of the clocks $C-8,\ldots,C-4$ as an uninspected input. Indeed its boundary, a multiple of 100, must precede $C-3$, hence be at most $L$. For $C\ge L+20$ it ended by $L+11<C-8$. For $C=10$ there is no such positive boundary. The same conclusion applies to any earlier priority passage ending exactly at the putative loss.

At these five clocks the states are at least $L$, since the lag is at most 11 for the remaining steps, or simply by nonnegativity when $C=10$. They cannot all be in $[L,L+100)$ by the predecessor table in the one-digit note. Take the **last** input $w_t\ge L+100$ in these five clocks. It is a checkpoint and cannot be an uninspected input in a short one-digit return, whose interior states all lag. Its highest differing digit has position $k\ge2$, with boundary $C'\ge L+100$. The next state is below $C'$ and, going backwards from the supposed loss through the table, satisfies $w_{t+1}\le t+8$. This contradicts the preceding alternative for a nonpriority step. A priority step here would finish at or after $C'>C-3$ and thus skip the alleged inspected loss. Both possibilities are excluded.

Every step of this construction now advances to a later checkpoint or an upper exit. During a recovery the clock remains below $E$ since $C+11<C+10^k$ for $k\ge2$ and $C+1<C+10$ for the short cases. A final ordinary step is allowed to reach clock $E$. Nonnegativity was preserved throughout. This proves the exit theorem. $\square$
