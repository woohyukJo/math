# Summing the output widths across the coefficients

We give a hand argument for a period range in the generalized digital river conjecture. It uses the **finite** order estimates of [FiniteGrid](FiniteGrid.md) and [FiniteRepeated](FiniteRepeated.md). The key comparison in Section 2 can fail if the order is taken arbitrarily large at a fixed coefficient difference. A finite window where all the estimates apply at once is essential.

Write $D=b-1=2^\alpha m$ with $m$ odd and let $s=s_b$ be the ordinary digit sum. For a fixed nonnegative integer $e$, use the map $T_e(x)=x+s(x)+e$ on $x\ge0$, $x+e>0$. A label is the doubling cycle of $x+e\bmod m$. A meeting is equality after possibly different numbers of iterations. For one nonzero label $\mathcal R$ of length $\ell$, write $N_e(\mathcal R)$ for its number of meeting classes. Let $L_b$ be the number of labels and $N_b(e)$ the number of classes in the whole base.

**Theorem (hand proof candidate).** There are absolute constants $c>0,A>0$ such that for all sufficiently large integer bases and all external drifts,
$$
 \boxed{\quad
      \ell\le c\, b/\log b\quad\Longrightarrow\quad
                       N_e(\mathcal R)=1,\qquad
      N_e(\mathcal R)-1\le A\left(\frac{\ell\log b}{b}\right)^2 .
      \quad}                                                        \tag{1}
$$
In particular
$$
              L_b\le N_b(e)\le L_b+A(\log b)^2 .                     \tag{2}
$$
On a set of bases of natural density one, at **every** drift, meeting is equivalent to having the same label. The proof of this last conclusion uses the classical normal order of the Carmichael function. No hypothesis about the distribution of primitive roots is needed.

These assertions do not settle all bases. The remaining period range in large bases includes $\ell$ comparable with $b$. No absolute numerical starting base is specified.

## 1. A finite range of usable orders

Use the stable lift of $-\mathcal R$ and write $\mathcal P$ for this cycle modulo $D$. Keep the notation of [GridTransport](GridTransport.md) for $C,\beta=\Xi+\Lambda$, $K=\beta b/\log b$ and the output sets $\mathcal V_{n,L}$ of the unheld comparison
$$
 \begin{gathered}
    B=b^n,\quad V=B/b,\quad S_n(x)=s(x\bmod B)+\lfloor x/B\rfloor,\\
             y'=y+S_n(y)+C+L-s(t),\qquad M_{n,L}(z)=y(B)-2B
                       \quad(y(0)=z\in\mathcal D_{n,L}) .
 \end{gathered}
$$
Here $1.05K\le L\le1.47K$, the domain is the union of the negative input cells in FiniteGrid, and the initial phase is $p=z+C+L-1\bmod D$ in $\mathcal P$. Each phase occurs at every coefficient since the cells have length $V$. Denote by $R_L$ the eventual value of $|\mathcal V_{n,L}|$. Our principal estimate is
$$
                      R_{\lfloor1.43K\rfloor+2}\ll\ell/\beta^2 .    \tag{3}
$$

For each fixed positive integer $r$ use the margin $W_r$ of [ExactLiftMargins](../comparison/ExactLiftMargins.md):
$$
 W_0=0,\qquad W_i=W_{i-1}+b^{q_i},\qquad
         q_i=\frac{W_{i-1}+i+1+2[-i]_D}{D}.
$$
We need only the facts that $W_1=b^2$, $W_2=b^2+b^{b+3}$, $W_{i+1}> b^{W_i/b}$, and
$$
    0\le x\le W_r,\quad x\equiv r\bmod D
                \quad\Longrightarrow\quad x+s(x)\le W_r+r.        \tag{4}
$$

Take $\eta=1/200$ in FiniteRepeated. Its starting order, its additive constant $C_*$ and the cutoff of FiniteGrid are bounded by towers $E_j(b)$ with **fixed** $j$, $E_0(b)=b$, $E_{j+1}(b)=b^{E_j(b)}$. Therefore we can fix a single absolute $r$ so large that $X=\lfloor\sqrt{W_r}\rfloor$ dominates all three bounds by a factor tending to infinity. Indeed $W_2>b^2 E_1(b)$ and the recurrence gives $W_{i+1}>b^2 E_i(b)$ inductively for each fixed $i\ge2$. For all $X\le n\le 2X$,
$$
                        Dn<W_r<V .
$$
By (3) of FiniteRepeated there is an order in this interval with
$$
                            |\mathcal E_{n-2}|\ll\ell/\beta^2.       \tag{5}
$$
The at most $\ell$ excluded choices are $o(X)$, and the additive constant is $o(X)$. Fix this order simultaneously for all coefficients and phases. We have used no bound on the order of stabilization of the grid ranks.

## 2. An order comparison with a one-cell error

At fixed $n,L,p$, let $l_{L,p},u_{L,p}$ be the minimum and maximum of $M_{n,L}(z)$ over the inputs of phase $p$. Put $a=r+1$. For both indices in the band,
$$
                \boxed{\quad u_{L,p}\le l_{L+a,p}+2V .\quad}         \tag{6}
$$

Take any trajectory $U$ at $L$ and any trajectory $Y$ at $L+a$ of the same initial phase. At the common clock $V$ both positions lie between $V/2$ and $V$ by (1) of FiniteGrid. Translate the higher trajectory by one spatial cell, $Z=Y+V$. The signed digit $S_n$ is subadditive on integer sums: adding the two remainders either incurs no wrap or costs the digit of the carry into the quotient. Thus $S_n(Y+V)\le S_n(Y)+1$, and
$$
                      Z'\ge Z+S_n(Z)+C+L+r-s(t).
$$
The phase identity of the actual trajectories gives $U-Z\equiv r\bmod D$ at every clock, since $V\equiv1\bmod D$.

At $V$ the difference is nonpositive. If $0\le U-Z\le W_r$, subadditivity and (4) give
$$
                 U'-Z'\le U-Z+s(U-Z)-r\le W_r .
$$
If $U<Z$, their quotients on division by $B$ are ordered and $S_n(U)-S_n(Z)\le Dn$. Hence again $U'-Z'\le W_r$. This induction works through the final clock even when either local argument changes sign. It gives $U(B)\le Y(B)+V+W_r<Y(B)+2V$. Since the two choices were arbitrary this proves (6). The fixed extra coefficient unit in $a=r+1$ pays for the initial translation. The finite upper bound on $n$ handles a carry of any order in these $n$ digits.

## 3. From widths to counts

Use $\mathcal I=[1.44K,1.46K]\cap\mathbb Z$. For large bases $a=o(K)$, so $L+a$ remains in the band. By (1) of FiniteGrid all the values $l_{L,p}$ in use lie in $[-KV,0]$. For each $p$ sum (6), subtracting $l_{L,p}$:
$$
 \sum_{L\in\mathcal I}(u_{L,p}-l_{L,p})
      \le 2V|\mathcal I|+\sum_{L\in\mathcal I}(l_{L+a,p}-l_{L,p})
      \le 2V|\mathcal I|+aKV .                                     \tag{7}
$$
The second sum telescopes on the $a$ progressions, with at most $a$ pairs of endpoints. Thus for some $L\in\mathcal I$,
$$
                  \sum_{p\in\mathcal P}(u_{L,p}-l_{L,p})\ll\ell V.
$$

Use $\mathcal V_{n,L}$ as inputs at $L+1$. By (6) of FiniteGrid the corresponding phases are $\sigma^B p$, a permutation of the original phase set. Thus the sum of diameters in (3) there is exactly the sum just bounded. Applying (2) and (3) there, and then (5) above, gives
$$
 R_L\le|\mathcal V_{n+1,L}|
       \le |M_{n,L+1}(\mathcal V_{n,L})|
       \le 3\ell+\sum_p(u_{L,p}-l_{L,p})/V+|\mathcal E_{n-2}|
       \ll\ell/\beta^2 .
$$
This uses a **single** exceptional term, even for a long cycle. GridTransport, (1), makes the eventual ranks nondecreasing with $L$. Since $\lfloor1.43K\rfloor+2<L$ eventually, this proves (3).

## 4. Returning to the original river

Take $P=b^h$, $Q=P/b$ at arbitrarily large heights, now without the finite restriction on $n$ of Sections 1–3. In [AdjacentVisits](AdjacentVisits.md) process the blocks of coefficients $C+j$ decreasing from $j_0=\lfloor0.93K\rfloor$ to zero with all stable allowed entrances. Let $F_h$ count the distinct terminal offsets of paths avoiding the early table of the final block. By (6) of GridTransport with $N\asymp K$,
$$
                 F_h\ll
       \frac{\ell^2}{\beta^4 K\min(K,t_h)},\qquad
                    t_h=\ell/\gcd(\ell,1+DQ) .                    \tag{8}
$$
We can impose $t_h=\ell$ on an arithmetic progression by taking $Q$ equal to one modulo the largest factor of $\ell$ coprime to $b$ and zero modulo its complementary factor. The step $1+DQ$ is then a unit.

The finite list of terminal records at $C$ has strictly positive leads and is independent of height by [RankIntervals, Section 1](RankIntervals.md). Apply [PhaseBridge](PhaseBridge.md) at drift $e$ to this entire list, with heights in the prescribed progression. It gives unbounded choices of a multiple $Y$ of $P^2$ whose preceding block has local drift $P-Dh-C$, with all listed points meeting. The prefix immediately before that block boundary ends in maximal digits. Since $j_0+1<b$, the preceding blocks have the required coefficients, and the jump bound in the preceding block gives the required initial offset at $j_0$. Any fixed finite list of earlier starts enters with stable shifted phases, as in [RecordRuns, Section 2](RecordRuns.md). Thus at most one member of a pairwise disjoint list can have a listed visit. All remaining members give different offsets counted by $F_h$. We conclude
$$
                     N_e(\mathcal R)-1\ll
                \frac{\ell^2}{\beta^4 K\min(K,\ell)} .             \tag{9}
$$
The argument works for every finite list even if its size is not bounded in advance. The implicit constant is absolute.

Since $K=\beta b/\log b$ and $\beta\gg(\log b)^{-2}$, for $\ell<b^{3/4}$ the right side is $O(b^{-1/4}(\log b)^{11})=o(1)$. For $\ell\ge b^{3/4}$ we have $\beta\gg1$ by [GroupSpeed](../comparison/GroupSpeed.md), $\Xi\ge1-U$ and $\Lambda\ge-1/8$ in [BroadRows](BroadRows.md). Thus for $\ell\le K$ the bound is at most an absolute multiple of $\ell\log b/b$. Integrality gives one class for all $\ell\le c b/\log b$ with a sufficiently small absolute $c$. For $\ell>K$ the bound in (1) follows directly. On the remaining interval $c b/\log b<\ell\le K$ the linear bound is at most a constant times its square. This proves (1).

The zero label has one class by [AlignedZero](../../../zero_cycle/notes/AlignedZero.md). The lengths of all cycles sum to $m$, so $\sum\ell^2\le m^2\le b^2$. Summation proves (2).

## 5. Almost all bases

The maximal length is $\operatorname{ord}_m(2)$ for $m>1$ by [LabelCounts, (1)](LabelCounts.md). It divides the exponent $\lambda(m)$ of the units, which divides $\lambda(b-1)$ by the Chinese remainder theorem. The [Erdős–Pomerance–Schmutz normal-order theorem, Theorem 2](https://math.dartmouth.edu/~carlp/PDF/lambda.pdf#page=2) gives
$$
                  \log(n/\lambda(n))
            \sim(\log\log n)(\log\log\log n)
$$
on a set of integers of natural density one. In particular $\lambda(b-1)\le b/(\log b)^2$ for a set of bases of density one. On this set every label has length below the threshold of (1) for all sufficiently large bases. The case $m=1$ has only the zero label. The criterion follows simultaneously for every $e$ since distinct labels cannot meet and (1) is uniform in the drift.

The [checks](verify_coefficient_sweep.py) test the signed comparison, the phase shifts, the sum on arithmetic progressions and the cycle counts. These do not replace the hand estimates or supply a formal verification.
