# One phase suffices to exclude a unit line

**Status.** Hand proof candidate with an integer test at a single initial order. This extends the induction in [MissedCell](MissedCell.md) to a rotation orbit. The phase obstructing passage changes with the order. This allows one initial phase to exclude a unit line on the whole orbit.

Fix $43\le b\le127$, $D=b-1$, $s=s_b$ and $F(x)=x+s(x)$. Let $d_i$ be the representatives on the negative stable lift of a nonzero doubling cycle, in doubling order, with indices modulo its period $\ell$. Use nonnegative portions of
$$
       x(t+1)=F(x(t))+A-s(t),\qquad
       x(t)-t+A-1\equiv d_{p+t}\pmod D .                            \tag{1}
$$
Here $p$ denotes the phase index at clock zero even for a later entry. Assume $-b/4\le A\le1$. Put
$$
        B=b^2,\quad Q=b^3,\quad M=b^4,\quad J=b^6,\quad
                        H=16D,\quad V=17D.
$$
The largest divisor $G$ of $\ell$ supported on primes dividing $b$ equals $\gcd(\ell,M)$ in the application. Fix a group of indices modulo $G$.

## 1. Propagation

Use the following three hypotheses.

1. The upper comparison at $A-1$ on $M$ inputs, from the ceiling $V$ with restarts at $H$, has peak below $M+D$ and returns to at most $H$ on every phase in the group. It uses the progression maximum on explicitly tested inputs. Section 2 describes how short cells can be skipped.
2. There is a potential of [OrderedCharge](../comparison/OrderedCharge.md) with parameters $p_0,m_0$, $1\le m_0\le5$. With $r=1-1/b$, $L=\sum_{i=0}^D r^i$ and $E=(m_0+3)/b+4(m_0+4)/b^2$, require
$$
                    L^{-2}+r^{p_0-A}(1+r/L)<1-E .                  \tag{2}
$$
3. On **one** phase $p_7$ in the group, from every entry height up to $H$ at every clock in $[0,b^7]$, the exact comparison at $A$ has peak strictly below $b^7/2$ through clock $b^7$.

**Lemma.** The finite-peak threshold on this group is at least $A$. A strictly supported first coefficient for a line of slope one cannot be $A$.

First, every coefficient below $A$ admits the weak return to $V$ and peak bound $M+2D$ on an aligned $M$-cell. Indeed for a cost decrease $0\le\eta<D$ from $A-1$ subtract $\eta$ from the position and use $s(y+\eta)\le s(y)+\eta$ on nonnegative translated portions. A new translated height after a negative input in these coordinates is at most $A-3$, by $s(x)\le x$ below $\eta$. The progression is correct after translation. For $\eta\ge D$ the ceiling $V$ is invariant since $F(x)\le V+D$ on $[0,V]$. This follows by separating the last row beginning at $16b$ from all smaller inputs.

It follows that at every coefficient below $A$, from any starting clock and entry height at most $X$, the peak is bounded by $2b^{m(X)}$ where
$$
 m(X)=
 \begin{cases}
    6 & X\le b^6/4,\\
    \max(16,1+\lceil\log_b(2X)\rceil) & X>b^6/4 .
 \end{cases}                                                       \tag{3}
$$
Use the induction in [ShortCarry, Section 1](ShortCarry.md). Before the first $M$ inputs the pivot $b^6$ cannot be reached from $X\le b^6/4$, since $b^6/4+6DM<b^6$. On any later excess the nonzero clock prefix pays for the spatial digit of the pivot. The fresh height is at most $6D$ and the weak return gives peak below $M+2D$ on this excess. This starts that induction. All larger time prefixes removed there are multiples of $M$, so the group is preserved. In particular (3) is linear in $1+X$ at fixed $b$.

Put $H_n=\max(H,nD)$ and define indices by
$$
                          p_{n+1}=p_n-b^n\pmod\ell .                \tag{4}
$$
They all lie in the chosen group. For $n\ge7$ put $P=b^n$. We prove that from any entry up to $H_n$ in $[0,P]$ on phase $p_n$, (1) misses $P$ by clock $P$ and has $x(P)\le P/2$ if present. The base case is hypothesis 3.

For the step use an entry up to $H_{n+1}$ in $[0,bP]$ on phase $p_{n+1}$. Put $R=P/b$ and $S=P/b^2$. A hit of $P$ by clock $R+S$ is impossible. The initial row plus the shift of the ordered potential is at most $H_{n+1}/b+m_0\le b^{n-3}$, giving potential at most $L^{n-3}$. At a hit it exceeds $(1-E)L^{n-1}$ by (4) of OrderedCharge. Through these inputs the sum of clock weights is at most $L^{n-1}+rL^{n-2}$. Thus its step estimate (5) and (2) exclude the hit.

For both ensuing excess estimates use the cell length
$$
             T=M\quad(7\le n\le15),\qquad
             T=b^{2m(nD)+1}\quad(n\ge16).
$$
We have $T\mid S$ and $(n+1)DT<P/2$. Check at seven in the first range and at 16 for $nD\le b^6/4$ in the second, with $T=b^{13}$. Once $nD>b^6/4$ we have $n>50$ and can use $T\le\max(b^{33},4b^5(nD)^2)$. This last majorant suffices already at 50, and its ratio to $P/(n+1)$ decreases thereafter.

Suppose that above a fixed pivot each fresh crossing enters up to $nD$ and that the coefficient after removing the prefixes on each $T$-cell is at most $A-1$. For $n\le15$ the excess stays below $M+2D<P$ and returns to at most $V$ at each complete boundary. On a final cell with coefficient at most $-2D$ it returns to at most $H$, since $F(x)\le V+D$ up to $V$. For $n\ge16$ the peak in each cell is at most $2b^{m(nD)}<P$ by (3). Write $u=m(nD)$. On the last $2b^u$ inputs the clock digit sum is at least $(u+1)D-1$ against a digit sum at most $uD+1$ in the excess. An inherited excess decreases by at least one per step and any fresh crossing leaves height at most $H_n$ at the end. This allows any number of re-entries. Stop at a proposed first excess of size $P$ so that all prefix removals are valid.

Up to clock $P$, any crossing of $P$ occurs after $R+S$. Every subsequent input before $P$ has clock prefix in units of $T$ of digit sum at least two. The spatial digit contributes one. The preceding estimate excludes a hit of $2P$ and gives $x(P)\le P+H_n$ when present. For $n\le15$ the final time prefix has digit sum $(n-4)D$, so the required stronger decrease on the last cell holds.

On $[P,2P]$ subtract $P$ in both time and position on each nonnegative excess above $P$. Until an attainment of $2P$ the coefficient is $A$. The new phase index at clock zero is $p_{n+1}+P=p_n$. Every fresh crossing from below has excess at most $nD$, and the inherited height is at most $H_n$. The induction hypothesis excludes that attainment and gives $x(2P)\le3P/2$ whenever present. The identity of phase indices here is the purpose of (4).

Any crossing of $2P$ must now take at least $T$ steps, since an input below $2P$ gains at most $(n+1)D$. An original entry later than $2P$ needs at least the same delay. From $2P+T$ to $bP-1$ every time prefix in units of $T$ has digit sum at least three. The pivot contributes two, and every fresh excess is at most $nD$, using $s(x)\le1+nD$ below $2P$. The same estimate bounds the path below $3P<bP/2$. This proves the induction.

Some fixed phase occurs infinitely often in (4). Since $H_n\to\infty$, no fixed trajectory of that normalized phase can satisfy $x(t)/t\to1$. At a strictly supported first unit line [SupportedRecords, Section 1](../comparison/SupportedRecords.md) gives such a trajectory for **every** phase of its orbit. This proves the lemma. $\square$

## 2. The initial order

Use the short-cell test of [SuffixEntrance, Section 3](SuffixEntrance.md) with the present $H,V$. Fix $a_0\le A-1$ with $A-a_0<b$. The short upper test of length $B$ at $a_0$ must return from $V$ to at most $H$ on every phase. Check also the final short cells at $A-1-2D$ and $A-2D$. The short test extends to smaller coefficients by the translation in Section 1, with peak below $M+D$ and weak return to $V$. The four-digit comparison at $A-1$ is required on every phase in the group, giving hypothesis 1.

At $A$ put $t_0=(A-a_0)B$. From $t_0$ to $Q$ every $B$-cell has coefficient at most $a_0$ after removing its prefix. Hence the weak return holds through $Q$ from an entry up to $V$ at $t_0$ or any subsequent new entry up to $H$. On $[Q,M]$ require the upper comparison on phase $p_7$ from $V$ at $Q$ with restarts up to $H$, again using the short-cell skips. It must return to at most $H$. For later inputs the high clock prefix in units of $M$ reduces the coefficient to at most $A-1$. Thus all the specified later entries have peak below $M+2D$ through $b^7$.

For $0\le t<t_0$ include all admissible new entries up to $H$, with the larger allowance $V$ at zero. Apply the exact step, discard negative outputs, merge duplicates and require all retained values below $M$. At $t_0$ discard values up to $V$ and continue the others exactly through $Q$, stopping on any drop to $H$ or lower. Require continuing values below $M$. At $Q$ again discard values up to $V$. Every discarded nonnegative value is covered by the preceding paragraph.

For each survivor either of the following suffices.

* The trajectory returns to at most $H$ by clock $b^5$, staying below $2b^5$ before that return. Its continuation has the later-entry bound.
* For some integer $1\le j\le8$ we have $x(jJ+Q)\le jJ+H$, with earlier values below $9J$. Require the same upper comparison on $[Q,M]$ at phase $p_7+jJ$.

For the latter test use the pivot $jJ$. Any fresh crossing from below supplies excess at most $6D+A-2$, since the digit sum below the pivot is at most $6D+j-1$ and the time digit sum is at least $j$. Up to $jJ+M$ remove $jJ$ in both coordinates and apply the indicated upper comparison. Thereafter, through input $b^7-1$, the prefix in units of $M$ has digit sum at least $j+1$. The leading digit has either increased or is still $j$ with a positive lower prefix digit. Thus hypothesis 1 and its weak return bound the excess on all remaining cells below $M+2D<J$. This justifies the spatial translation by first crossing. In either test the whole trajectory is below $9J<b^7/2$, which proves hypothesis 3.

## 3. Reusing exact intervals

The calculation is in [single_phase.c](single_phase.c) and [floor_cells.h](floor_cells.h). For a cell starting at clock $jB$ and height $pB+v$, $0\le v<B$, subtract $pB$ from the position. At local clock $u$ and relative position $y=hB+z$, $0\le z<B$, the update adds
$$
             s(z)-s(u)+A+s(p)-s(j)+s(p+h)-s(p).
$$
The cell is therefore reusable at another pair of prefixes with the same initial $v$ and the same $A+s(p)-s(j)$ if the last difference agrees on the entire interval of visited values of $h$. It agrees automatically when neither translated interval crosses a multiple of $b$ in the prefix. Otherwise test every difference. The minimum and maximum positions after translation must remain strictly above $H$ and below $2b^5$. Induction on the individual inputs proves the reuse. If this search fails, one may restart the second test from the original survivor at $Q$.

For the second test put $t=qQ+u$, $y=x-qQ$. On $-Q\le y<2Q$ the increment of $y$ is $A-s(u)$ plus
$$
    \begin{cases}
     (3+\nu_b(q))D-1-s(-1-y),&y<0,\\
     s(y),&0\le y<Q,\\
     1-\nu_b(q+1)D+s(y-Q),&Q\le y<2Q .
    \end{cases}                                                    \tag{5}
$$
Here $\nu_b(q)$ counts trailing zero digits. This follows by adding or borrowing one at the high prefix. The result of the $Q$ steps depends only on the relative starting height and the two orders in (5). Check the range on every input. Before moving to the next cell subtract $Q$ from the result. At $q=jQ$ the endpoint before this subtraction is precisely $x(jJ+Q)-jJ$. All heights in this calculation are below $9J$ since $q\le8Q$ and the final step has size at most $8b$.

The program compares the entire key, including the test index, before reusing a result. A search cutoff or an unsuccessful comparison cannot certify a loss. Global positions use signed 64-bit integers, with $9b^6<2^{46}$. The variation in a cell of length $B$ is at most $6bB<2^{24}$. In (5) the magnitudes of local coordinates are at most $2Q+8b<2^{23}$.

## 4. Application to the entrance theorem

Put $C=A+1$. Suppose the common early condition holds at $C$ and every group has a floor at least $A$. For a verified lower bound $g$ on all speed-$b$ coefficients require
$$
             L_z z^{g-C}\le1,\qquad z^{-3}+z^b<1+z^3,\qquad
                     L_z=\sum_{i=0}^D z^i,\quad 0<z<1 .
$$
The difference between $C$ and the smallest finite-peak threshold is at most one. By [UnitWeights, Sections 1–2](../comparison/UnitWeights.md) there is a strictly supported first unit line on each group. On every group passing the loss test the lemma forces its coefficient to be $C$. The terminal alternative in Section 4 of UnitWeights gives width three and the high outcome in [EntranceChain, Section 4](EntranceChain.md). Thus the group can be marked even if slower unbounded growth at $A$ remains undecided.

The [combined calculation](verify_generated_cycles.py) derives the phases, potential parameters and group choices from the radix. Each use of hypothesis 3 concerns one initial phase, irrespective of the size of the group.
