# Attainment of the fastest limiting speed by one exact path

Fix a base $b\ge3$, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$, and one nonzero stable doubling cycle modulo $D$. Let $\mathcal P$ be one minimal rotation orbit on that cycle, meaning an orbit of multiplication by $2^{b^n}$ for all sufficiently large $n$. Use integer clocks increasing by one and the exact comparison
$$
          x(t+1)=F(x(t))+a-s(t),\qquad
             x(t)-t+a-1\equiv 2^t p\pmod D,\qquad p\in\mathcal P .    \tag{1}
$$
Nonnegative portions can start at arbitrary clocks. Stop on a negative output.

Write $a_*$ for the first integer coefficient admitting nonzero growth from zero in the scaling sense of [CriticalSpeed](CriticalSpeed.md), for this **exact** rule on $\mathcal P$. Thus for some fixed $A,\eta>0$, on an unbounded sequence of powers $B=b^n$, some entries of size $o(B)$ reach $\eta B$ by clock $AB$. At $a_*$ write $V=b^v$ for the fastest limiting speed in Sections 4–5 there. The power $v$ can have either sign in the proof. Those sections give an upper bound $f(t)\le Vt$ for every record limit from zero and realize the entire line on each fixed compact interval by limits of finite paths. The stable subgroup formulation is equivalent to the odd modulus there. Indeed reduction is bijective on the stable subgroup, and omitting the first $\nu_2(D)$ steps makes any admissible path stable, without changing the limit.

**Theorem.** The speed $V$ at $a_*$ is attained by an **infinite exact path from a finite start**, for every $p\in\mathcal P$. In fact
$$
                          x(t)=Vt+O_b(\log(2+t)) .                  \tag{2}
$$
The notation allows constants depending on the fixed comparison data and initial path. Thus $a_*$ is also the first coefficient admitting a single infinite path with positive upper limit of $x(t)/t$. There is no assumption of a growth bound from fixed floors at $a_*-1$.

At $a_*$ every infinite path has a limit on powers
$$
             \lim_{n\to\infty}\frac{x(b^n)}{b^n}
                 \ \in\ \{0\}\cup\{b^j:j\le v,\ j\in\mathbb Z\}.    \tag{3}
$$
For every sufficiently large base the maximal case of (3) gives one eventual path per phase $p$, with equality at common clocks within each phase. This uniqueness assertion is for the comparison at $a_*$. The meeting problem for $T_e$ allows different clocks and different phases.

We distinguish $a_*$ from the ordered upper threshold of [GrowthEquivalence](GrowthEquivalence.md) and from the first exact unit-speed coefficient $c$ of [FirstUnitCoefficient](FirstUnitCoefficient.md). In particular the proof need not assume $V=1$.

## 1. A late start cannot grow on the scale of the clock

At $a=a_*$, for every $\epsilon>0$ there is a constant $C_\epsilon$ such that on any nonnegative portion of (1),
$$
             t_0\ge C_\epsilon(1+x(t_0))
         \quad\Longrightarrow\quad
             x(t)\le\epsilon t\quad(t\ge t_0).                      \tag{4}
$$

First, from an entry $o(U)$ at a clock at least $\delta U$, with $U$ a growing power and $\delta>0$ fixed, the peak through $CU$ is $o(U)$ for every fixed $C$. Otherwise the last departure from zero of a nonzero record limit would be at a positive time, impossible by [CriticalSpeed, (2)](CriticalSpeed.md) at level zero. Indeed its digit cost would reduce the coefficient strictly below $a_*$. Equivalently, split the clock into the bounded number of power intervals meeting $[\delta U,CU]$. In an interval $[Q,bQ)$ removing $Q$ from time gives exact coefficient $a_*-1$, since $s(Q+i)=1+s(i)$ on those inputs. Each piece therefore stays $o(U)$ by minimality. All the time shifts preserve the orbit for large powers.

We give a uniform way to pass through **arbitrarily many** power intervals. Fix a positive integer $r$ and put $P=U/b^r$. Suppose $x(U)\le P/2$. The peak on $[U,bU]$ is at most $P+o(U)$, uniformly in the entrance. For a proof remove $U$ in time. The first crossing of $P$ needs a positive fraction of $U$ clocks by [LinearComparison, (3)](LinearComparison.md), since $r$ is fixed and an increase of $P/2$ in $o(U)$ clocks is impossible. At every crossing the excess begins at $O_b(\log U)$. Above $P$ the excess, before a first attainment of $2P$, follows (1) at $a_*$ on the translated clock. Indeed the time prefix costs one and the spatial prefix contributes one. The first observation of this section gives peak $o(U)$ for each such excess, excluding $2P$. This proves the claim. In particular the endpoint is below $bP/2$ for sufficiently large $U$ as $b\ge3$.

If (4) fails, take a sequence of starting clocks $t_0\to\infty$ with $x(t_0)=o(t_0)$ violating the bound. For $U\le t_0<bU$ the first observation gives peak $o(U)$ through $bU$. Use the claim successively at $bU,b^2U,\ldots$, taking $r$ with $2b^{-r}<\epsilon$. Its estimates are uniform above one fixed cutoff for this $r$. The resulting bounds contradict the choice of paths. This proves (4).

In fact (4) also follows directly from the fixed-scale last departure property and the linear increment estimate at any coefficient satisfying that property. Its role below is to exclude recovery from a gap after translation to a **shorter** clock.

## 2. Limits at the powers

Every fixed infinite path satisfies $\limsup x(b^n)/b^n\le V$ by the record upper bound. Fix an integer $j$ and write $B=b^n$, $L=b^{n+j}$. We have, uniformly at high orders,
$$
     x(B)\le L-n^4
        \quad\Longrightarrow\quad
                    \sup_{B\le t\le bB}x(t)\le L+o(B).              \tag{5}
$$
Indeed each crossing of $L$ has excess $O_b(n)$ from the bound on a gain below that level. It takes $\gg_b n^3$ steps to reach it from the assumed position. Above $L$ remove both prefixes $B,L$, keeping the same coefficient and a rotation in $\mathcal P$. The formula is exact on the clock interval and up to excess $L$, so (4) gives $o(B)$ on every such portion and precludes that excess.

Consequently one such gap at sufficiently large $n$ restores the gap at $n+1$ and yields $\limsup x(b^n)/b^n\le b^{j-1}$. For positive limsup $\lambda$ take the unique $j$ with $b^{j-1}<\lambda\le b^j$. Eventually the hypothesis of (5) must fail at every power, so the liminf is at least $b^j$. This proves (3), including the immediate zero case. It does not assert convergence between the powers in the smaller-speed cases.

## 3. The records at the top speed

Take $a=a_*$, $B=b^n$, $L=b^{n+v}$, $n$ large. For nonnegative paths entered with height at most $n^{12}$ at any clock through $B$, use the records
$$
 \begin{array}{ll}
 (\tau,w)&\text{first hit of }L\text{ at }B-\tau
                      \text{ with height }L+w,\quad \tau,w\ge0,\\
 [e]&\text{no hit and }x(B)=L-1-e,\qquad 0\le e\le n^5 .
 \end{array}                                                        \tag{6}
$$
Denote the list by $\mathcal D_n$. Its deadline tag $2^B p$ is respectively $2^\tau(\tau+w+a-1)$ or $a-2-e$ modulo $D$.

We supply the new estimates needed to use [StableRecords](StableRecords.md) at the exact threshold. On one cell of length $B$ an entry $o(B)$ cannot reach $L$ by clock $(1-b^{-r})B$ for **any fixed** $r$, by the limiting speed bound. Take $r$ so large that $a+1-Dr$ is below the unrestricted negative ceiling of [CriticalSpeed, Section 1](CriticalSpeed.md). On any excess above $L$ in the remaining clocks, remove the prefix $B-B/b^r$ in time and $L$ in position. The upper coefficient is at most $a+1-Dr$, and the crossing height is $O_b(n)$. Thus the peak through this cell is at most
$$
                              L+O_b(n) .                           \tag{7}
$$
The bound also applies to a path present at only some clocks. In (7) the coefficient estimate after a hit needs no phase restriction.

On a path for $\mathcal D_{n+1}$ repeat this argument at all $b$ successive cells of length $B$, with spatial pivots $iL$ at times $iB$, $0\le i<b$. Until reaching $(i+1)L$ in cell $i$, each nonnegative portion above the pivot has the exact local rule. The inherited excess is $O_b(n)$ by the preceding cell and a fresh crossing costs $O_b(n)$ as well. The first original entry may have the higher polynomial allowance. After crossing the new target the spatial prefix increases in weight by at most one, so (7) still holds. In particular a terminal hit must be in the last cell and its last nonnegative portion above $(b-1)L$ gives exactly the same pair at order $n$. Thus all hit pairs are bounded, by nested inclusion of finite sets.

For every terminal record at order $n+1$ the preceding cut at $((b-1)B,(b-1)L)$ gives a record in $\mathcal D_n$. In the hit case use the first attainment of $(b-1)L$ by its clock. Otherwise a gap at least $n^4$, or a start after that clock, would delay each crossing by $\gg_b n^3$ and the argument of (5) on the final cell would give peak $(b-1)L+o(B)$. This contradicts (6) at order $n+1$. Thus any preceding miss has deficit below $n^4$. Both types project from the penultimate cell, using the same prefix removals as before. Since $b\ge3$, its positive entries after translation are $O_b(n)$, below $n^{12}$.

For clarity, in coordinates relative to that preceding cut the transition has rule
$$
       z'=z+\sigma_{n+v}(z)+a-\sigma_n(i),\qquad
       \sigma_l(u)=s(u\bmod b^l)+\lfloor u/b^l\rfloor .             \tag{8}
$$
It starts at $i=-\tau,z=w$ for a hit, or $i=0,z=-1-e$ for a miss. Every realized transition uses $-L\le z<L$ until the new record. Indeed on the original inputs below $bL$ the complement $bL-1-x$ has the decreasing-clock comparison with coefficient $-a-Dv$ and clock $bB-1-t$. Its magnitude from the preceding record is at most $L+O_b(n^4)$ initially and then at most $L+o(B)$ by [AnyStride](AnyStride.md). This verifies (8) including negative inputs.

Each predecessor determines at most one successor. Thus $|\mathcal D_{n+1}|\le|\mathcal D_n|$ eventually. Once the sizes stabilize every miss used as predecessor has deficit below $n^4$, hence every miss in $\mathcal D_n$ does. Removing the two matching prefixes on the last nonnegative portion of the final cell now projects every record at order $n+1$ into $\mathcal D_n$ with the **same** data, since $(n+1)^4\le n^5$. This gives a fixed finite set $\mathcal D$ and (8) induces a permutation of it for every sufficiently large $n$.

## 4. Existence and indefinite continuation

The limiting line of [CriticalSpeed, Section 4](CriticalSpeed.md) on $[0,3]$ supplies paths at arbitrarily large $B$ with $x(0)$ or the first available height $o(B)$, present through $[B,2B]$, and reaching $(5/2)L+o(B)$ by time $5B/2$. The running maximum formulation suffices. At $B$ the excess above $L$ is at most $O_b(n)$ by (7). At $2B$ the position is at least $2L-n^4$. Otherwise the argument of (5) after the second cut gives peak $2L+o(B)$ through the third cell. The state had not already reached $(5/2)L$ since its running maximum at $2B$ is $2L+o(B)$.

On the last nonnegative portion above $L$ through the first hit of $2L$ or the deadline $2B$, remove $L,B$. The entry is $O_b(n)$ and the terminal data meet (6). Thus $\mathcal D$ is nonempty. The permutation (8) advances the tag by multiplication by $2^B$, transitive on the given orbit. Hence every tag occurs.

Every path giving a record at sufficiently large order now continues indefinitely. Starting from its hit or actual miss, apply the successive permutations (8) at cuts $(iB,iL)$ for $1\le i<b$, then increase $n$ by one and repeat. These equations are precisely the original exact updates by the two matching digit sums, with the same formula just before any cut having an early record. Each next record gives a valid segment since the permutation is defined there, and the true position stays nonnegative by $z\ge-L$. The bounded overshoots cannot have passed a later target. Thus we have a single path and all its later power cuts have records. All its inputs in the scale of a bounded lead have distance $O_b(n)$ from the respective target. In particular $x(b^n)=Vb^n+O_b(n)$ at every later power. The [aligned deficit bound](AlignedDeficits.md) applied to these paths gives (2). No smaller coefficient allows a positive upper limit of $x(t)/t$, since sampling a fixed infinite trajectory reaching such a fraction along a subsequence would give a nonzero record limit from zero.

## 5. A unique record per tag

For sufficiently large $b$, $V\le1$ by [PhaseSpeed](PhaseSpeed.md) and $|a_*|\le b/5$ by the two sides of [FasterMargin](FasterMargin.md) as in [RaisedCoefficient](../rivers/RaisedCoefficient.md). The upper bound on $a_*$ uses a fixed entry at $C$ of nonnegative count in any specified phase. The lower bound also follows by comparison with the whole-cycle ordered upper threshold. The arguments apply to every minimal rotation orbit since the height estimates are uniform over starting rotations. If $v<0$, a first hit at clock $B$ is impossible because the final output from below $L$ is at most $L-1+a+Dv<L$. If $v=0$, use [PhaseBridgeEntry, Section 2](../rivers/PhaseBridgeEntry.md) with $a\le b/5$ to exclude this clock.

We give the change of order in the two collisions of [RecurringPassages, Section 3](../rivers/RecurringPassages.md). Write $H=Dn$. On an early branch put $r=-1-z$. At clock $-\tau+1$, then on the negative clocks through the next input before zero, and finally at clock one, we have
$$
 \begin{split}
       r&=H-2-a-F(w)-s(\tau-1),\\
       r'&=F(r)-a-Dv-s(-1-i)\qquad(i<0),\\
       z_1&=H+Dv+a-2-F(r(0)).
 \end{split}                                                       \tag{9}
$$
All these deficits remain positive through clock zero for large $n$. For a miss just use $r(0)=e$. On a negative input at clock one, $z_2=H+Dv+a-3-F(-1-z_1)$, otherwise $z_2=F(z_1)+a-1$.

Two misses of the same tag, or two hits of equal lead and tag, give two quantities $H+c_1,H+c_2$ with difference divisible by $D$ at the first line of (9) or at clock one, respectively for hits or misses. For the hits this uses injectivity of doubling on the stable residues. Equal quantities already merge. For positive gap $g=|c_1-c_2|$, the next application of $F$ identifies the two for infinitely many $H$. Choose the smaller argument equal to
$$
                 U b^{q+1}+b^q-g,\qquad
                        q=(g+1+s(g-1))/D .
$$
Here $q$ is integral, $b^q>g$ and $U$ can impose the required congruence on $H$. Complementation gives equality. The next step is common also when $\tau=1$.

For unequal kinds or unequal leads attach $\gamma=1$ to a miss and $\gamma=-\tau$ to a hit. Order the two parameters by $\gamma_1<\gamma_2$. Use a large multiple $M$ of $2D$ and a positive multiple $U$ of $D$ with
$$
               U+\gamma_1 M\le-M/2,\qquad
               U+\gamma_2 M\ge M/2,\qquad U=O_b(M).
$$
Take $J$ the repunit of length $M$, $X=J b^\lambda$ and $H=X+U$. For $b^\lambda>C_b M$, expansion of (9) gives
$$
                         z_2=X+U+\gamma M+O_b(\log M) .
$$
The remainder $z_2-X$ is independent of $\lambda$. Indeed the first deficit is $X+U+O_b(1)$, the next $\tau-1$ deficit steps each add $M+O_b(\log M)$ and $z_1=-\tau M+O_b(\log M)$ on an early branch. For a miss $z_1=X+U+O_b(1)$. The fixed terms $Dv$ do not change these estimates.

The values at clock two thus have the form $X-f,X+j$ with positive $f,j$ of order $M$ and $f+j\equiv0\bmod D$. Choose $\lambda=(2+F(f-1)+F(j))/D$, an integer growing at least linearly in $M$. Complementation now gives $F(X-f)=F(X+j)$. Each collision contradicts a permutation of distinct records, proving uniqueness.

Finally every fixed infinite path attaining the maximum in (3) must reach (6) at every sufficiently large power by (5). Two such paths with the same $p$ have the same record there and agree from it onward. Distinct phases cannot give the same state at a common clock by (1). $\square$

The [finite checks](verify_exact_attainment.py) include the two signed orders in (9) and the collision choices. See [AlignedDeficits](AlignedDeficits.md) for the finite-time lower estimate.
