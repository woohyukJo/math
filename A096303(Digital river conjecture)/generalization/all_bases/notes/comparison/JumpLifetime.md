# A shorter interval of possible lifetimes at a reverse jump

**Status.** Hand proof candidate. Fix any base $b\ge4$ and one minimal rotation orbit on a nonzero stable cycle. Write $D=b-1$, $F(x)=x+s_b(x)$ and restrict the ordinary exact comparison
$$
                   x(t+1)=F(x(t))+c-s_b(t)                         \tag{1}
$$
to the normalized phases of [ExactFloor](ExactFloor.md) with the actual coefficient $c$. Let $c\le a_{\rm f}$ on this orbit. The lifetime is the clock of the first negative output, with value infinity if absent. No change of the coefficients or restart occurs in defining a lifetime.

Use the jumps of [RowMargins, Section 2](../rivers/RowMargins.md). That section uses the reverse envelope and the sparse ceiling at a fixed base, independently of the two finite digit tests for $b\ge11$. On the dyadic interval $H\le h<2H$ keep the common floor $L=H^3$, sparse ceiling $M$ and cost $J$ there. Let $a=a(h)$ be the least nonnegative integer for which $R_a(L)\ge b^h$. Retain the heights separated from all thresholds by more than $10H^{1/3}$ as in that section. We use
$$
 P=b^h,\quad u=\lfloor(a-1+c)/D\rfloor,\quad N=b^{h+u},
 \qquad A'=Du-c,\quad g=\lceil(J+a-A')/D\rceil .                   \tag{2}
$$
In particular $1\le a-A'\le D$, $g=(\log_b^* h)/D+O_b(1)$ and $u\gg_b\sqrt h$. The coefficient $A'$ is the one for the reverse motion of the complement below $P$ at clock $N$.

## 1. Statement

Fix $0<\epsilon<1/2$ and let
$$
                        w_h=\lceil(\log h)^{1/2+\epsilon}\rceil .
$$
Apart from at most $H(\log H)^{-\epsilon+o(1)}$ heights in the dyadic interval, with $N$ as in (2), **every** entry on this orbit satisfying
$$
             0\le t_0\le 2N/b,\qquad 0\le x(t_0)\le P b^{-w_h}
                                                                    \tag{3}
$$
hits $P$ or has a negative output by clock $N-1$. The assertion includes the omission of all unretained heights in the count. In particular it holds with natural density one. Any fixed finite family of these assertions at a base may be used simultaneously with their own clocks.

More generally, for any integer $w=w(H)\le H/2$ with $w/\log_b^* H\to\infty$, one may take $w$ in place of $w_h$ in (3) with the exceptional count
$$
 O_b\big(H^{5/6}\sqrt{\log\log(10+H)}\big)
                +(H/w)(\log H)^{1/2+o(1)} .                         \tag{4}
$$
The constant and the limit are for fixed comparison data.

The older estimate in [LifetimeWindows](LifetimeWindows.md) uses a shorter waiting time $b^{h+O(E(\log h))}$ where $E(v)=\sqrt{(1+v)\log\log(10+v)}$. Its proof counts a possible lifetime against a window of $O(E(h))$ heights and needs a correspondingly larger gap in digits. Here the longer observation clock is still below the jump of the reverse envelope. A particular lifetime now costs at most $O_b(1+\log_b^* h)$ heights.

## 2. An exact comparison record at a smaller power

We need only this version of [SurvivorRecursion, (4)](SurvivorRecursion.md), at $c=a_{\rm f}$. Put $Q=b^q$ at large order $q$. Exact portions entering at clocks through $Q$ with heights at most $Q/b$, and subsequently reaching $3Q/2$, are specified from a point no later than that attainment by
$$
                        (\log q)^{1/2+o(1)}                         \tag{5}
$$
possible records. Each record contains the actual clock and state. In particular each determines one lifetime.

Here are details of the transfer to this threshold. The two estimates needed in Section 1 of SurvivorRecursion are (2) and (5) of ExactFloor. The last-word estimate (3) of SurvivorRecursion uses the complement of the actual path and holds unchanged. In Section 2 of that note take the **first** interval $[b^n,b^{n+1}]$ on which, after its first $V=b^{5r}$ clocks, $r=\lceil4\log_b q\rceil$, the state reaches or exceeds $Q+q^3$ by the first hit of $3Q/2$, counting endpoints. Such an interval exists by the same last-word estimate and the persistent gap. There are $O(1+E(\log q))$ possible orders, from $q-O_b(1)$ to $q+O_b(E(\log q))$, by the fixed fractional gap and [LinearComparison](LinearComparison.md). The starting value at $b^n$ is below $Q+q^3$ if present by minimality. On the final excess above $Q$ through the qualifying point the translated inputs are below $Q$, so the coefficient after subtracting $b^n,Q$ is **exactly** $c$. The entry has height at most $q^3$ or is a fresh crossing of size $O_b(q)$. A fresh crossing must occur before local clock $q^2$ by (2) of ExactFloor. Thus the state at absolute clock $b^n+V$ supplies the indicated record.

If $Z(l)$ counts the states at $b^{5l}$ from entries through $b^l$ in time and height, we have just used at most $Z(r)$ states per choice of $n$. The proof in Section 3 of SurvivorRecursion therefore gives
$$
           Z(l)\le C(1+E(\log(l+1))) Z(\lceil4\log_b(l+1)\rceil)
$$
for sufficiently large $l$. Indeed survival through $b^{5l}$ forces a hit of $3b^{l+1}/2$ by the last digit costs. This recursion by itself gives $Z(l)\le(1+\log l)^2$ times a fixed constant by induction, then $Z(l)\le(\log l)^{1/2+o(1)}$ by substitution. Applying it in the count at $Q$ proves (5). In particular no inequality version of an exact test is used to decide an unattained smaller power.

## 3. A failing trajectory has a short lifetime interval

Use $w$ as in (4) and suppose (3) fails at a retained height. Write $t_-$ for this trajectory's lifetime. Then
$$
             N\le t_-\le b^{h+u+1+g},\qquad
       \max_{t_0\le t\le N-1}x(t)\ \ge\ b^{h-g}.                     \tag{6}
$$
We prove both bounds.

For any positive integer $p$ and any clock power $S=b^l$ the complement $y=b^p-1-x$ of a path staying below $b^p$ obeys
$$
                  y'=F(y)+D(l-p)-c-s_b(S-1-t)                     \tag{7}
$$
on its nonnegative portion through the endpoint $S$. If the coefficient in (7) is at least $a+J$, the complete decreasing list of depth $n_0$ of RowMargins forces a crossing of $b^p$ in the complement, provided $p\le h+1$ and this whole suffix is available. Indeed compare to the same upper witness as in Section 3 there with initial gap at most $M$. Since $G(M)\le M+J$ and the witness's digit length is $O_b(H\log\log(10+H))$, its lead over $y$ remains at most $M$. It reaches at least $b^{h+10H^{1/3}-1}>b^{h+1}+M$. This contradicts simultaneous presence of $0\le x<b^p$. The clock argument in (7) includes zero.

Taking $S=N$, $p=h-g$ gives coefficient $A'+Dg\ge a+J$. All but the last input of the suffix are available since $n_0\le h+u-3$ and $t_0\le 2N/b$. If the path stays below $b^{h-g}$ through $N-1$, compare up to that point. The missing argument zero can add at most $D\ell_a+a$ to the upper witness or restore the floor, negligible against the lower peak, as in RowMargins, Section 3. This proves the second assertion of (6). If $c<a_{\rm f}$, the linear peak bound contradicts that assertion since $w-g\to\infty$. At $c=a_{\rm f}$ the delayed bound of ExactFloor also shows
$$
          t_0\le U(P b^{-w})
$$
eventually, since otherwise the peak would be $O_b(1+P b^{-w})$.

For the upper bound on the lifetime, the case $t_-=N$ already suffices. Otherwise the trajectory is present through $N$. In the last $h^3$ inputs before $N$, every step decreases the state by at least one, including the last update from below $P$. Indeed the clock cost is at least $D(h+u)-O_b(\log h)$, the state digit sum at most $Dh$, and $c$ is fixed. Thus $x(N)\le P-h^3$. Apply (5) of ExactFloor at $P$ to get $x(t)\le P+O_b(h)<bP$ for all later clocks as long as the trajectory is present. Now (7) at $S=b^{h+u+1+g}$, $p=h+1$, has coefficient $A'+Dg$. The suffix is available again, so the lifetime is at most $S$, proving (6).

## 4. Counting lifetimes

The second term of (4) can include the factor $(\log\log H)^2$, so the bound is trivial for $w\le\sqrt{\log H}(\log\log H)^2$. Above that range $E(\log(2H))=o(w)$. Divide $[H,2H)$ into $O(H/w)$ consecutive groups of length at most $\lfloor w/4\rfloor$, and let $h_0$ be the least order of a group. Take
$$
                      q=h_0-\lfloor w/2\rfloor,\qquad Q=b^q .
$$
Every failing path in this group starts below $Q/b$ and before clock $Q$ by the delayed bound just proved. Here $\log_b U(P b^{-w})\le h-w+O_b(E(\log h))$. The second bound in (6) forces attainment of $3Q/2$ since $g=o(w)$. By Section 2 there are thus at most $(\log H)^{1/2+o(1)}$ possible lifetimes for the group.

Within this dyadic interval $a(h)$ is nondecreasing because the floor defining every $\ell_a$ is fixed. Thus $h+u(h)$ is strictly increasing with integer gaps at least one. Any one lifetime in (6) covers at most $O_b(1+\log_b^* H)$ retained heights, including when $u$ jumps. Multiplying the counts, and adding the initially discarded heights in RowMargins, proves (4). Taking $w=\lceil(\log H)^{1/2+\epsilon}\rceil$ implies the assertion for $w_h$ by restriction. $\square$

The [checks](verify_jump_lifetime.py) include the complement equality, terminal gap and counts at discontinuities of the chosen coefficient. The application to actual first offsets is in [CriticalRowWindows](../rivers/CriticalRowWindows.md).
