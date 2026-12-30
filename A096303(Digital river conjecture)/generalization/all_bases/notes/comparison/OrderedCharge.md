# A finite potential on the phase and the units digit

**Status.** Hand inequality for every $b\ge11$, with integer certificates on $11\le b\le256$. We obtain lower bounds for the first exact speed-$b$ coefficient $g_i$ in a comparison. The constants are computed from the doubling label alone. The bound is uniform in the order of the power being crossed.

Put $D=b-1$, $s=s_b$ and $F(x)=x+s(x)$. Let $\mathcal P$ be a nonzero stable cycle of doubling $\sigma$ modulo $D$. In
$$
 x(t+1)=F(x(t))+a-s(t),\qquad
       x(t)-t+a-1\equiv d_t\pmod D,\quad d_{t+1}=\sigma d_t,         \tag{1}
$$
use representatives $1\le d_t<D$ on this cycle. Only nonnegative portions are considered. The application to a physical label uses its negative stable lift. The argument below uses the exact step and the next phase.

## 1. A certificate

Take integers $0\le p\le\lfloor b/2\rfloor$, $1\le M\le9$, and put
$$
 r=1-1/b,\qquad R=r^{-b},\qquad L=\sum_{i=0}^D r^i,\qquad
 T=\begin{cases}4&M\le5,\\5&M>5,\end{cases}
 \qquad A=M+T-1 .
$$
Assign a real number $H(d,w)\in[0,M]$ to every $d\in\mathcal P$, $0\le w<b$. Test the inequalities
$$
 \boxed{\quad l+H(\sigma d,v)-H(d,w)\le r^{p+w-J} .\quad}          \tag{2}
$$
For each state use the following finite set:
$$
  J=1+d+Dk,\qquad -M-1\le k\le T+1,\qquad
              w+J=bl+v,\quad 0\le v<b,\quad -M<l\le T .
$$
In particular negative jumps within this range are included. A constant choice in the phase coordinate tests the same inequalities with a function $H(w)$ independent of $d$. That restriction allows an arbitrary phase of the cycle at each successive step.

**Theorem.** If (2) holds, set $E=A/b+4(A+1)/b^2$. For any positive integer $j$ with $r^j\le1-E$, passage from height $o(P)$ to at least $bP-o(P)$ within $P$ consecutive steps along unbounded powers $P=b^n$ requires
$$
                                a\ge p-j+1 .                       \tag{3}
$$
Consequently (3) is a lower bound for **each** $g_i$ on the rotation orbits of $\mathcal P$, by [SupportedRecords](SupportedRecords.md). This is a bound on $g_i$ itself. To use $g_i-c$ one still needs information on $c$.

When using (2), one retains the order of two successive phases as well as their permitted jumps. A step with large gain in a spatial count may force small gains in later steps, since the new phase and units digit determine which inequalities can follow it.

The [Lean checker](../../lean/Classification/General/OrderedCheck.lean) takes a finite table with a common denominator. Given the row membership and an accepting check, `checked_lower` proves (3) for every realized line of slope $b$ on the row. It covers the actual signed steps and [the loss near carries](../../lean/Classification/General/OrderedLoss.lean). The two estimates for long jumps follow [uniformly from the size hypotheses](../../lean/Classification/General/OrderedWide.lean). A [kernel-checked example](../../lean/Classification/General/OrderedExample.lean) for $b=31$ and representative 10 gives the requested lower bound 5.

## 2. A spatial weight near carries

For a row $q$ of positions $bq,\ldots,bq+b-1$ put $p_q=r^{s(q)}$ and
$$
             w_q=\min_{0\le i\le q} p_{q-i}R^{(i-A)_+} .
$$
We use the integral $V$ with $V(0)=0$ and constant slope $w_q$ on $[q,q+1)$. At every $P=b^n$,
$$
                            V(P)>(1-E)L^n.                          \tag{4}
$$

To see this, consider a strict decrease from $p_q$ due to an earlier row $q-i$. Write $k$ for the highest differing digit position of $q-i$ and $q$, with units at position zero. For $k=0$ there is no loss. Otherwise write $q=z b^k+u$ with $0\le u<b^k$. We have $i\ge u+1$ and
$$
                         s(q-i)\le s(z)-1+Dk .
$$
For a strict decrease one needs $(i-A)_+<(Dk-1)/b<k$, so $u<A+k-1$. At $k=1$ each of the at most $A$ such suffixes loses at most $(1-r^{D-1})r^{s(z)}$. At $k\ge2$ use the whole prefix weight. Summing over the $n$-digit rows, the relative loss is at most
$$
   \frac{A(1-r^{D-1})}L+\sum_{k\ge2}\frac{A+k-1}{L^k}
     =\frac{A(1-r^{D-1})}L+\frac{A}{L(L-1)}+\frac1{(L-1)^2}<E .
$$
Indeed $L=b(1-r^b)$ and $L-1>b/2$ at $b\ge11$. This proves (4).

## 3. One step, then a whole power

At $x=bq+w$ of phase $d$ use the potential
$$
                               V\big(q+H(d,w)\big) .
$$
All the shifts are bounded in row units. The actual jump is $J=s(q)+w+a-s(t)$, which is $1+d$ modulo $D$. Write $w+J=bl+v$ as before. If the argument of $V$ increases and $l\le T$, necessarily $l>-M$. All the rows crossed run from $q$ through at most $q+l+M-1\le q+A$. They have weight at most $p_q$. The tested range of $k$ covers every such jump, since $k\le-M-2$ gives $l\le-M$ and $k\ge T+2$ gives $l\ge T+1$. Thus by (2) the increment is at most
$$
                          p_q r^{p+w-J}=r^{p-a}r^{s(t)}.            \tag{5}
$$
A decrease of the potential satisfies the same bound.

For $l\ge T+1$ use the full rows from $q$ through $q+l+M-1$. Their mass in units of $p_q$ is at most
$$
            M+T+\sum_{i=1}^{l-T} R^i
                    \ \le\ R^{l-5/2}\ \le\ r^{p+w-J}.              \tag{6}
$$
For the middle inequality at $l=T+1$ use $2.71<R<3$, which follows by the logarithm series for $b\ge11$. At $T=4$, $M+4+R<12<2.71^{5/2}$, and at $T=5$, $M+5+R<17<2.71^{7/2}$. Each subsequent left side increases by a factor at most $R$ since $(R-1)(M+T)\ge R$. Finally $p+w-J=p+2w-v-bl\le(5/2-l)b$. Thus (5) holds at every update, independent of the number of high digits involved.

The clock weights over at most $P$ consecutive integers sum to at most $L^n$ by retaining only their low $n$ digits. The omitted initial and final intervals of $o(P)$ rows each cost $o(L^n)$ at fixed $b$. Indeed cover each by two aligned intervals of the least power length exceeding its size. The weights are at most the unmodified ones on each interval. Bounded shifts in the argument of $V$ have the same negligible cost. Consequently (4)–(5) give
$$
     1-\frac{A(1-r^{D-1})}L-\frac{A}{L(L-1)}-\frac1{(L-1)^2}
                     \le r^{p-a}.
$$
The left side is strictly greater than $1-E$. Hence $a>p-j$, proving (3). $\square$

## 4. Effect of the phase order

The [C99 certificate](verify_ordered_charge.c) uses integer units $10^{-6}$. Starting at zero, increase each entry to satisfy the inequalities for its outgoing steps, rounding the right side of (2) **down**. This is the usual relaxation for a system of difference inequalities. A cap on the number of sweeps only limits the search. Each retained table is checked again by recomputing (2) from quotient and remainder. The exponential bounds for either sign of the exponent are successive integer multiplications and divisions rounded down from one. In (3) round $r^j$ up.

For the comparison we use the same search twice. In the first run all phases share an entry for each units digit. In the second run the entries can differ by phase and use the correct successor. A shared table is also admissible in the second run. Optimality among possible potentials is not asserted.

In both columns retain at least the lower bound two and the integer lower bound from [PhaseCharge, (2) and (4)](PhaseCharge.md), computed with rational enclosures. Within each range give every nonzero doubling cycle of every base equal weight. Averages are of the certified lower bound divided by $b$, rounded to four decimal places. The last columns count certificates reaching $0.22b$.

| Bases | Cycles | Shared | Ordered | Strict improvements | Shared at $0.22b$ | Ordered at $0.22b$ |
|---:|---:|---:|---:|---:|---:|---:|
| 11–31 | 38 | 0.1094 | 0.1495 | 13 | 0 | 6 |
| 32–63 | 90 | 0.1162 | 0.2757 | 78 | 2 | 64 |
| 64–127 | 272 | 0.1303 | 0.3439 | 259 | 34 | 263 |
| 128–256 | 742 | 0.1336 | 0.3840 | 741 | 87 | 736 |

For example at $b=60$ the cycle with least representative one has period 58. Its certified lower bound increases from 4 to 23. At $b=132$ the period-130 cycle has bound 9 in the first column and 55 in the second. The details, including all cycles below $0.22b$ in the two upper ranges, can be reproduced by compiling the C source with optimization, saving standard output as plain ASCII, and passing that path to [the Python summary](verify_ordered_charge.py). The summary also checks the cycle inventory and the conversion in (3) by independent rational powers.

These estimates concern the fast comparison. In particular the results below 128 do not lower the base cutoff in the merger theorems that also require lower passage, delay, and a terminal placement.
