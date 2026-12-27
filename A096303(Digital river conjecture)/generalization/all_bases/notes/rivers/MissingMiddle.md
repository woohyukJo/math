# The missing middle coefficient would have to give small terminal depths

Fix a bound on the period $\ell$ of a nonzero doubling label modulo the odd part $m$ of $D=b-1$. Suppose $\ell$ divides a power of $b$. Thus the minimal rotation orbits in the negative stable lift are singletons. This condition is automatic for a **prime** period as soon as there are two different first coefficients: the number $g$ of orbits divides the prime and exceeds one, so $g=\ell$.

Use sufficiently large bases, the hypotheses of [MovingDeficits](MovingDeficits.md), and suppose the first coefficients have the two values $c_-$ and $c_-+2$. Write
$$
    B=c_-+1,\quad P=b^h,\quad H=Dh,\quad L=\log b,\quad
           \theta=\frac1b\left\lfloor\frac{b\omega}{100 L^{1/4}}\right\rfloor
$$
as in [PowerDeficits](PowerDeficits.md). At regular heights follow the $\ell$ possibilities of the $C$-table through the block of coefficient $B$. These are actual physical blocks of width $P^2$ with local drift $P-H-B$ at the last block. A start at its entrance with small offset $x$ gives depth $H+B-1-F(x)$ at clock zero after its first step.

**Theorem.** Suppose $r_*=\ell$ in [TileRanks](TileRanks.md). Then on a set of heights of lower density $1-o(1)$ as $b\to\infty$ in this family, all of the following hold.

* At coefficient $B+1$ every possibility gives an early hit with a pair in a fixed finite list at this base. The predicted phases at $B$ run through the entire cycle.
* At $B$ there is **no** such hit. With $x_i$ denoting the first offsets after this block, indexed by the predicted phases $\chi_{i+1}=2\chi_i\bmod m$, every output has one of the forms
$$
 \begin{array}{ll}
          x_i=O_b(h), & x_i+2-B\equiv\chi_{i-1}\pmod m,\\
          P-\theta P-1\le x_i\le P+H+O_b(1),
                             & x_i+2-B\equiv\chi_i\pmod m .
 \end{array}                                                       \tag{1}
$$
  The first type uses one fewer step than predicted. Thus after correcting by rows zero and one respectively, **every** phase index has decreased by one.
* For every minimum orbit the comparison at $c_-+1$ from its prescribed incoming point either exits on the negative side one clock early or has depth below $\theta P$ at the deadline.

The last assertion is a restriction on the **one-unit** case, for which we have no general terminal table. The theorem does not prove the required smallness impossible. The density assertion means a bound on upper natural density of excluded heights at each fixed base, tending uniformly to zero for the stated family.

## 1. The available cases at the cut

By [SimultaneousCoverage](SimultaneousCoverage.md) and the local version in [PhaseRouteCuts](PhaseRouteCuts.md), regular heights have lower density $1-o(1)$ for bounded periods. Also $\omega$ stays bounded below by a positive constant. By MovingDeficits, Section 3, outside a further density-zero set in these heights all inputs are on the specified finite menus at $B+1$. Any early hit at $B$ would give an ordinary small offset. It would force ordinary small offsets at the maximum orbits too, impossible since $B<c_-+2$.

The comparison phase is stable, and the predicted phase at the output of this block takes account of $P+1$ ordinary steps. The alternatives in [PhaseRouteGap, Section 2](PhaseRouteGap.md) apply to all the inputs. A maximum orbit gives either the first option in (1) or an ordinary exit with nonnegative depth at most $(2+3\Delta)P/b+O_b(h)<\theta P$, or a negative depth. An ordinary exit has $x_i=P-1-y(P)$ for its terminal depth $y(P)$.

For the minimum orbits take $m_0,\epsilon_0$ of PowerDeficits, Section 3, and set $M=m_0+10$. Its excluded heights in (1) there have upper density $O(\ell/(\omega L^{3/4}))=o(1)$ with the same order of limits. For an ordinary output with $y(P)\ge\theta P$, the last nonnegative portion has polynomial entry, since it either starts from the indicated initial depth or enters at $O_b(h)$ from a negative input. Apply (2) of PowerDeficits. The only possibilities not already in (1) are ordinary offsets
$$
          x_i<P/b^M,\qquad\text{or}\qquad
                 x_i=P/b^t+O_b(h),\quad 1\le t\le M .              \tag{2}
$$
All auxiliary heights involved tend to infinity because $M$ is fixed after the base is chosen.

## 2. Eliminating the two other possibilities

We use the placements of [PhaseRouteCuts, Section 5](PhaseRouteCuts.md) with an auxiliary lower drift bound $a_h=O_b(\log h)$. Any identification of two possibilities at a single allowed choice of the next drift would imply $r_*<\ell$. In particular an ordinary position $x$ followed in the cyclic order by another ordinary position $y$ permits the one-step test
$$
             d=y-F(x),\qquad a_h<d\le P-H-B+1-D .                  \tag{3}
$$
The drift congruence $d\equiv2-B\bmod D$ is automatic whenever both have the indicated adjacent phases, since their shifted phases are stable.

First suppose some output is ordinary with $x_i<P/b^M$. Follow its successors in the order of the predictions. While $x\le\epsilon_0P$, a one-step-early successor has the same actual phase as $x$ and lies at $O_b(h)$. The two row-zero positions then meet by PowerDeficits, Section 3, at $V=P$. For an ordinary successor $y$, test (3). If $y-F(x)$ exceeds the upper endpoint there, then $y>P-H-O_b(1)$, and the last jump also gives $y\le P+H+O_b(1)$. Thus $x,y$ are in rows zero and one with equal corrected phases at $V=P$, again impossible. The remaining case gives $y\le x+O_b(h)$, since the digit sum of $x$ is $O_b(h)$. Consequently all successors are ordinary and stay below $\epsilon_0P$ through the entire fixed cycle, since $b^{-M}<\epsilon_0/2$. This contradicts the output required on a maximum orbit.

Next suppose there is an output of the second kind of (2), and choose the **largest** exponent $t$ that occurs. From $x=P/b^t+O_b(h)$ a one-step-early successor $y$ has the same actual phase and is $O_b(h)$. Fix $k\ge1$ such that $\ell\mid b^k$, and put $V=P/b^{t+k}$. Both positions fit the ordinary rows of [LinearRows](LinearRows.md) at coefficient $A=B+D-1$ and drift $d=V-D\log_b V-A$. Indeed the first position uses row $b^k$ with error $O_b(h)$ and the second uses row zero. The corrected phases agree because $b^k$ is a multiple of the period. The coefficient satisfies the conditions of LinearRows as in PhaseRouteGap, Section 1. The drift satisfies (3)'s numerical range and residue, and the visits are below $V^2$ in local coordinates. Thus this smaller row test is an allowed placement and gives a contradiction.

It follows that the successor is ordinary. If it belongs to (1), or to the second kind of (2) with smaller exponent, then $y-x$ is at least a fixed positive fraction of $P$ at this base. Since also $x\gg_b P$, the difference $y-F(x)$ meets both bounds in (3). This too is impossible. The only remaining option is the same exponent $t$. Repeat through the whole cycle. Every member would have this exponent, again impossible on a maximum orbit. This proves (1) and all claims. $\square$

For prime period, a violation of the conclusion on a set larger than the indicated density exclusions forces one class for the label at every drift. Without such a violation there remains a possible simultaneous loss of a step at this coefficient. The [checks](verify_power_deficits.py) include the two row corrections and the propagation of a largest exponent.
