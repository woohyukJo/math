# Two successive tests before a large terminal gap

Fix a sufficiently large base $b$, $D=b-1$, $F(x)=x+s_b(x)$, $s=s_b$ and one minimal rotation orbit $\mathcal P$ on a nonzero stable cycle modulo $D$. Let $c$ be its [first exact unit coefficient](FirstUnitCoefficient.md) and assume $c+1\le C$, with $a_0,C,\Delta=C-a_0$ as there. Write
$$
                P=b^n,\quad Q=P/b,\quad R=P/b^2,\quad S=P/b^3,
                   \qquad L=4+3\Delta .
$$
Take $n$ sufficiently large at the fixed base. A statement at **typical orders** holds outside $o(|I|)$ orders on every interval $I$ of consecutive integers in $[N,2N]$ with $\log N=o(|I|)$ as $N\to\infty$. In particular this notion applies on the programmed intervals of [NestedPlacements](../rivers/NestedPlacements.md). It will only be used for the common release in [LocalLaunches, Section 4](LocalLaunches.md).

## 1. Consecutive high cuts

Take $1\le i<i+1\le d\le b$ and an ordinary portion
$$
     X(t+1)=F(X(t))+c+1-s(t),\qquad X(t)-t+c\equiv2^t p\bmod D,
                       \quad p\in\mathcal P,
$$
with $0\le X(t)<dP$ on $[iP,dP]$. Assume
$$
 \begin{gathered}
        X(dP)\le(d-2)P,\qquad X(iP)=iP-1-e,\quad e\ge0,\\
        X(iP)\ge(i-1)P+LQ,\qquad
          \max_{iP\le t\le(i+1)P} X(t)\ge iP+LQ .
 \end{gathered}                                                     \tag{1}
$$
The last line holds for a high miss followed by another high cut in [TwoSlopes](../rivers/TwoSlopes.md). There is **no** polynomial-entry requirement at the first cut here.

**Theorem (hand proof candidate).** Let $T$ be the first time after $iP$, measured from $iP$, of attaining $iP$ in position. Then
$$
 \begin{array}{rll}
 \text{at all large orders} & T<R+n^4, &
                  e\le(1+O(\log b/b))Q,\\
 \text{at typical orders} & T<S+n^4, &
                  e\le(1+O(\log b/b))R .
 \end{array}                                                       \tag{2}
$$
The constants in the relative errors are absolute, with the order cutoff taken after the base. This supersedes the two alternatives of [ShortHorizons, Section 3](../rivers/ShortHorizons.md) for consecutive high cuts. In particular no separate fast exception is needed in (2). The synchronization of entire launch intervals in that note has additional conclusions.

Under the record hypotheses of [TerminalLaunches](TerminalLaunches.md), for every fixed $M_0$ at typical orders the interior cuts of a high chain before such a gap therefore satisfy
$$
                           M_0n<e\le (1+O(\log b/b))P/b^2 .         \tag{3}
$$
The last high cut need not have a high successor and is excluded from this upper bound.

## 2. A small position at one power

We use the rule $z'=F(z)+c+1-s(t)$ on nonnegative portions in $[0,P]$. We allow the trajectory to start later, to stay negative between positive portions or to have no earlier history. We require a consistent normalized phase on $\mathcal P$, and fresh entries of size $O_b(n)$ at the start of a nonnegative portion. When there is an initial nonnegative state present at a test point its size is specified separately. All estimates on such portions can be stopped on first reaching $P$.

For $V\in\{R,Q\}$, if at time $V$ the trajectory is absent, negative or at most $LV/b$, the test at $bV$ has the following alternatives:
$$
 \begin{array}{ll}
       \text{small:}&z(bV)\le LV\quad\text{or the state is absent},\\
       \text{continuing:}& z(bV)=\mathcal C(bV,\pi)=(b-1)V+O_b(n).
 \end{array}                                                       \tag{4}
$$
Here $\pi$ is the actual phase at $bV$. We use $\mathcal C$ for the **position**, including the bounded continuation to the deadline after a hit. This is $C_j(\pi)$ in [OneGapRecursion, (2)](OneGapRecursion.md), $b^j=bV$. Equality at this position is exact for fixed phase and scale.

For the proof subtract $V$ from the clock on the last nonnegative portion in $[V,bV]$. The coefficient is $c$ by $s(V+t)=1+s(t)$ for $0\le t<(b-1)V$. The phase parameter rotates by $2^V$, preserving the orbit. The entry allowance fits [LinearClasses, Section 1](../rivers/LinearClasses.md), since $4+3\Delta<\lfloor b\omega/100\rfloor$ there. Its cell bounds keep **every** such portion below $bV$: even the last has peak at most $(b-1)V+O_b(n)$. The first cell has the slightly larger allowance of (2) there. Its dichotomy at coefficient $c$ gives (4) since $(3+3\Delta)V+O_b(n)<LV$.

We will start (4) by a delay. If the first nonnegative entry is no earlier than $V/b+n^4$, then up to time $V$ every such portion has peak at most $LV/b$. Indeed subtract $V/b$ in the clock alone. The coefficient becomes $c$, the local entry clock is at least $n^4$ and the entry height is $O_b(n)$. Apply [FirstUnitCoefficient, (5)](FirstUnitCoefficient.md) at scale $V/b$, which bounds the peak by $3(c-a_0)V/b+O_b(n)$. This gives the required initial test also when the entry is later than $V$.

## 3. Why both continuing positions are excluded

In (1) use the coordinates
$$
              z(t)=X(iP+t)-iP,\qquad y(t)=P+z(t) .
$$
At clock zero $y(0)=P-1-e\ge LQ$. The ordinary launch at coefficient $c$ from $y(0)$ agrees with these coordinates on $[0,P]$. In fact the prefixes are $(i-1)P$ in position and $iP$ in time. The identity is valid while $y\ge0$ since $X<dP$ and $d\le b$. A drop to zero by time $P$ is impossible by retention at the fixed base: use [AnyStride, (2)](AnyStride.md) on the complement below $bP$ as in [PowerLift, Section 3](PowerLift.md). This proves the identity by first crossing. On nonnegative portions of $z$ until $P$ in time or position we thus have the rule in Section 2. Their entries are $O_b(n)$ by the digit bound.

There are two different comparisons to successful launches.

* **At $P$**, suppose $z(P)=\mathcal C(P,\pi)$. This is within $O_b(n)$ of $P-Q$. At the cut $(i+1)P$, the ordinary launch in [TerminalLaunches, Section 1](TerminalLaunches.md) is exactly $z(P)$, since now we remove $iP$ in position. It is successful by the entire interval in Section 4 of that note. Consequently $X(dP)\ge(d-1)P-O_b(n^3)$ by the translated lower bound in PowerLift, impossible. If $(i+1)P=dP$ the contradiction is immediate from the endpoint.
* **At $Q$**, take typical orders and suppose $z(Q)=\mathcal C(Q,\pi)$. Choose an ordinary launch $\tilde y$ at $c$, with the same normalized parameter as $y$, and
$$
                             \tilde y(0)=P-Q+O_b(1) .
$$
  Such an input can be taken in each progression, and it is successful at every large order by TerminalLaunches, Section 4. The signed coordinate $\tilde z=\tilde y-P$ has order $n$, coefficient $c+1$ and input $-Q+O_b(1)$. [TypicalLaunches, Section 4](TypicalLaunches.md) with $B=Q$ gives **exactly**
$$
                                \tilde z(Q)=\mathcal C(Q,\pi)
$$
  at typical orders. Use LocalLaunches, Section 4, for the stated short intervals. The clocks and tags agree because $y-t+c-1\equiv z-t+c\bmod D$. The signed prefix formulas hold up to $Q$ by the chart and nonattainment in TypicalLaunches, or by retention and its positive-side cell estimate. Thus $y$ agrees with a successful ordinary launch at time $Q$. The prefixes $(i-1)P$ and $iP$ now give $X(iP+t)=(i-1)P+\tilde y(t)$ up to the terminal clock, again contradicting the lower bound of PowerLift.

The second use concerns a smaller cut **inside** the current cell. It does not require a success assertion for every possible displacement at the smaller order.

## 4. The two bounds

If $T\ge R+n^4$, the delay in Section 2 with $V=Q$ makes the state small at $Q$. The test (4) keeps the peak below $P$ through time $P$. Its continuing alternative is excluded by Section 3. For the small alternative keep its unrounded endpoint bound $(3+3\Delta)Q+O_b(n)$. Condition (1) requires a peak at least $LQ$ on $z$. By retention on $X$ over the rest of the cell, using the complement below $bP$, such a peak would give $z(P)\ge LQ-o_n(Q)$. This contradicts the unrounded bound, including the case of a negative endpoint.

If $T\ge S+n^4$, the test with $V=R$ starts small by the delay. At typical orders its continuing position at $Q$ is excluded by Section 3. Hence the test at $V=Q$ starts small as well and the same contradiction follows.

For the first deficit bound, before the hit the ordinary launch $y$ must gain $1+e$. Apply [TightSpeed, (1)](TightSpeed.md) at position scale $P$, time scale $Q$ and subdivision depth two. In the available $R+n^4$ clocks this gives
$$
         e+1\le (1+O(\log b/b))Q+3Q/b+o_n(Q),
$$
where the polynomial error is absorbed by taking $n$ sufficiently large at the fixed base. For the second bound use $T<S+n^4$ at subdivision depth three on the same scale $P$. The result is
$$
                  e+1\le(1+O(\log b/b))R+3R/b+o_n(R).
$$
This proves (2). $\square$

## 5. Placing a physical hold near one of two boundaries

Here is a direct use of the same argument with no preceding high cut. Let $4\le d\le b-1$ and let $z$ be an ordinary portion at $c+1$ on $[t_0,dP]$, $0\le t_0\le dP$, from an entry of size $O_b(n)$ in the stated orbit. Assume
$$
     0\le z(t)<dP,\qquad LP\le z(dP)\le(d-2)P .
$$
Then
$$
       t_0<R+n^4\quad\text{at every large order},\qquad
       t_0<S+n^4\quad\text{at typical orders}.                     \tag{5}
$$
Indeed if the state at $P$ is small or absent, remove $P$ in time to obtain coefficient $c$ with a small entry. LinearClasses, Section 1, at $d-1$ cells gives at most $(3+3\Delta)P+O_b(n)$ or $(d-1)P+O_b(n)$, both excluded. A continuing position at $P$ gives a successful launch at $c$ after that same clock shift. If a continuing position at $Q$ occurs at a typical order, the successful comparison of Section 3 applies to $P+z$ from $Q$ onward, since $z<dP\le(b-1)P$. This again gives $z(dP)\ge(d-1)P-O_b(n^3)$. Hence the delay and the two tests of Section 2 prove (5).

In [TwoSlopes, Sections 1–2](../rivers/TwoSlopes.md) restore its notation $P_*=b^h$, $Q_*=P_*/b$, $R_*=P_*/b^2$. At any of its tested indices in $I_1,I_2$ on a failing path, let $q=j+C-c$ and let $t_j$ be the input clock of the one hold. For $t_j\ge(q-1)Q_*$ use the last nonnegative portion after the hold and remove $(q-1)Q_*$ from time. The coefficient is $c+1$, the entry is $O_b(h)$ and the horizon is $dQ_*$ with $d=b-q+1$. The endpoint is $\asymp KQ_*$ with $K=o_b(b)$ and $\Delta=o_b(K)$, and the portion remains below $dQ_*$ as in [PeriodBound, Section 1](../rivers/PeriodBound.md). Apply (5) with $P=Q_*$, $n=h-1$. The entry cannot precede the hold, so
$$
 \begin{array}{ll}
       0\le t_j-(q-1)Q_*< R_*/b+(h-1)^4 &\text{at every large height},\\
       0\le t_j-(q-1)Q_*< R_*/b^2+(h-1)^4 &\text{at typical heights}.
 \end{array}                                                       \tag{6}
$$
On the positive portion preceding this hold the position at $(q-1)Q_*$ is therefore in $[P_*-Q_*,P_*)$. Use TightSpeed at depth two with coefficient $c+1$ from that time to the tentative hit, including the extra update at the hold. With the clock shifted, the horizon is at most $R_*/b+(h-1)^4+1$, so the gain is $O(Q_*/b)$.

On the **preceding** full period starting at $(q-2)Q_*$ the coefficient is $c+2$ and the normalized phase belongs to the orbit just before the hold. Thus [FastPulse](../rivers/FastPulse.md) applies with $m_0=1$ as the terminal width in units of $Q_*$. In particular this part of the first alternative in TwoSlopes also costs a fast loss $\gg b$ at order $h-2$ on that preceding orbit. The other occurrence of a fast loss in TwoSlopes, in its second alternative, uses coefficient $c+3$ instead.

This leaves holds strictly before $(q-1)Q_*$ in the first alternative, where the remaining comparison may already be present at the shifted clock origin. The conclusions do not establish that every hold needs a fast loss.

## 6. The images of large misses even without a final gap

Use the high list and regular transfer $G_n$ of [LargeDeficits](LargeDeficits.md) at $c+1$ with a high threshold at least $LQ$ and at most $0.6P$, for instance that in [ProjectedRecords](ProjectedRecords.md). Write $D_n(p)$ for the canonical miss of incoming tag $p$ at $P$, whose position is $\mathcal C(P,p)$. For a miss $E=[e]$ of tag $p$ with $G_n(E)$ defined, and an absolute constant $A$ large enough, we have
$$
\begin{array}{rl}
 e\ge(1+A\log b/b)Q &\Longrightarrow
                      G_n(E)=D_n(2^Pp),\\
 e\ge(1+A\log b/b)R &\Longrightarrow
                      G_n(E)\in\{D_n(2^Pp),G_n(D_n(p))\}
                      \quad\text{at typical orders}.
\end{array}                                                        \tag{7}
$$
In the second line the second candidate is actually defined at typical orders. This specifies the one or two possible images per tag, whereas the general fraction count in LargeDeficits gives an upper bound without specifying the images.

Indeed follow the signed transfer from $z(0)=-1-e$. Until hitting $P$ it has the ordinary lift $y=P+z$ at $c$ with no lower exit by retention. The gain estimates of Section 4 force the first attainment of zero at $T\ge R+n^4$ or $T\ge S+n^4$ respectively. The first case gives a small cut at $Q$, then the continuing alternative of (4) at $P$ because the successor is high. It is a miss by the peak bounds. The second case permits also $\mathcal C(Q,2^Qp)$ at $Q$. By the signed release of Section 3 the canonical input $D_n(p)$ gives exactly this value at $Q$. Here its initial signed position is $-Q+O_b(n)$, within the fixed relative allowance in TypicalLaunches. Both transfers have stayed below $P$ before this cut.

For completeness, the ordinary $c$ launch from $\mathcal C(Q,2^Qp)=Q-R+O_b(n)$ is successful by TerminalLaunches at the smaller order. From $Q$ until a hit of $P$ by $z$ or clock $P$ it coincides with the continuing $c+1$ trajectory on removing $Q$ from time. On a miss it gives endpoint at least $(b-1)Q-O_b(n^3)$ by PowerLift. Thus the successor of $D_n(p)$ is high. It is in the list since the last nonnegative portion before the outcome has a polynomial entry from the signed transfer. All later steps of the two transfers from their common position at $Q$ agree. This proves (7). $\square$

[The checks](verify_successive_tests.py) cover the matching of both continuing positions, the translated outer and inner clocks and the time windows in (6).
