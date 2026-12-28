# Success at high initial positions on a second family of exponent intervals

Use a sufficiently large $b$, $D=b-1$, $F(x)=x+s_b(x)$, $s=s_b$ and a nonzero stable cycle modulo $D$ of length $\ell\ge b^{3/4}$. Fix one minimal orbit $\mathcal P$ as in [FastWraps](FastWraps.md). On this orbit let $c$ and $g$ be the first exact coefficients for speeds one and $b$, respectively. Use $a_0,C$ on the full cycle as in [MiddleLaunches](../comparison/MiddleLaunches.md). Set
$$
                          j_0=c-a_0+2,\qquad J=g-c .
$$
We have $j_0=o_b(b)$ and $J/b=\beta+o_b(1)$ with $1/2<\beta=\Xi+\Lambda\le 2/3$.

Take any sufficiently large height $h$ for which FastWraps holds, and **every** integer $r$ in the following intervals:
$$
 \begin{gathered}
      M=b^h,\qquad 0.76b\le k\le0.86b,\quad k\in\mathbb Z,\qquad
                 0\le Dr-Dh-k-kM\le\delta_b M ,\\
                P=b^r,\qquad Q=P/b,\qquad R=P/b^2 .
 \end{gathered}                                                     \tag{1}
$$
At this fixed base these give a set of positive lower logarithmic density in $r$. Indeed even a single allowed $k$ gives disjoint intervals eventually, contributing a sum of $1/r$ bounded below at each such $h$, as in [ExponentBands](ExponentBands.md). The upper natural density of excluded inner heights $h$ is $O(1/b)$ on the given orbit.

Use the ordinary rule
$$
       x'=F(x)+c-s(t),\qquad x-t+c-1\equiv2^t p\bmod D,
                             \quad p\in\mathcal P.                  \tag{2}
$$
Success means an infinite nonnegative continuation of speed one.

**Theorem (hand proof candidate).** At the orders (1) every launch at clock zero in the following interval is successful:
$$
             \boxed{\qquad
                 (J+1)Q\le x(0)\le (b-j_0-1)Q .
                       \qquad}                                     \tag{3}
$$
For each fixed phase these paths have **the same position at $Q$**, of the form $P+O_b(r)$. In fact this equality and success apply whenever $0\le x(0)<P$ and the first attainment $T$ of $P$ without loss of sign satisfies
$$
                            j_0 R\le T\le Q-R .                    \tag{4}
$$
At the same orders the two lower intervals and the additional-clock conclusion of MiddleLaunches hold as well, with their hypotheses on constants and parameters. Their equality is at $P$. The theorem does not claim agreement at $Q$ between the upper and lower intervals.

The interval (3) has length $(1-\beta+o_b(1))P$. The proofs at the two ends of the launch range use different clock lengths. In particular the additional digit cost in the negative part of the signed rule cannot be dropped when using (4).

## 1. Synchronization on a shorter signed clock

Take any fixed $j\ge0$, put $S=P/b^j$, and take any fixed integer $a$ with
$$
                        a+Dj\le 1.24b .                             \tag{5}
$$
At clocks $0\le t<S$ use the signed rule
$$
       z'=z+\sigma_r(z)+a-s(t),\qquad
       \sigma_r(z)=
       \begin{cases}s(z),&0\le z<P,\\
                     Dr-1-s(-1-z),&-P\le z<0 .
       \end{cases}
$$
The normalized phase condition uses $z-t+a-1$ as in (2). Suppose paths are present through $S$ with the same normalized phase and throughout the final $r^2$ inputs have
$$
                    -Dr-o_r(r)\le z\le O_b(r) .                     \tag{6}
$$
All constants and the error bound are fixed for the family of paths. Then their values at $S$ agree.

To prove this put $A_*=\lfloor0.54b\rfloor$, $A_{\min}=\lceil0.52b\rceil$ and write
$$
       Y=kM,\qquad \lambda=Dr-Dh-k-Y,\qquad
       V=b^{r-j-h}-1-v,\quad s(v)=A_*+k-a-Dj,\quad
                             v\bmod b=\lfloor0.04b\rfloor .
$$
By (5) the fixed integer $v$ exists, using digits above the units digit for the excess. The number of FastWraps blocks fits inside the remaining clock, with no unit-digit carry. At prefix $U=V+A_*-A$ and clock $t=UM+i$, $0\le i<M$, we have
$$
             s(U)=D(r-j-h)-s(v)+A_*-A,\qquad
                      Dr-Dh-k+a-s(U)=A .                           \tag{7}
$$
The first such clock $I=VM$ is $S-O_b(r)$, so (6) applies. In fact $z(I)\le O_b(1)$: on the last $r$ clocks before $I$ the costs are $Dr-O_b(\log r)$, so an initial nonnegative string of inputs ends after a bounded number of steps. Each crossing from negative then has size $O_b(\log r)$, and falls back in one step. In the last fixed number of clocks the costs are $Dr-O_b(1)$ by complementation at $S$ and $I=S-(1+v)M$. Thus $w=Y+z$ satisfies
$$
                        -2\delta_b M\le w(I)\le Y+2Dh .
$$

For $0\le w<Y$ use $s(Y-1-w)=k-1+Dh-s(w)$. For $-M\le w<0$ use $s(Y-1-w)=k+s(-1-w)$. For $w\ge Y$ the original state is nonnegative. These identities and (7) give precisely [FastWraps, (1)](FastWraps.md) including the wrap cost $\lambda\equiv-2k\bmod D$. Indeed $Y+a-s(U)=A-\lambda$. The phase $w-i+A-1$ equals $z-t+a-1$ modulo $D$. The shift by $I$ preserves the orbit as $M\mid I$, so FastWraps gives agreement before the end of these blocks, hence through $S$.

When $a<a_0$ the initial range of [MiddleLaunches, (4)](../comparison/MiddleLaunches.md) with this $S$ suffices for (6), including validity of the signed chart throughout. To see this, in $y=-1-z$ the nonnegative side has the increasing-clock formula of [ExponentBands, (4)](ExponentBands.md) with cost $D(r-j)+(a-1+Dj)$ and the negative side has subcritical coefficient $a$. The return argument there and in [InnerRows, Section 1](InnerRows.md) therefore gives a switch before the last fixed fraction and $|z|=O_b(r)$ subsequently. At a switch from nonnegative $z$ to a negative value the new deficit $-1-z$ is at most $D(r-j)+O_b(1)$. On the negative input run it has reverse coefficient $1-a-Dj$ and clock $S-1-t$. By [AnyStride, (2)](../comparison/AnyStride.md) this proves the sharp lower end of (6), even with arbitrarily many switches. If the initial switch is from negative to nonnegative there is no negative run to bound until the next switch. This applies in particular to $a=c+1-Dj$ for $j\ge1$. Thus the whole proof in Sections 2–4 of MiddleLaunches applies at (1).

## 2. The upper interval

Use (4) and remove $P$ from the position after the first hit. The rule on $z=x-P$ is the signed rule above with $a=c+1$ since $s(P+z)=1+\sigma_r(z)$. On the nonnegative portions up to $Q$, remove $j_0R$ in time to get coefficient $c+1-j_0=a_0-1$. The time prefix adds exactly through $Q-1$. The initial or fresh height is $O_b(r)$ and [GrowthEquivalence](../comparison/GrowthEquivalence.md) bounds these portions by $O_b(r)$. On a fall below $P$ the negative bound in (6) follows by the same complement argument with $j=1$. These bounds validate the digit chart and show that the original path stays positive. There are at least $R$ clocks left after the hit. Thus (6) holds. Condition (5) is satisfied since $c/b\le1/5$ and $a+D=c+b$. Hence every path in (4) has the asserted common value at $Q$.

We verify (4) for the entire interval (3). For the lower time bound, if the position is below $(b-j_0-1)Q$ take the final nonnegative excess from a crossing of this pivot before a proposed hit. Otherwise it starts at zero excess. This gives polynomial entry and coefficient $c+b-j_0-1$ in the interior range of [SignedFront](../comparison/SignedFront.md), since $\Xi=1/2+o_b(1)$ and $|c|\le b/5$. Up to clock $j_0R$, successive applications of its upper cell estimate at lengths $R,Q$ bound the peak by $j_0 Q+O_b(r)$, as in [FastWraps, (4)](FastWraps.md). Thus the target $(j_0+1)Q$ is out of reach.

For the other time bound there are two cases.

* If the list at $g$ has a hit, remove $(J+1)Q$ from position until the first attainment of $P$. The rule near the pivot has coefficient $g+1$ with signed order $r-1$ below it. [FastOneUnit](../comparison/FastOneUnit.md) forces the target $(b-J-1)Q$ by $(b-J-1)R+1$, including the extra step for a bounded miss. This is before $Q-R$, with no loss of sign in (2).
* Otherwise remove $JQ$ instead. The new position starts at least at $Q$ on a miss phase at $g$. Its ordinary continuation is successful at speed $b$ by FastRecords. If it has not attained $(b-J)Q$ by $Q-R$, TightSpeed at position scale $P$ and time scale $Q$ bounds the further gain to $Q$ by $O(Q)$, with a constant independent of $b$. This contradicts the uniform lower bound $P-Q$ there. All estimates through attainment use exact addition of the power prefix.

Here and below the symbol TightSpeed refers to [its upper estimate (1)](../comparison/TightSpeed.md). The interval (3) has positive relative length at fixed $b$, and [LocalLaunches](../comparison/LocalLaunches.md) guarantees a successful member on every phase progression in it. Equality at $Q$ proves success throughout (4). $\square$

## 3. A missing range inside a terminating chain

Assume $c+1\le C$. Use the ordinary portions of [TerminalLaunches](../comparison/TerminalLaunches.md) at $c+1$, with cell length $P$ and horizon $dP$, $d\le b$. Write $X$ for the position there. Suppose $0\le X<dP$ through the horizon on the portion in question, with
$$
                               X(dP)\le(d-2)P .
$$
Consider a cut $iP$, $1\le i<d$, at which $X(iP)=iP-1-e$ is a high miss, immediately followed by a high cut at $(i+1)P$. Use a high threshold of $J'Q$ above the preceding position pivot, where
$$
                           3(C-a_0)+10\le J'< b .
$$
A hit by the deadline counts as high. At each order (1), the following alternatives suffice:

1. $e<(j_0+1)Q$.
2. With $v=P-1-e$, one has
$$
            (J+1/20)Q<v<(J+1)Q+2b,\qquad Z^f_{\mathcal P,r-2}\gg b . \tag{8}
$$
Over **all** such cuts, the second alternative outside the first supplies only $O(Z^f_{\mathcal P,r-2}/b)$ different values of the translated state at clock $Q-R$. This is the fast loss at the **outer** order $r-2$, distinct from the inner loss at $h-1$ in FastWraps. No typicality assumption on $r-2$ is made.

To prove this start (2) at $v$ and clock zero. The normalized phase is the cut tag. By the prefix identity [TerminalLaunches, (3)](../comparison/TerminalLaunches.md) this launch is unsuccessful, since success would give a lower endpoint $(d-1)P-O_b(r^3)$ by [PowerLift, (5)](../comparison/PowerLift.md). It stays positive through clock $P$: a drop by a fixed fraction of $P$ is impossible at the fixed base by AnyStride on the complement below $bP$, as in PowerLift, Section 3. This validates the translation on the whole next cell.

Outside the first alternative we have $v\le(b-j_0-1)Q$. There is a first hit of $P$ on the launch by clock $P$, since a high next cut requires attainment even of $P+J'Q$ by then. The lower time bound in Section 2 applies and (4) is impossible, so $T>Q-R$.

In fact $T<Q+r^4$. Otherwise remove $Q$ from time and $P$ from position. All runs of nonnegative excess now have coefficient $c$ with entry $O_b(r)$ at a clock at least $r^4$. Apply [FirstUnitCoefficient, (5)](../comparison/FirstUnitCoefficient.md) at order $r-1$ through time $(b-1)Q$. Their peak is at most $3(c-a_0)Q+O_b(r)$, strictly below $J'Q$. The digit identity is valid until any proposed first attainment of $J'Q$, so this contradicts the next high cut.

It follows that $P-3Q\le x(Q-R)<P$. Indeed through the earlier of $Q$ and $T$ the gain from that clock is at most $(1+O(\log b/b))Q+3Q/b+o_r(Q)$ by TightSpeed at depth two. The next at most $r^4$ updates until the hit contribute $O_b(r^5)=o_r(Q)$. Now [ShortFastPulse](ShortFastPulse.md) with $s_0=1,m_0=3$ gives (8) and the count, using its (4) for the starting position. The remaining continuations are deterministic up to the appropriate horizons. [SuccessiveTests](../comparison/SuccessiveTests.md) subsequently removes the second alternative for consecutive high cuts and proves a smaller deficit bound without restricting to the bands (1). $\square$

The [checks](verify_fast_wraps.py) include (7), both signs near the outer pivot and the clock change used for (8). These conclusions are for the comparison, with no assertion that all physical trajectories enter a prescribed terminal table.
