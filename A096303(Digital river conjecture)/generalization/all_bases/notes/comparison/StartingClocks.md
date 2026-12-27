# Early and late starting clocks one above the threshold

Keep the hypotheses and notation of [OneAboveExits](../rivers/OneAboveExits.md) with $b$ fixed and sufficiently large. Write $D=b-1$, $s=s_b$, $P=b^h$, $Q=P/b$, $T_i=b^{h+i}$,
$$
        i_0=\lceil10\log_b(h+2)\rceil,\qquad
        J=\lfloor\lambda\sqrt h\rfloor,\qquad
                          0<\lambda<\sqrt{2/D}.
$$
On the full negative stable cycle use the ordered threshold $a_0$ and the raised coefficient $C$, with $\Delta=C-a_0$, $\rho=\omega/2$ from [CriticalExits](../rivers/CriticalExits.md). Fix $2\le d\le b-1$. We count pairs $(i,x(dT_i))$ from **arbitrary** starting clocks $t_0$ of
$$
       x'=x+s(x)+a_0+1-s(t),\qquad x-t+a_0\bmod D\in\mathcal P .    \tag{1}
$$
Here $\mathcal P$ is the full cycle, with the phases in doubling order. Require $i_0\le i\le J$, $0\le x<P$ throughout including the terminal clock, and
$$
                             x(dT_i)\ge \rho P/2 .                   \tag{2}
$$
The start may be different for each pair.

**Theorem.** Let $100\log_b(h+2)\le r\le h/3$. For starting heights at most $h^2$, each of the two time ranges
$$
                t_0\le b^r,\qquad t_0\ge P b^{-r}                  \tag{3}
$$
accounts for at most
$$
                 O_b\big(r(\log\log h)^{1/2+o(1)}+(\log h)^4\big)    \tag{4}
$$
pairs. The early result holds at every sufficiently large height. The late result holds after excluding at most $H^{1/2+o(1)}$ heights through $H$. Thus we can take $r=\sqrt h/\log\log h$ and get $o_b(\sqrt h)$ pairs. The exceptional set of indices already accounts for the union over all allowed starts.

A second early bound applies to larger starting heights. For any fixed nonnegative integer $p$, replace the coefficient in (1) by $a_0+p$, using the associated phase rule. For starting heights and clocks at most $b^s$ with $10\log_b(h+2)\le s\le h/10$ the number of pairs is
$$
                              O_{b,p}(s^{p+3}).                     \tag{5}
$$
This version holds at all sufficiently large heights. In (5) the letter $s$ in an exponent is a size parameter.

## 1. A shared record determines the index

Suppose two of the paths for a fixed coefficient agree at one clock up to the earlier of their terminal clocks. They then agree through that earlier endpoint. At a common index the endpoints are equal. For $i<i'$, the longer path must have reached $\rho P/2$ at $dT_i$. By time $bT_i$ its loss can be only $o_h(P)$ by the reverse bound in CriticalExits, Section 3, using that the path stays in $[0,P)$. The bounded coefficient change by $p$ leaves the strict margin in that bound unchanged.

At $bT_i$ subtract the time prefix $bT_i$ and the position prefix $(\Delta+1)Q$. The excess starts above $2b$ and has coefficient $C+p$ up to its next target $(b-\Delta-1)Q$. This target is forced by its clock by [RaisedCoefficient, Section 2](../rivers/RaisedCoefficient.md), including the monotone cost bound for a fixed increase by $p$. We take the base sufficiently large for that increase. There is time since $bT_i+P<dT_{i'}$. This contradicts staying below $P$. Thus one record consisting of an absolute clock and state accounts for at most one pair in the count.

## 2. A polynomial bound from the clock digits

For (5) round $s$ up to an integer $l$. Put $Y=b^{l+1}$ and $U=b^{4l}$. Every path counted must reach $2Y$ by $U$. Otherwise during the last $b^{l+2}$ inputs the clock cost is at least $D(3l-2)$, while the height costs are at most $D(l+2)$. The steps would decrease by at least one throughout that string, which is longer than the available height. These inputs and the endpoint precede (2).

Let $t_1$ be the first hit of $2Y$, and take the last nonnegative portion of $x-Y$ ending there. It enters at height $O_b(l)$ by the digit bound. Until the hit its coefficient is $a_0+p+1$ with the prescribed cycle. Mark every clock of weight at most $p+2$. As in [SparseClocks, Section 2](../rivers/SparseClocks.md), on the open gap between consecutive marks the left clock prefix adds exactly and has weight $p+2$. Upon removing that prefix, the coefficient becomes $a_0-1$. The upper bound of [GrowthEquivalence](GrowthEquivalence.md) keeps the excess at $O_b(l)$ there, including the output at the next mark. This uses the full cycle, so arbitrary backward rotations after subtraction are allowed.

Consequently there must be a mark after or at the entry and at or before $t_1$, with excess $O_b(l)$ at the first such mark. Otherwise the peak would not reach $Y$. There are $O_{b,p}(l^{p+2})$ marks through $U$, giving (5) by Section 1. This proof also counts continuations on paths reaching $2Y$ earlier when they are required to stay below $P$ until (2).

## 3. Locating the first substantial increase

Return to (1) and $x(t_0)\le h^2$. Let $t_*$ be the first clock reaching $h^6$, so $t_*\le dT_i$. Take $S=b^l$ with $S<t_*\le bS$, using the preceding interval at a power. When $S\ge b^{\lceil50\log_b(h+2)\rceil}$, we claim at most $(\log\log h)^{1/2+o(1)}$ records are needed per $l$. Indeed $S\le T_i$ since $d<b$. The path is present through at least $2S$, or through $bS$ when $S<T_i$. On $[S,bS)$ the translated clock $t-S$ gives precisely the ordinary coefficient $a_0$.

If present at $S$ the path has height below $h^6$. Otherwise the initial clock must satisfy $t_0-S<h^5$. A later clock and the floor $h^2$ give peak $O_b(h^2)$ by [GrowthEquivalence, (3)](GrowthEquivalence.md), excluding $t_*$. Put $a'=\lceil7\log_b(h+2)\rceil$. The translated trajectory through clock $b^{5a'}<S$ is a survivor from clock and height at most $b^{a'}$. By [SurvivorRecursion, (2)](SurvivorRecursion.md), the record at absolute clock $S+b^{5a'}$ gives the claimed count. It need not precede $t_*$, but it precedes (2). For smaller $S$ the initial clock is at most $bS\le b^{\lceil50\log_b(h+2)\rceil}$, so (5) at $p=1$ costs $O_b((\log h)^4)$ in total.

In the early range of (3), $t_*$ cannot exceed $b^{\lceil r\rceil+1}$. If it did, the last $b^{\lceil7\log_b(h+2)\rceil}$ steps before that power would all decrease by at least one by the same complement argument as in Section 2. Hence $O(r)$ powers suffice.

In the late range of (3) we have $l\ge h-r-1$. If $l\ge h+\lceil C_0 L_h\rceil$, with $C_0,L_h$ the constant and factor of [LifetimeWindows](LifetimeWindows.md) at polynomial allowance $h^7$, the translated comparison at $a_0$ must hit $P$ or become negative through local clock $S$. This is impossible. Thus outside those exceptional heights there are again just $O(r)$ possibilities. Applying Section 1 to all the records proves (4). $\square$

The [tests](verify_starting_clocks.py) cover the mark decomposition, adjacent clock powers, and the record times. See [TwoAboveExits](../rivers/TwoAboveExits.md) for the use of the initial and last sign changes.
