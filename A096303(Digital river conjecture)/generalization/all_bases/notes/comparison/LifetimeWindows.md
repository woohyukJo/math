# Comparing many heights by the first negative clock

Let $b\ge4$ be fixed and $a$ the ordered upper threshold on a fixed admissible phase set as in [SurvivorRecursion](SurvivorRecursion.md). Take the exact ordinary comparison with increasing unit clock
$$
                 x(t+1)=x(t)+s_b(x(t))+a-s_b(t).                  \tag{1}
$$
Use the phase condition there. Stop at the first negative output. We call its clock the lifetime, with value infinity when there is no such output. It is the clock itself, not the number of steps since entry.

Set
$$
 P=b^h,\qquad E(v)=\sqrt{v\log\log(10+v)},\qquad
 L_h=E(\log(h+2)),\qquad S_h=b^{h+\lceil C L_h\rceil} .
$$
Here $C$ is a sufficiently large constant at the fixed base. The distinction between $L_h$ and $E(h)$ is important.

**Theorem.** Fix any $0<\epsilon<1$. For all but $H^{1/2+o(1)}$ integers $H\le h\le 2H$, every start at clock and height at most $P^{1-\epsilon}$ either reaches $P$ by $S_h$ or gives a negative output by $S_h$. More precisely, the exceptional heights in this interval are contained in
$$
                (\log H)^{1/2+o(1)}
$$
integer intervals of length $O_b(E(H))$. For a fixed polynomial allowance $h^A$ in both variables the number of intervals may be replaced by $(\log\log H)^{1/2+o(1)}$.

There is also a version with a variable gap in digit length. Take a positive integer $g\le H/2$ with $g\ge C_1 E(H)$ for a sufficiently large fixed $C_1$. With both allowances $b^{h-g}$, the exceptional count in $[H,2H]$ is
$$
                  O_b\big((H/g) E(H)(\log H)^{1/2+o(1)}\big).      \tag{2}
$$
In particular the conclusion holds on a set of density one with $g=\lceil h^{1/2+\delta}\rceil$ for fixed $0<\delta<1/2$. It gives a short stopping test at typical heights. Neither alternative is asserted for every large height, and a successful passage at one height need not give infinite survival.

## 1. A finite interval for the lifetime

Suppose a path stays nonnegative and below $P$ through $S_h$. Its entire continuation up to the first negative output has peak at most $bP+O_b(h)$. Indeed use [GrowthEquivalence, (2)](GrowthEquivalence.md) with spatial power $b^{h+1}$ and clock $S_h$. The gap in space exceeds $(h+1)^3$. The gap in the exponents is enough by [AdaptivePrefixes, Section 4](AdaptivePrefixes.md) or SurvivorRecursion, Section 1.

In particular, the path cannot survive through $b^{h+\lceil C' E(h)\rceil}$ for a sufficiently large constant $C'$. Apply the no-restart conclusion of [SquareRootReturn, Section 4](SquareRootReturn.md) with ceiling $b^{h+2}$, using the improved lengths of AdaptivePrefixes. Its final segment fits strictly after $S_h$ by increasing $C'$. Thus the lifetime $t_-$ satisfies
$$
                    h<\log_b t_-\le h+C'E(h)+1 .                   \tag{3}
$$
This argument uses the ordinary trajectory only. It does not extend a rule at a negative input.

## 2. One set of records across a range of heights

Take (2) first. Split $[H,2H]$ into at most $O(H/g)$ consecutive groups of at most $\lfloor g/4\rfloor$ integers. For one group with least value $h_0$, put
$$
              r=h_0-\lfloor g/2\rfloor,\qquad Q=b^r .
$$
All starting clocks and heights are at most $Q/b$ for large $H$. Each path witnessing a failure in this group must reach $3Q/2$ before $b^{h_0}$. Indeed if not, apply the same no-restart comparison, now with ceiling $b^{r+1}$. Its terminal segment ending at $b^{h_0}$ starts after $Q$, since $h_0-r$ dominates the required overhead by the choice of $C_1$. Such a path is present throughout this segment and cannot stay below the ceiling through its final clock.

Use [SurvivorRecursion, (4)](SurvivorRecursion.md) with pivot $Q$ and gap $Q/2$. The clocks and exact states of at most
$$
                O_b\big((1+L_r)N(\lceil4\log_b r\rceil)\big)
                              \le(\log H)^{1/2+o(1)}
$$
records suffice to determine the later continuations of **all** the failures in this group. The last inequality uses (2) of that note. One record specifies one lifetime, since (1) has no dependence on the tested $h$. By (3) that lifetime covers at most one interval of $O_b(E(H))$ heights. This proves (2). Taking $g$ a small fixed positive fraction of $H$ gives the first assertion.

For starting heights and clocks at most $h^A$ take $r=\lceil\log_b((2H)^A+1)\rceil$. All failures survive through $b^{5r}$, simultaneously over the entire interval. Their states at that clock number at most $N(r)\le(\log\log H)^{1/2+o(1)}$. Now apply (3) exactly as before.

For example if $g=\lceil h^{1/2+\delta}\rceil$, use the smallest such $g$ in each dyadic interval in (2). The exceptional count through $H$ is $O_b(H^{1-\delta+o(1)})$. All versions permit a fixed finite union over parameters at a given base. The argument counts possible positions at common clocks. It uses no equidistribution of initial values.

See [OneAboveExits](../rivers/OneAboveExits.md) for the physical consequence and [the checks](verify_lifetime_windows.py) for the interval count and common-record calculation.
