# A full smaller cell is required at the intermediate cuts

Use [CriticalExits](CriticalExits.md), including the **ordered** threshold $a_0$ on the full negative stable cycle. Thus $P=b^h$, $Q=P/b$, $\rho=\omega/2$, $\Delta=C-a_0$, $m_*=\lfloor\rho b/3\rfloor$, $T_l=b^{h+l}$. At an intermediate exit $i>i_0$ put $T=T_{i-1}$, so the terminal clock is $bT=T_i$. The exact nonnegative depth comparison $v$ runs without holds from $T_{i_0}$ through arrival at $T_i$. For $1\le k\le m_*$ set
$$
                        z_k=v(kT)-kQ .
$$
Write
$$
          L_{h-1}= \sqrt{\log(h+1)\log\log(10+\log(h+1))}.
$$
The base is fixed and sufficiently large as in CriticalExits.

**Theorem.** For any $0\le d_h\le (h-1)/2$, the number of different pairs $(i,v(T_i))$ admitting an intermediate exit as in (1) of CriticalExits and satisfying
$$
                   z_k\le Q-Q b^{-d_h}
                    \quad\text{for some }1\le k\le m_*             \tag{1}
$$
on at least one witnessing path is at most
$$
                    O_b\big((1+L_{h-1}+d_h)
                              (\log\log h)^{1/2+o_h(1)}\big) .       \tag{2}
$$
Consequently if there are more than $\ell$ permanent classes on the label at even one fixed drift, at each sufficiently large $h$ and all but $o_b(\sqrt h)$ indices $i_0<i\le\lfloor\lambda\sqrt h\rfloor$ there must be an intermediate exit, and **every** such exit must have
$$
       \boxed{\quad
          Q-Qb^{-\sqrt h/\log\log h}<z_k<\Delta Q+2b
                        \quad (1\le k\le m_*) .\quad}                \tag{3}
$$
In particular when $\Delta=1$ all these states must lie in very narrow intervals near $(k+1)Q$. This is a necessary condition only. The new lower endpoint comes from the crossing test at a smaller power, not from a quantitative estimate on typical starting states.

## 1. Applying the crossing count

Fix one $k$ in (1). With the translated clock and position set
$$
               z(t)=v(kT+t)-kQ,\qquad 0\le t\le(b-k)T .
$$
Use its last nonnegative portion ending at the terminal value. Its endpoint is at least $\rho P-1-kQ>3Q/2$ since $10(\Delta+3)<\rho b$. It must start before clock $h^3$ if not already present at zero. Otherwise it starts at height $O_b(h)$ and the late bound of [GrowthEquivalence](../comparison/GrowthEquivalence.md) on the local clock excludes the large endpoint. The two prefixes have equal weight, and both add exactly on the inputs in question, so this portion has coefficient $a_0$ and the required stable phase.

At clock zero its height satisfies the bound of (1) when the portion starts there. A later crossing has polynomial height even if the right-hand side of (1) is zero. Thus use the single-pivot count (4) of [SurvivorRecursion](../comparison/SurvivorRecursion.md) with exponent $h-1$, time origin the one just specified and gap
$$
                  G=\min(Q/2,Qb^{-d_h}).
$$
These initial heights are at most $Q-G$. The conclusion also holds for the extreme choice $d_h=(h-1)/2$ since $G\ge b^{(h-1)/2}$. Every witness has one of the indicated records by its first hit of $3Q/2$ in these coordinates. The number of possible records is at most
$$
     O_b\big((1+L_{h-1}+d_h)\,N(\lceil4\log_b(h-1)\rceil)\big) .
$$
The bound (2) there on $N$ gives the factor $(\log\log h)^{1/2+o_h(1)}$.

## 2. Why another last power cannot reuse this record

The record includes the local clock of coincidence. If two witnesses use it, their translated comparisons agree from it up to the earlier terminal clock. For $T<T'$ the longer one must therefore reach at least $\rho P-1-kQ$ by $(b-k)T$. As in [CriticalExits, Section 3](CriticalExits.md) its loss from that position by clock $bT$ is $o_h(P)$ since the complement satisfies the reverse estimate uniformly on this range. At $bT$ there is enough height above $(\Delta+1)Q$ to launch the comparison with coefficient $C$ after removing both prefixes. This forces a hold before $(b-k)T'$, a contradiction. For the same $T$ the record simply fixes the endpoint. This gives (2) by summing over $k$, a fixed finite sum at this base.

Take $d_h=\sqrt h/\log\log h$, so the bound is $o_b(\sqrt h)$. The upper endpoints and the necessity of one intermediate exit at each index follow from CriticalExits, Sections 2 and 4. This proves (3). $\square$

The [finite tests](../comparison/verify_survivor_recursion.py) include the translation and the use of the smaller pivot in (1). The argument does not assume that a trajectory follows a fixed phase after an update. Its phase doubles at each ordinary step.
