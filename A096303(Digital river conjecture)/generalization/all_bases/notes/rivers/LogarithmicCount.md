# A logarithmic saving on the excess over the number of phases

Keep $N_e(\mathcal R)$ and $B_{e,k}(\mathcal R)$ of [AllRadixCount](AllRadixCount.md). Write $D=b-1=2^\alpha m$ with $m$ odd, $\ell=|\mathcal R|$, $L=\log b$. For $0<\gamma<1$ and a fixed base, define the nonnegative excess
$$
   X_\gamma(\mathcal R)=
      \left(\sup_{e\ge0}N_e(\mathcal R)-\ell\right)_+
        +\limsup_{k\to\infty}
              \left(\max_{0\le e\le k^\gamma} B_{e,k}(\mathcal R)
                                     -\ell\right)_+ .
$$
All counts are for integer drifts. The two maxima need not use the same drift.

**Theorem (hand argument).** For every sufficiently large base, on each nonzero label,
$$
                X_\gamma(\mathcal R)
                    \ll \frac{\ell}{(1-\gamma)\omega^2 L},           \tag{1}
$$
where $\omega=1-U-a_0/b$ is evaluated on the negative stable lift as in [LinearClasses](LinearClasses.md). The constant is absolute. Over all bases, for each fixed $\gamma$,
$$
                  \boxed{\quad
           \sum_{\mathcal R} X_\gamma(\mathcal R)=o(m/\log b).
                         \quad}                                     \tag{2}
$$
In particular the total number of permanent classes is at most $m+o(m/\log b)$ uniformly in the drift. The same upper bound holds for the total first-exit count for sufficiently large $k$ at the given base and $\gamma$, uniformly over the indicated drifts.

For some $c_\gamma>0$, for **all** labels with $\ell\le c_\gamma(\log b)^{1/5}$ the two counts are at most $\ell$, the latter for sufficiently large $k$. Here and in (1) the lower cutoff on the height can depend on the base. These bounds still permit several permanent classes on one label.

## 1. Counting the orders contributing to a displacement

Fix a minimal rotation orbit of size $u$, with its first exact coefficient $c$. Use the internal allowance and chain lengths
$$
           J=\lfloor b\omega/100\rfloor,\qquad K=\lfloor J/20\rfloor
$$
of LinearClasses. In the single-cell high-record lists at $c+1$ and $c+2$ take the regular partial functions $G_{1,n},G_{2,n}$ and losses $Z_{1,n},Z_{2,n}$ of [QuantitativeImages, (3)](../comparison/QuantitativeImages.md). Each estimate is used only when the coefficient is at most $C$ of [RaisedCoefficient](RaisedCoefficient.md). Write $\langle\cdot\rangle$ for the upper mean in the integer exponent $n$ with $b$ fixed. We claim
$$
                  \langle Z_1\rangle\le u,\qquad
                  \langle Z_2\rangle\ll \frac{b}{L}\frac bJ\,u .     \tag{3}
$$

Here are the details of the change in the second estimate. At the first layer the bound for $Z_1$ is unchanged. Write $B=b^n$ and
$$
      E_n=u+(b/K)Z_{1,n},\qquad
      A_n(\epsilon)=\#\{\text{high misses at }c+1
                             \text{ with deficit at least }\epsilon B\}.
$$
In the union over the shorter horizons of LinearClasses, Section 2, first-layer terminal deficits outside the final high projection cost at most $E_n$. This count is by the last high record and the number of remaining cells, with at most $u$ further shifted deficits from an early low cut. The recurrence for $0<\epsilon\le1$ is
$$
                 A_{n+1}(\epsilon)\le E_n+A_n(b\epsilon).
$$
The second term has the same absolute deficit, now measured in the shorter cell, and is zero for $b\epsilon\ge1$. These facts use only the first layer.

Take $m_0=\lceil C_0 b/L\rceil$ in [ShorterShifts](../comparison/ShorterShifts.md) and use $\epsilon=b^{-m_0-4}/2$. At most $m_0+5$ preceding orders contribute. In particular
$$
                \langle A(\epsilon)\rangle
                  \le(m_0+5)\langle E\rangle
                  \ll (b/L)(b/J)u.                                \tag{4}
$$
The number of shifts in this averaging is fixed before sending the number of exponents to infinity.

At the second layer put $\rho_n=|\operatorname{im}G_{2,n}|$. In a witness at height $n+1$, high cuts two through $K+3$ account for at most $\rho_n-Z_{2,n}$ successors. Otherwise translate at a low cut as in [LinearClasses, Section 2](LinearClasses.md). Outside the $E_n$ data and the projected large misses $A_n(\epsilon)$, the terminal position lies within $b^{-m_0-4}B$ of $(b-1)B$. Indeed restoring the prefixes adds $B$ to the translated deficit. The error of one in the deficit and the $O_b(n)$ endpoint errors of projected hits are absorbed by the other half of the allowance. By ShorterShifts, all such positions give at most $u$ successors under the regular transfer, since a fixed phase gives a fixed first-hit pair before any following record. Thus
$$
             \rho_{n+1}\le \rho_n-Z_{2,n}+E_n+A_n(\epsilon)+u .
$$
Summation with (4) proves (3).

## 2. The explicit bound for every label

The fixed-horizon charge in LinearClasses, Section 3, uses at most
$$
                    2(b/K) Z_{1,n}+(b/K) Z_{2,n}
$$
outcomes on this orbit, omitting unavailable layers. By (3) the upper mean of this contribution is $O((b/L)\omega^{-2}u)$. Summing over the orbits and adding the at most $\ell$ ordinary entries gives
$$
                      \langle |\mathcal S|\rangle
                         \ll (b/L)\omega^{-2}\ell
$$
for the four-block list of [RadixCount](RadixCount.md). Its choice of at least $b/100$ lengths gives the permanent count at most $\ell+O(\ell/(\omega^2 L))$. For the whole finite image use the same list and the band of heights and second child of [LinearExits, Sections 1–2](LinearExits.md). The excess above $\ell$ incurs an additional factor $O(1/(1-\gamma))$, proving (1).

Write $H_\mu=\tfrac12\int\|x\|\,d\mu(x)$ on the normalized negative stable cycle. We have $\omega\gg H_\mu^2$ by [SpeedEnvelope, Section 2](../comparison/SpeedEnvelope.md). A nonzero periodic binary word contains a change of bits, so its orbit includes a point in $[1/4,3/4)$ and $H_\mu\ge1/(8\ell)$. Thus $X_\gamma\ll\ell^5/((1-\gamma)L)$. A nonnegative integer strictly below one is zero. Applying this observation to the two terms in $X_\gamma$ proves the growing-period assertion. The zero label has both bounds by [ZeroExit](ZeroExit.md).

## 3. Relative localization gives the little-oh estimate

Fix $\gamma$ and a positive lower bound on $H_\mu$. Then $\omega$ is bounded away from zero. Repeat the five-block argument of AllRadixCount. For each fixed $0<\delta<1/50$ the interval in (3) there has relative error $\delta$ and center at least a constant times $\sigma=(\log L/L)^{1/3}$. The first low cut in the second layer gives either a terminating chain of length comparable to that center times $b$ in the short range of indices, or a translation to the first layer. Consequently its count (5) and the first-layer count there use at most
$$
             O\left(\delta Z_{2,n}+(1+1/(\delta\sigma))Z_{1,n}\right)
$$
outcomes. Use (3) in place of its earlier loss estimate. The upper mean of the list is now
$$
                   O\left(\ell\left(1+\delta b/L+
                                           1/(\delta\sigma)\right)\right).
$$
All constants here can depend on the fixed lower bound for $H_\mu$, independently of $\delta$. The earlier averaging over lengths and propagation therefore give
$$
 \frac L\ell X_\gamma(\mathcal R)
             \ll_\gamma \delta+\frac Lb(1+1/(\delta\sigma)).
$$
First let the base tend to infinity and then $\delta$ to zero. This proves $X_\gamma=o(\ell/L)$ uniformly subject to the specified lower bound.

When $m\to\infty$, sum this estimate on the cycles with $H_\mu\ge1/128$. On the other nonzero cycles [RadixCount, Section 5](RadixCount.md) gives $\sum\ell/\omega^2\ll m^{2/3}\log^4(2m)=o(m)$. Using (1) there proves (2). For bounded $m$ the growing-period assertion already gives zero, so the two alternatives prove (2) along every sequence of bases. $\square$

The movement and carry identities are tested in [verify_weighted_boost](../comparison/verify_weighted_boost.py). The variable-center and chain inequalities used here are in [verify_relative_front](verify_relative_front.py) and [verify_linear_classes](verify_linear_classes.py).
