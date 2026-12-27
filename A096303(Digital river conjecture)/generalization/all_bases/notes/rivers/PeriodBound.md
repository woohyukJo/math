# A period bound for every label at every sufficiently large base

Let $b-1=D=2^\alpha m$ with $m$ odd. For every integer $e\ge0$ take
$$
              T_e(x)=x+s_b(x)+e,\qquad x\ge0,\quad x+e>0 .
$$
Two starts meet when they visit the same integer, with different numbers of steps allowed. A label $\mathcal R$ is a cycle of doubling modulo $m$, and a start belongs to the cycle of $x+e$. Write $N_e(\mathcal R)$ for the number of meeting classes on this label and $\ell=|\mathcal R|$.

**Theorem (hand proof).** For every sufficiently large integer base, on every label and simultaneously for all drifts,
$$
                   \boxed{\qquad
              N_e(\mathcal R)\le\ell,\qquad
                     \sum_{\mathcal R}N_e(\mathcal R)\le m .
                       \qquad}                                     \tag{1}
$$
For every sufficiently large $k$ at this base and $0\le e\le k^{1/1000}$, the number of distinct first offsets at $b^k$ from all permitted starts below $b^{k-1}$ on the label is also at most $\ell$. The bounds at the fixed base are simultaneous over its finitely many labels.

The earlier [absolute additive estimate](ConstantExcess.md) left open an excess on periods comparable with $b$. Here the count on each label has no additive error. The theorem does **not** assign classes injectively to the phases of particular starts. A single orbit can visit every phase on its label. The conjectured number of classes on a label is one, which can be much smaller than (1). No numerical base cutoff or Lean verification is given here.

## 1. The terminal lists and two ways to charge a failure

Use a nonzero label, its negative stable lift modulo $D$, and the notation of [RecordRuns](RecordRuns.md). It splits into $g$ minimal rotation orbits of size $u=\ell/g$ under a sufficiently high power-of-$b$ number of doublings. They are cyclically indexed so that one doubling takes orbit $r-1$ to $r$. Write
$$
 P=b^h,\qquad Q=P/b,\qquad R=Q/b,\qquad L=\log b.
$$
The ordered upper threshold on the whole lift is $a_0$, the raised coefficient is $C$ and $\Delta=C-a_0$ as in [RaisedCoefficient](RaisedCoefficient.md). The first **unit** coefficient on orbit $r$ is $c_r$. The first coefficient at **speed $b$**, used only inside [FastPulse](FastPulse.md), is a different number.

Use
$$
 \begin{split}
   \omega&=1-U-a_0/b,\quad J_*=\lfloor b\omega/(4000L)\rfloor,\\
   \sigma_0&=(\log L/L)^{1/3}/1000,\qquad
                     N=\lfloor b^{1-8\sigma_0}\rfloor
 \end{split}
$$
from [ExponentialGrid](ExponentialGrid.md) and [SimultaneousCoverage](SimultaneousCoverage.md). In particular
$$
    \Delta=o(N),\qquad N=o(J_*),\qquad J_*\gg b/L^3,
                  \qquad b^{3/4}=o(N).
$$
Take terminal coefficient $A=C$ except for the change in Section 4. The other choice is used only when every orbit is active, meaning that it has an early record at $c_r$. In that case it is
$$
                         A=\min(C,2+\max_r c_r).                    \tag{2}
$$

Run the blocks of length $P^2$ with local drifts $P-Dh-A-j$, reading the indices $j=N,\ldots,0$ in decreasing order. The initial offset at block $N$ can be any stable entrance on the label up to $P+Dh+2b$. Success means arrival at a terminal record of the table at $A$, hence at one of at most $\ell$ first offsets after block zero. For $A=C$ these are early hits by [RankIntervals, Section 1](RankIntervals.md). For (2) use the signed table of [LowerTerminal, Sections 2–4](../comparison/LowerTerminal.md), allowing also bounded misses. The table and the set of possible terminal offsets are fixed by the base, label and height, independently of the entering position.

Suppose some entrance fails this procedure. For $4\le j\le N$ we use the following consequences of RecordRuns and LowerTerminal:
$$
 \begin{gathered}
          J_*Q\le w_j\le0.8P,\qquad
        q=j+v_r,\quad v_r=A-c_r>0,\quad k_r=\min(2,v_r),\\
                     (q-k_r)Q<t_j<qQ .                             \tag{3}
 \end{gathered}
$$
Here $w_j$ is terminal depth, hence input depth in block $j-1$, $t_j$ is the input clock of the unique hold in block $j$, and $r$ is its orbit **after** the hold. During a hold the physical step is taken, $P$ is subtracted from the tentative depth and the clock stays fixed. A block that fails to reach the table has an unaccepted entrance down through index two. In particular block $j-1$ also has a single hold. In chronological order the indices $r$ advance by one modulo $g$.

For precision about the allowances, at $A=C$ use RecordRuns, (5), with $J_*$ from ExponentialGrid. We only need $N+\Delta+5<J_*$. At (2) the same proof uses the two entrance intervals and the delayed comparison of LowerTerminal. Its upper exclusions for entries up to $J_*Q+o_h(P)$ follow from ExponentialGrid since $a_0\le A\le C$. The left offset allowance has width $(b+A+2-\lceil b/2\rceil-8)Q+3Dh/2$, exceeding $0.2P$. This proves the bounds on $w_j$ from the next unaccepted entrance. The upper clock bound at $qQ$ follows from the small-or-continuing dichotomy at $c_r$. For the lower bound use the launch at $A$ when $v_r\le2$ and the signed bound at $c_r+2$ otherwise. At $A=C$ an orbit in a failed run is active by RecordRuns, so the latter bound is available even without assuming activity elsewhere. Before the hold, the depth stays nonnegative, since a fresh polynomial entry would be unable to reach $P$ by this time by ExponentialGrid.

We split the event at $T=(q-2)Q$. The last nonnegative portion after the hold has fresh entry $O_b(h)$, and a post-hold depth may also be negative for a while. We take the depth on arrival at a cut, before a hold exactly there.

**First alternative.** Either $t_j\ge(q-1)Q$, or $t_j<(q-1)Q$ and the depth at $(q-1)Q$ is at most $JR$, for an internal allowance $J$ specified below. Then there is a terminal nonnegative portion with entry at most $JR$, coefficient $c_r+1$, horizon $dQ$ and endpoint $w_j$, where
$$
                                 d=b-q+1.
$$
Indeed subtract $(q-1)Q$ from time after the hold, taking the portion from this cut or from a later crossing. At a hold exactly at the cut use the small reset. If the terminal portion had already hit $dQ$, its loss to the deadline would have been $o_h(P)$ by complementation below $P$ as in [HalfCell, Section 3](HalfCell.md), contradicting (3). The orbit is $r$.

**Second alternative.** Otherwise $v_r\ge2$ and
$$
                 T<t_j<T+3R,\qquad P-4Q\le y_j(T)<P,               \tag{4}
$$
where $y_j$ is the depth before the hold. For the first assertion use [ResetWindows, Section 1](ResetWindows.md) with reference $A$. More explicitly a start at or after $T+3R$ would allow removing this prefix from time, leaving coefficient $c_r-1$ on the last nonnegative portion through $(q-1)Q$. Its peak is at most $(2+3\Delta)R+O_b(h)$ by [FirstUnitCoefficient, (6)](../comparison/FirstUnitCoefficient.md), or the subcritical bound if $c_r=a_0$. Both choices of $J$ below exceed $3+3\Delta$. This contradicts the second alternative. For the bound on $y_j(T)$ use [TightSpeed, (1)](../comparison/TightSpeed.md) with subdivision depth two on the nonnegative portion starting at $T$, including the tentative output of the hit. Its coefficient is $c_r+2$. At most $3R+1$ clocks give gain at most $(3+o_b(1))Q$ after taking height large. This proves (4).

On $[T-Q,T]$ remove $T-Q$ from time. There has been no hold on this entire interval. The coefficient is **$c_r+3$**, independent of $j$, and the rotation orbit is **$r-1$**, since the one hold advances the orbit. Thus (4) is precisely the setting of FastPulse with $M=4$. In particular
$$
                           Z^f_{r-1,h-2}\ge\lfloor b/100\rfloor,   \tag{5}
$$
with upper mean at most $4u$. When $\beta=\Xi+\Lambda\ge1/2$, the set $\mathcal V_h(r)$ of possible values $y_j(T)$ in (4), **over all indices $j$ using this orbit and all failing paths**, satisfies
$$
                   \langle|\mathcal V(r)|\rangle\ll u/b .           \tag{6}
$$
The constants in (6) are absolute. This use of an entire short terminal interval of length $4Q$ accounts for the second layer through a first-layer loss at the faster speed.

## 2. The first alternative has a unit-speed cost

Use the first-layer partial function at $c_r+1$ as in HalfCell, Section 2, with mesh $Q$ and high-miss threshold $JQ/b=JR$. Write
$$
           Z^s_{r,h-1}=|\mathcal H_{1,h-1}|-
                            |\operatorname{im}G_{1,h-1}^{K_s}|.
$$
Set this loss to zero if $c_r+1>C$. We need two choices, used separately:
$$
 \begin{array}{c|c|c}
  J & K_s & \text{required lower bound on }w_j\\ \hline
  J_* &\lfloor J_*/3\rfloor& J_*Q\\
  \lfloor0.504b\rfloor&\lfloor0.502b\rfloor&0.506P .
 \end{array}                                                        \tag{7}
$$
The second choice is used only at $\ell\ge b^{3/4}$. In both cases
$$
            \langle Z^s_r\rangle\le u,\qquad
      \text{first alternative with the stated bound}\ \Longrightarrow\
                             Z^s_{r,h-1}\ge K_s .                  \tag{8}
$$
For the second row this is (2)–(3) of [ExceptionalPhases](ExceptionalPhases.md): $d=b-o(b)$ and the upper bound $w_j\le(d-3)Q$ holds. For the first row apply the identical argument at $J_*$, as in HalfCell. We give the reason that the larger-than-polynomial entry does not change the charge. The first cell from an entry at most $JR$ gives excess at most $(2+3\Delta)R+O_b(h)$ by [LinearClasses, Section 1](LinearClasses.md). Its only time exclusion is for four smaller periods, available at $J_*$ by ExponentialGrid, and in the second row by the fixed margin of HalfCell. The next excess is $O_b(h)$ and projection applies from cut three. At a low cut $a$ between three and $K_s+3$, translate by $aQ$ in time and $(a-1)Q$ in position. The comparison at $c_r$ gives original terminal position at most $(a+2+3\Delta)Q+O_b(h)$ or at $(d-1)Q+O_b(h)$, both impossible by (3) and (7). All cuts in this range are high and some later cut is low. The terminating chain costs at least $K_s$ records, proving (8). The mean bound counts the single-cell lists from their original polynomial entries. This proof does not require $v_r=1$.

## 3. Small orbits

First suppose $g\ge L^6$ or $\ell<b^{3/4}$. Use $A=C$ and the first row of (7). Choose a set of cyclic orbit indices meeting every string of $N-3$ consecutive indices. If $g\le N-3$ take one. Otherwise take indices spaced $N-3$ apart with the last gap at most $N-3$. This requires at most $1+g/(N-3)$ indices.

On any failure at least one chosen index occurs in (3). It costs either (5) on its predecessor orbit or (8) on the chosen orbit. By nonnegativity, summation and the two mean bounds, the upper density of such heights is
$$
               O\left(\frac{u+\ell/(N-3)}{J_*}\right)=o(1).
$$
Indeed $u\le b/L^6$ or $u<b^{3/4}$ in the two cases and $N\gg b^{3/4}$. This proves coverage by the early table outside a set of vanishing upper density, with no gap condition.

## 4. Large orbits and reuse of the same last fast position

Suppose $g<L^6$ and $\ell\ge b^{3/4}$. If some orbit is inactive, every sufficiently large height succeeds at $C$ by RecordRuns since each run visits it. Otherwise use (2). By LowerTerminal, (6), adjacent coefficients satisfy $c_r\le c_{r+1}+3$, so
$$
                  0\le v_r\le 3g+2\quad\text{for all }r .
$$
By [HalfCell, Section 1](HalfCell.md), $U=1/2+o(1)$ and $C/b\le-0.007$. In particular $\beta\ge0.507-o(1)$ by $\Xi\ge1-U$ and $\Lambda=-C/b+o(1)$. We use the second row of (7).

Fix **one** orbit $r$. Fix any positive integer $m_1$ and distinct real numbers
$$
                         0<\eta_1<\cdots<\eta_{m_1}<10^{-4}.
$$
Every failure visits $r$ at indices $j$ within $g+1$ of $b^{\eta_l}$, one for each $l$, since $g<L^6$ and $b^{\eta_{m_1}}=o(N)$. All selected indices exceed four for large bases. The scale in (3) for the **following** hold in block $j-1$ is $j-1+O(g)$ in units of $Q$. Accordingly
$$
                         w_j/P=\beta(1-\eta_l)+o(1).                \tag{9}
$$
Indeed start the comparison of block $j-1$ at depth $w_j$, at coefficient $A+j-1$. Its initial fraction is bounded away from one by (3). The tentative passage has time $t_{j-1}+1$ and $\log_b((t_{j-1}+1)/Q)=\eta_l+o(1)$. Apply [PassageExponent, (2)](../comparison/PassageExponent.md), which includes equality when a passage by $P$ is given. The measures here approach length measure by [GroupSpeed](../comparison/GroupSpeed.md) so the moment hypothesis holds, and $(A+j-1)/b+\Lambda=o(1)$. The exponent is interior, giving (9) by inversion. The errors are simultaneous for the finitely many prescribed exponents.

In particular all these $w_j$ exceed $0.506P$. If $Z^s_{r,h-1}<K_s$, every selected occurrence must therefore use (4). We claim their $m_1$ values at the cut $T=(j+v_r-2)Q$ are pairwise distinct. This is where the exact count in (6) is needed.

Suppose two had the same value. Subtract the respective $T$ from time. The initial depth is the same and the coefficient in both is $c_r+2$. The ordinary tentative rule before a hold is identical, and after the common hold the physical signed rules still agree. Indeed on the negative side the update uses $s(i+1)$, and the removed time prefix adds exactly through the last input except possibly at the final carry. That input is positive on the shorter path, since its endpoint exceeds $0.506P$ and a fresh entry or a single gain is $O_b(h)$. Both paths thus agree up to the earlier of the translated deadlines $(b-j-v_r+2)Q$.

The additional interval on the longer path is after the unique hold. Its depth can lose at most $o_h(P)$ there by [AnyStride](../comparison/AnyStride.md) on its complement below $P$, so it remains positive. It can gain at most $Q+O_b(h)$. Indeed use the least multiple of $Q$ at or above the earlier endpoint, whose digit weight is at most $0.8b+1$ by (3). On excesses remove the earlier time prefix of weight $b-o(b)$. The remaining time digits add exactly, and the coefficient is at most
$$
                    c_r+2+0.8b+1-(b-o(b))<a_0 .
$$
The subcritical upper peak bound of [GrowthEquivalence](../comparison/GrowthEquivalence.md) from any fresh crossing gives the claimed gain. Consequently the two normalized endpoints differ by at most $1/b+o_h(1)$. This contradicts the fixed separation in (9), proving the claim.

Every failed height therefore costs $K_s$ in the fixed slow loss or at least $m_1$ distinct members of $\mathcal V_h(r)$. Its upper density is bounded by
$$
                       \frac{u}{K_s}+O\left(\frac{u}{b m_1}\right).
$$
For each fixed $m_1$ this holds for all sufficiently large bases. The constant in the second term is independent of $m_1$ by (6). Let $m_1$ tend to infinity **after** taking the upper limit in the base. The bound becomes $u/\lfloor0.502b\rfloor+o(1)$. In all cases $u<b/2$ by HalfCell, Section 1. Thus the lower density of successful heights is at least $1/500$ for all sufficiently large bases, since $1-0.5/0.502>1/500$.

## 5. First offsets and permanent classes

For every successful height $h$ put $J_h=P+Dh-A$. For any positive $a\le P/2$ with $k_h=(J_h-a)/D$ integral the natural rank $R(a,k_h)$ of [NaturalRanks](NaturalRanks.md) is at most $\ell$. In fact the last block of width $P^2$ before $b^{k_h}$ has effective drift $P-Dh-A$. Reading backwards its preceding $N+1$ blocks have coefficients $A+1,\ldots,A+N+1$, since the prefix ends in maximal digits and $N+1<b$. Every natural start below $J_h$ reaches the prescribed list with stable phase and offset at most $P+Dh+2b$ by the preceding jump bound. The last block sends them to at most $\ell$ first offsets. We may also choose $a$ near $P/3$ in its allowed progression, tending to infinity. The finite transfer in [ExitCertificate](ExitCertificate.md) then gives (1) at every fixed external drift.

For the first offsets take $\gamma=1/1000$. The density lower bound is greater than $\gamma$, so [SaturatedRanks, Section 3](SaturatedRanks.md) gives the finite conclusion. To spell out the choice, for every sufficiently large $k$ there is a successful height between $\gamma_2\log_b k$ and $\gamma_3\log_b k$ for fixed $\gamma<\gamma_2<\gamma_3/500$ and $\gamma_3<1$. Use the preceding $a$ near $P/3$. For $0\le e\le k^\gamma$ we have $e+1<a$ and
$$
             k_h+a-e-1\le k-1\le \psi^{a-e-1}(k_h),
                \qquad \psi(v)=v+\lfloor (b^v+1)/D\rfloor .
$$
Indeed $a,k_h$ are comparable with $P$ and $P=o(k)$, while $k_h\gg k^{\gamma_2}$ ensures even one application of $\psi$ is sufficient eventually. The first child of size $b^{k-1}$ supplies natural entries at the second child at drift $e+1$, so propagation of the natural rank proves the assertion. For the zero label the same conclusion follows from [ZeroExit](ZeroExit.md). Summing uses $\sum\ell=m$. $\square$

The [finite checks](verify_period_bound.py) test the time origins on the two sides of a hold, reuse at different deadlines, and the two counting margins. The selection of large-base exponents and the conclusion about all heights are hand arguments.
