# Looking just before the end of the last fast period

Use [FastPulse](FastPulse.md) with powers $P=b^h$, $Q=P/b$, $R=Q/b$ and on a fixed rotation orbit of size $u$ put $g$ equal to the first exact speed-$b$ coefficient. The coefficient in the ordinary comparison is $a_0\le a\le C+5$, $J=g-a$, with $a_0,C$ as in FastPulse. The base is sufficiently large, the height then sufficiently large at that base. Fix a positive integer $m_0$ independent of the base.

**Lemma (hand argument).** Use any integer $0\le s_0\le J/4$ and take
$$
                          t_*=(b-s_0)R .
$$
In the comparison $x'=F(x)+a-s_b(t)$ consider all paths from clock zero with the prescribed stable phases and
$$
          0\le x(t)<P\quad (0\le t\le t_*),\qquad
                         x(t_*)\ge P-m_0Q .                         \tag{1}
$$
The same loss $Z^f_{h-2}$ as in FastPulse, independent of $a,s_0$, satisfies
$$
                 Z^f_{h-2}\gg b,\qquad \langle Z^f\rangle\le4u       \tag{2}
$$
if any such path occurs, with brackets denoting upper mean in the height for the second inequality. At fixed $a,s_0$, when $\beta\ge\beta_0>0$ the number of distinct endpoints in (1) is
$$
                         O_{\beta_0,m_0}(Z^f_{h-2}/b).               \tag{3}
$$
We only use $s_0=1$ in [WideWraps](WideWraps.md). This permits a hit of $P$ in the last $R$ steps of the original period, without continuing that hit under an artificial rule.

## 1. The starting cell

We recall $J\to\infty$ uniformly with $b$, $J\le0.7b$ and $J/b=\beta+o(1)$ by FastPulse. Write $\theta=1/20$. Exactly as in Section 2 there we must have
$$
                    (J+\theta)Q<x(0)<(J+1)Q+2b .                   \tag{4}
$$
In fact on the last nonnegative portion above $JQ$, at coefficient $g$, the endpoint after subtracting $JQ$ is in $[(b-J-m_0)Q,(b-J)Q)$. From an entry of height at most $\theta Q$ the alternatives of FastPulse, (4), at $d=b-s_0$ exclude this interval. The small bound is $o_b(1)bQ$ and the continuing value is $(b-s_0)Q+O_b(h)$. This proves the lower bound and excludes any later fresh crossing initiating the final portion.

If the starting parameter had a missed record at $g$, the excess would supply a successful start at $g$ by [FastRecords, Section 4](../comparison/FastRecords.md). Continue it as an ordinary path to clock $Q$. By [TightSpeed, (1)](../comparison/TightSpeed.md) at depth two, the gain on these $s_0R$ further clocks is at most
$$
                  (1+O(\log b/b))s_0 Q+3Q/b+o_h(Q).
$$
One can stop at any proposed first crossing of $P$ in this coordinate. Thus at $Q$ the gap is still greater than $Q$, contradicting FastRecords. Consequently the orbit has a hit, and [FastOneUnit](../comparison/FastOneUnit.md) applies after subtracting $(J+1)Q$ in space if the upper bound in (4) fails. It forces the target $(b-J-1)Q$ by $(b-J-1)R$ or with one more step in the bounded miss case. Both fit before $t_*$. This proves (4).

## 2. The same lost component

Use the final nonnegative portion above $(J+1)Q$, with local position $y$, coefficient $g+1$ and horizon $t_*$. It has initial height $O_b(h)$ and endpoint in
$$
                  [(b-J-1-m_0)Q,(b-J-1)Q).
$$
Use the high cuts at $iR$ of FastPulse, Section 1, for the target $iQ$. Their regular transitions use exactly its signed comparison of fixed order. For precision one may extend the ordinary local computation to $bR$ or the first hit of $bQ$, as required for its definition of the partial map. It cannot leave below zero on this extension. Indeed its starting value at $t_*$ is at least $0.2P$ and the reverse bound on the complement below $P$ precludes such a drop at fixed base. All observed cuts occur before the extension.

The first low cut $l$ from index two exists by $b-J$, since otherwise the upper bound on the position would have failed. The number of remaining cells is at least $J-s_0\to\infty$. On removing $lR$ in time and $(l-1)Q$ in position, the continuing alternative would give $(b-s_0-1)Q+O_b(h)$, excluded since $J-s_0\to\infty$. The small alternative gives the same lower bound on $l$ as in FastPulse:
$$
                   b-J-m_0-\rho_b b\le l\le b-J,\qquad
                              \rho_b=o_b(1).
$$
In particular $l\ge b/4$ for large $b$. Hence every terminating component used in this way costs at least $\lfloor b/100\rfloor$ in $Z^f_{h-2}$. This proves (2).

For (3) compare two occurrences of the same last high record at indices $l_1-1,l_2-1$, $l_1\le l_2$. In the coordinates of FastPulse, (8), the endpoints are now
$$
        y_i(t_*)=(l_i-2)Q+w_i,\qquad
                  t_i=(b-s_0-l_i+1)R
$$
with $w_i$ on the same local trajectory at clocks $t_i$. They obey $0\le w_i\le(2+m_0+\rho_b b)Q$. All the intervening clock prefixes in units of $R$ have weight at least $J-s_0\ge3J/4$. This is the only change to the group estimate in FastPulse, Section 4. Indeed the coefficient on any excess over the next $Q$-pivot is at most $g+o(b)-3J/4$. It is below $(\Xi-\beta_0/3)b$ eventually. The same fixed groups of periods and [SpeedFront](../comparison/SpeedFront.md) yield
$$
                w_1-w_2\le Q+o_b(1)(l_2-l_1)Q
$$
for $l_1<l_2$. The endpoints differ by at most $m_0 Q$, hence only $O_{m_0}(1)$ indices are possible per terminating component. At a fixed index the record determines the endpoint. This proves (3). $\square$

The [checks](verify_wide_wraps.py) verify the shortened horizons, shared indices and their clock prefixes. The bound on counts is for one choice of $a,s_0$ at a time.
