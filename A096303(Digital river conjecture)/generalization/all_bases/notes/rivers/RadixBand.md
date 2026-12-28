# A common exit and a phase test over a band of bases

**Status.** Hand proof candidate with finite integer certificates. It uses an orbit-dependent width in the proof of [VariableHeights](VariableHeights.md). Together with the earlier tests this proves the meeting criterion on 730 of the 742 nonzero labels for $128\le b\le256$. The remaining twelve labels are listed below and treated in [FullBand](FullBand.md). No computation of a finite initial segment of a physical river is used to infer its infinite behavior.

Write $D=b-1=2^\alpha m$ with $m$ odd. Use $T_e(x)=x+s_b(x)+e$ for fixed $e\ge0$, $x\ge0$, $x+e>0$. The label of a start is the doubling cycle of $x+e\bmod m$. Representatives and tests below refer to the **negative** stable lift modulo $D$, with representatives divisible by $2^\alpha$.

**Theorem.** For every base $128\le b\le256$ and all permitted starts outside the following exceptions,
$$
  \exists u,v\ge0:\ T_e^u(x)=T_e^v(y)
       \quad\Longleftrightarrow\quad
  \exists k\ge0:\ x+e\equiv2^k(y+e)\pmod m .                       \tag{1}
$$
The possible exceptions concern the reverse implication on a common label only.

| Base | Least representative on the negative stable lift |
|---:|:---|
| 128 | 63 |
| 132 | 1 |
| 136 | 9, 63 |
| 141 | 20 |
| 142 | 47 |
| 144 | 11 |
| 147 | 2, 6 |
| 166 | 11 |
| 256 | 1, 127 |

In particular (1) holds without a label restriction on the other 120 bases. Necessity follows by reduction modulo $m$, and the zero label is covered by [AlignedZero](../../../zero_cycle/notes/AlignedZero.md).

## 1. A width depending on the incoming orbit

Here is the general criterion, valid for any $b\ge128$. Use the rotation orbits $\mathcal P_i$ of [LaunchRectangles](LaunchRectangles.md), the exact finite-peak thresholds $c_i$, the first coefficients $g_i$ for speed $b$, and $c=\min_i c_i$. Suppose there are certified integers $c_-,C,g_-$ with
$$
  c_-\le c\le\max_i c_i\le C\le\lceil b/3\rceil,\qquad
  c_-+D-1\ge\lceil b/2\rceil+8,\qquad
             g_-\le g_i\le c_-+0.60b                              \tag{2}
$$
and common early exit at $C$ on the whole cycle. For an integer $N\ge1$ put $D_0=C-c_-$ and $U=D_0+N+1$. Require
$$
 \begin{gathered}
      U+D_0+4\le b,\qquad 0<r<1,\qquad
           L_r r^{g_--C}\le1,\quad L_r=\sum_{i=0}^D r^i,\\
                       r^{-U}+r^{b-D_0}<1+r^2 .                    \tag{3}
 \end{gathered}
$$
Then any failure on this label requires **$N$ consecutive failed passage tests** in the sense of [BackwardPhases, Section 1](BackwardPhases.md), including all arithmetic conditions (4) of VariableHeights. The statement concerns the tests on the orbits preceding the physical holds. The phase tested for a zero lead is one more index back.

If $C=c$ use LaunchRectangles with width one. Otherwise (3) implies the width-one numerical test there. In particular [UnitWeights](../comparison/UnitWeights.md) gives the first unit coefficients $a_i\in[c_i,C]$ and the supported terminal lists. Put $m_i=a_i-c_i$. We use
$$
         W_i=\begin{cases}1&m_i=0,\\m_i+2&m_i>0.\end{cases}
$$
The right entrance with width $W_i$ will be used **only** on orbit $i$. This distinction permits the exponent two in (3) even when $D_0$ is much larger.

We verify the two places in VariableHeights affected by the change. The elementary bounds (5) there still hold. In particular $r^{-U}<2$ and $g_--C>2U$ since $L_r>4$. Also $U<0.139b$ by (2)–(3).

## 2. A delayed launch at the first unit line

At coefficient $a_i$, $r$ gives the unit bound on mass increments on this orbit. Indeed the exponent-zero terms in the line estimate of [BernoulliLines](../comparison/BernoulliLines.md) have coefficients at least $a_i$. Negative exponents contribute at most $r^{-m_i}/L_r<1$ since $m_i<U$. For exponent one use $L_r r^{g_i-a_i}\le1$, and the higher exponents obey the stronger bound of [WeightedBridge, Section 2](WeightedBridge.md). Thus at coefficient $a_i-1$ the same bound has factor $r$.

For $m_i>0$ the proof of the delayed estimate of UnitWeights, (4), needs only one new first-cell inequality, in its notation
$$
                V_r((m_i+1)/b)+r V_r(m_i/b)<1 .
$$
Equivalently $r^{-m_i}+r^{b-m_i-1}<2$. In fact by (3) this sum is less than
$$
    r^2(1+r^2-r^{b-m_i})+r^{b-m_i-1}
       \le r^2+r^4+(1-r^3)r=r^2+r<2 .
$$
This excludes a hit of $T$ by a fixed positive time margin past the first $m_i T/b$ clocks on $[T,2T]$. On a fresh excess remove this time prefix in addition to the initial $T$ in time and space. The resulting delayed coefficient is $c_i$. The rest of UnitWeights, Section 3, uses $L_y y^{m_i}=1$ and the same unit support available here, since $m_i<g_i-a_i$. It gives the delayed peak $(m_i+1-\epsilon)S$ through $bS$ with some $\epsilon>0$. For $m_i=0$ use ExactFloor directly.

Only the terminal alternative (8) of UnitWeights **from polynomial entries** is needed here. In its cap proof through a cell of size $S$, from a vanishing initial fraction the displayed first mass bound there can simply be replaced by $V_r((m_i+1)/b)<1$. Projection gives a continuing record or a delayed crossing of the first pivot exactly as there. The low terminal bound is $W_iQ+O_b(h)$, where $P=b^h$ and $Q=P/b$. This gives the two alternatives at a last hold at or after $(j+C-a_i)Q$, with $i$ its post-hold orbit. A high outcome gives the original left entrance. In the low case the resulting right entrance has precisely this same orbit, since there is no further hold and the clock change by $P$ preserves it. A negative last input already gives a small left entrance.

## 3. The upper test in the next block

Use the allowances of LaunchRectangles, (9), with $D_0$ on the left and $W_i$ on the right. We need to preclude a hit of $P$ by $(D_0+j)Q+h^3$ at $C+j$, from height at most $W_iQ+o(P)$ on orbit $i$, for $1\le j\le N+1$. At this coefficient the mass increment factor is at most $r^{a_i-C-j}\le r^{m_i-D_0-j}$. Such a hit would therefore require
$$
       1-r^b \le 1-r^{W_i}+r^{m_i-D_0-j}-r^{m_i},
       \qquad
              r^{-U}+r^{b-m_i}\ge 1+r^{W_i-m_i}.
$$
But $W_i-m_i\le2$ and $m_i\le D_0$, contradicting (3). The same test holds on a fresh entry after any reset. The rejection uses the cost at the actual unit coefficient on the incoming orbit, so the extra width in Section 2 is paid for by the corresponding factor $r^{m_i}$.

This proves the upper exclusion in the entrance propagation, including the case of a right entrance in block two. For the late linear estimate after the stated time the translated coefficient is $c_-\le c_i$. At equality use the delayed bound. The early terminal list at $C$, the left entries and the last two blocks use only the original width-one test or the preceding exclusion. The remaining proof of VariableHeights applies with $D_0$ enlarging the left allowance and $c_-$ in place of $c$ in the two observation margins and in the strictly subcritical estimate. When using (9) there, translate by $q=j+C-a_i$, so $b-q\ge D_0+3$ by the first inequality of (3). The argument with the last reset, the short interval of placements, and the simultaneous choice of height in Sections 2–6 there makes no further use of the right widths. This proves the general criterion.

## 4. The finite hypotheses for (1)

For each of the 742 cycles the following checks use only integer or rational certificates.

1. [DigitWitness](../comparison/DigitWitness.md) supplies $c_-$, an upper bound on every $c_i$, and a common $C$ with early exit on the entire cycle. The lower bound uses the third clock digit where available.
2. [OrderedCharge](../comparison/OrderedCharge.md) supplies $g_-$, retaining at least six by PhaseCharge. For the upper bound use $g_i\le L+3$, where $L$ is the largest representative below $D/2$. Indeed [AdjacentFast, Section 1](../comparison/AdjacentFast.md) gives actual passage at that coefficient from a fixed start. The resulting near hits on arbitrarily high powers imply the bound by FastLines. These estimates verify (2) on **all** cycles.
3. The [inverse test](verify_radix_band.c) reads all the phases in each orbit by (2) of BackwardPhases. A surviving coefficient must allow the same one of the two choices $\gamma,\gamma+1$ throughout its orbit. We test $\gamma\in[g_-,L+2]$ subject to the single-step restrictions of BinaryReturns. The maximum inverse list size allowed in this search is 64. A larger list is **kept as possible**, so a storage cutoff cannot rule out a coefficient. The horizons used are at most $80b<b^2$. All arguments of the inverse calculation are below $b^4$ by the bound used there with $80b$ in place of $40b$.
4. Find a sufficient $N$ by the greedy test in BackwardPhases from every starting index. If a whole circular run is possible, two laps must also be possible. Thus if the greatest test length is $k<2G$, with $G$ the number of orbits, take $N=\min(G,k+1)$. The check confirms this strict bound at every label. No circular assumption is used for shorter runs.
5. The [combination test](verify_radix_band.py) checks all inequalities in (3) with rational powers. A floating point proposal is only used to locate $r$. The count by $N=1,\ldots,8$ before the weight check is $577,66,28,31,16,14,1,9$. For 730 cycles the inequalities hold, giving (1). The other twelve fail the chosen sufficient weight check and no failure of coalescence is inferred. $\square$

To reproduce the calculation, compile the three C99 sources with optimization. Save the standard output of [verify_ordered_charge.c](../comparison/verify_ordered_charge.c) and [verify_digit_witness.c](../comparison/verify_digit_witness.c) as plain ASCII files. Run the Python combination test with these files in order and the path to the compiled inverse test as the third argument. Its inventory check requires all the cycles. The two individual notes include additional checks on the comparisons and their constants.
