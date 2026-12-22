# The coefficient-four delay and the small input at coefficient five

Write $P=8^h$, $Q=P/8$, $R=P/64$, $L=P/512$, and $s=s_8$. On physical label $(1,2,4)$ the residue $i+1-x_i-c\bmod 7$ belongs to that cycle. Consider nonnegative paths with
$$
 x_{i+1}+s(i)=x_i+s(x_i)+c.
$$
The following estimates allow any starting clock in the indicated interval.

* For $h\ge74$ and $c=4$, a path starting at height at most $6Q+R+8^{h-17}$ stays below $P$ through clock $R$. See [Quartic.delay](../../classification/lean/Classification/Quartic/Certified.lean).
* For $h\ge80$ and $c=3$, a path starting at height at most $4L+8^{h-17}$ stays below $6Q+R$ through clock $6Q$. See [Fifth.lowBranch](../../classification/lean/Classification/OctalFifthLow.lean) with the certified data.

## Cell prices

Use the good cells of [LeanCell](LeanCell.md) of width 4096 with $\rho=13/14$, $\Lambda=\sum_{d=0}^7\rho^d$ and $w(i)=\rho^{s(i)}$. Lean clears denominators. The fee for a good cell $A$ is $2180000w(A)$. Each endpoint of a step at time $i$ receives $5000w(i)$. If the output passes the entire cell and another $k$ cells from below, goodness gives $s(A)-s(i)\ge4096(1+k)-60\ge192+10k$. Since $2180000\rho^{192}<2$ and $2\rho^{10}<1$, all skipped cells together cost at most $4w(i)$. This gives $10004w(i)$ in the [passage estimate](../../classification/lean/Classification/Quartic/Passage.lean).

For $i=64J+t$, write $b=4+s(A)-s(J)$ and $v=b-s(t)$. The [integer calculation](../../classification/lean/Classification/Quartic/Data.lean) credits $\lfloor5000\rho^{4-v}\rfloor$ per endpoint in cell units. The entering step pays for its output. Retaining the phase restriction on the first partial word sharpens the upper envelope. The entry offset is at most $56+v$. For $v\ge87$ the entry alone pays the fee. For $v<-27$ the offset is at most 28, which has zero required credit. See the [entry argument](../../classification/lean/Classification/Quartic/Step.lean).

The schedule has 275 entries at spacing 15 and 188 distinct levels below the fee. The [initial](../../classification/lean/Classification/Quartic/Start.lean) and [full](../../classification/lean/Classification/Quartic/Full.lean) word checks use kernel reduction. An [independent generator](verify_octal_quartic.py) uses forward clocks and complementary residues $3,5,6$ to regenerate both packed integers.

For the first result put $k=h-6$. The cells with indices in $[49\cdot8^k+8^{k-12},64\cdot8^k)$ must all be crossed. The [mass bound](../../classification/lean/Classification/Quartic/Weight.lean) retains at least $997/1000$ of the original aligned interval's weight including the loss on the left. The [strict comparison](../../classification/lean/Classification/Quartic/Delay.lean) reduces to
$$
 \frac{997}{1000}\,2180000\left(\rho^6+\rho^7-\frac{\rho^6}{\Lambda}\right)
 >10004\Lambda^3.
$$
The ratio is about $1.003476$. All comparisons in the proof are integral.

## The second application

First exclude attainment of $R$ through $L/4+8^{h-8}$. Remove $L$ from position on the final excursion above $L$. Until the target the digit sum drops by one, giving coefficient four on the excess. [Quartic.smallDelay](../../classification/lean/Classification/Quartic/Small.lean) applies the same prices from $3L$ to $7L$ with the starting allowance.

1. The [delayed peak](../../classification/lean/Classification/OctalTruncatedPeak.lean) bounds the position through clock $L$ by $R+8^{h-22}$. Remove $R$ from position and $L$ from the clock. The seven intervals of [LeanGrid](LeanGrid.md) give a bound of $R+7L+8^{h-20}$ through $R$.
2. Remove $R$ from both coordinates. A [15-step grid path](../../classification/lean/Classification/OctalShortEntry.lean) keeps the excess below $7R$ through another $R+8^{h-6}$ clocks. Thus the position stays below $Q$ through $2R+8^{h-6}$. The second delayed peak gives $Q+8^{h-21}$ through $Q$. The [grid verifier](verify_octal_grid.py) regenerates the path.
3. Remove $Q$ from both coordinates. The [five remaining intervals](../../classification/lean/Classification/OctalFifthSteps.lean) give the strict bound through $6Q$.

In the first block at coefficient five, remove $2Q$ from the clock to obtain coefficient three. The [output theorem](../../classification/lean/Classification/OctalFiveOutput.lean) yields the input bound of [LeanSides](LeanSides.md) if either every state at $2Q$ has signed height at most $4L+8^{h-17}$ or a repetition occurs on $[2Q,P)$. In the second case use the advancing state after a repeat. Later resets and fresh nonnegative entries are small enough to restart the comparison.

[GateBound.fromRemaining](../../classification/lean/Classification/OctalRemaining.lean) assumes this disjunction for every admissible entry at all sufficiently large placement levels. It also assumes both conditions for $(3,6,5)$ from LeanSides. These hypotheses remain open in this reduction.
