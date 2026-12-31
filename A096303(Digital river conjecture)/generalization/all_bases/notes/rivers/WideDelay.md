# A delayed height bound for the width-three groups

Keep the exact portions and the phase convention of [TerminalGap](TerminalGap.md).
Write $a=C$ and $d=a-1$. For each of the 29 marked groups the
[roster](../../lean/Classification/General/WideRoster.lean) checks
$43\le b\le127$ and a coefficient lower bound of $a+5$ for slope $b$.
The other numerical input is a uniform linear peak bound below $d$.

**Additional hypothesis.** No line of slope one at coefficient $d$ is
realized on this group, in the sense of [the exact-portion definition](../../lean/Classification/General/LinePortion.lean).
This hypothesis is needed for the second weight. The proof here is conditional.

## Two mass tests

For $0<z<1$ let $S_i(z)=1+z+\cdots+z^{i-1}$ and $S_0=0$.
The [digit-band lemma](../../lean/Classification/General/DigitBand.lean)
at coefficient $A$ has the following form. Suppose the price
$S_b(z)^v z^{c-A}$ is at most $\rho$ for every realized line of
slope $b^v$ at coefficient $c$. If
$$
 \rho (S_j-S_i)< S_b-S_w,
$$
then for all sufficiently large $m$ there is no first hit of $b^{m+1}$
between clocks $ib^m$ and $jb^m$ from an input at most
$wb^m+K(m+1)$ within that interval, for any fixed $K$. Indeed the
normalized mass of the affine allowance tends to zero by
[grid continuity](../../lean/Classification/General/GridContinuity.lean).
Choose a rational number strictly between the line bound and the required
mass ratio. Infinitely many counterexamples would give a realized line
at least that expensive by [BernoulliLines](../../lean/Classification/General/BernoulliLines.lean).

Use the following data, with $z_b=(2^{b+1}+3)/2^{b+2}$.

| $A$ | $z$ | $\rho$ | $(i,j,w)$ |
|---|---|---|---|
| $d$ | $3/4$ | $1$ | $(0,2,2)$ |
| $a-(b-2)$ | $z_b$ | $z_b^{b-2}$ | $(2,b,b-1)$ |

The first strict inequality says $2S_2<S_b$. The second says
$z_b+\cdots+z_b^{b-2}<1$. In particular the small displacement of
$z_b$ above $1/2$ matters. It allows both $z_b S_b(z_b)\ge1$ for the
downward slopes and the strict gap for the final clock interval.
The [two price bounds](../../lean/Classification/General/WidePrice.lean)
use the scalar envelope with a slope-$b$ separation of five.
For the second bound we first price the lines at $a$ and then lower
the reference coefficient by $b-2$. This multiplies every price by
$z_b^{b-2}$. All rational inequalities are checked by kernel reduction.

## One power interval

Let $R=b^k$ and $T=bR$. Suppose the portion enters $[T,bT]$ at
height at most $2R$. We claim it cannot reach height $2T$ on this interval,
once $k$ is large. Stop at the putative first crossing. Only earlier
inputs need to satisfy digit identities.

Up to clock $2T$, removing $T$ from time reduces the coefficient to
$d$. By the first mass test, any crossing of height $T$ must occur
after $2R$ in the new clock. On the final stretch above $T$ remove $R$
from this clock and $T$ from space. Both digit sums decrease by one,
so the coefficient stays $d$. Both time translations preserve membership
in the group. The entering excess is at most $b(k+2)$ by the one-step
bound. The remaining starting clock exceeds $R$, which dominates
any fixed multiple of $(b(k+2)+1)^2$ for large $k$.
The quadratic delay theorem at $d$ now bounds the excess by
$L(b(k+2)+1)$. This proves the [first part](../../lean/Classification/General/WideHalf.lean)
even if the original entry is later than $T$.

Starting at clock $2T$, or at the original entry if later, add
$(b-2)T$ to space. The input digit sum increases by exactly $b-2$
until the crossing. Subtracting $b-2$ from the coefficient also
preserves the phase congruence. The proposed crossing is now a first
hit of $bT$ from at most $(b-1)T+L(b+1)(k+2)$. The second mass test
with $m=k+1$ forbids it. This proves [the step](../../lean/Classification/General/WideStep.lean).

## Arbitrary delayed entry

There is a constant $U$ such that every exact portion at $a$ on this
group satisfies
$$
 U(F+1)^2\le t_0\le t_1\le b^{k+1},\quad x(t_0)\le F
 \quad\Longrightarrow\quad x(t_1)<2b^k.
$$
Take $U=b^{N+2}+b^2+1$ with $N$ a threshold for the step.
This prevents entry at the finitely many smaller powers. If entry is
in $[T,bT]$, the choice $U\ge b^2$ ensures $F\le T/b$.
Otherwise apply the bound at the preceding power and use the output
as the next input. [The induction](../../lean/Classification/General/WideDelay.lean)
does not require a clock boundary at entry.

## Use at the penultimate and first cuts

The [common descent](../../lean/Classification/General/OrdinaryExit.lean)
allows an excess bound $Wb^k+L(F+1)$ up to clock $b^{k+1}$, with
$0\le W\le2$. At the penultimate cut there is only one cell $Q=b^k$
of time left. The bound on the excess is therefore
$Wb^{k-1}+O(k)$, strictly less than $Q$ even after adding the cubic
deficit allowance. This is the only change needed in the predecessor
argument of [TerminalGap](TerminalGap.md). At the first cut the extra
term can reach $WQ$.

For the wide groups we can take $W=2$ and $L=0$. With common early
exit and the unit-line exclusion above, [wide_split](../../lean/Classification/General/WideExit.lean)
gives the sharper alternative
$$
 x(nQ)\le3Q \quad\text{or}\quad x(nQ)\ge nQ-3(b-1)(k+1)/2.
$$
The large alternative needs no extra cell of slack. The comparison
does not by itself establish early exit or exclude a unit line.
