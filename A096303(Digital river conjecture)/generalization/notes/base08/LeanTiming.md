# From the gap at twice the first eighth to a single lag estimate

Write $P=8^h$, $Q=P/8$, $R=P/64$, $L=P/512$ and $I=Q+2R$. We work with the first block on physical label $(1,2,4)$ at coefficient five. The goal from [LeanHigh](LeanHigh.md) is to exclude
$$
 4L+8^{h-17}<w_{2Q}<6L-35(h-2).
$$
Here $w$ denotes the signed position variable. An input index may occur more than once. The argument uses any state at $2Q$ in the displayed interval. It applies at $h\ge80$ with the sparse-clock recovery hypothesis already proved for all sufficiently large $h$.

## A necessary repeat

A state in the gap forces a repeat with input index
$$
 I\le k<I+8^{h-8}.
$$
To see this, suppose first that no row in $[I,2Q)$ repeats. A nonnegative state is available at $I+t$ with $t\le2$. If the signed state is initially negative and recovery requires two steps, the recovered value is at least ten. The digit sum of $I+u$ is $3+s_8(u)$ for $0\le u<6R$. The [aligned lower comparison](../../classification/lean/Classification/OctalTimingReach.lean) at coefficient two therefore reaches $6R$ by $2Q$. [Retention](../../classification/lean/Classification/OctalTimingHold.lean) gives at least $5R$ at $2Q$. This contradicts the upper endpoint of the gap. If the observed state at $2Q$ and the path endpoint differ, a repeat at that row would force the advancing input to be small. The observed gap state is already an advancing input and exceeds the reset bound, so the two endpoints agree.

Conversely, a repeat at or after $I+8^{h-8}$ but before $2Q$ leaves a last nonnegative portion with initial height at most $7h+5$. The [eight-digit prefix estimate](../../classification/lean/Classification/OctalTimingLate.lean) gives weight at least four for each clock prefix remaining in this interval. The coefficient after removing the prefix is at most one, so the long floor bound gives $w_{2Q}\le4L$. This proves the [repeat restriction](../../classification/lean/Classification/OctalTimingForce.lean).

## Bounds one eighth earlier

Remove the clock prefix $Q$. The [coefficient-four price calculation](../../classification/lean/Classification/Quartic/Timing.lean) proves that a nonnegative path starting at most at $4Q$ cannot reach $P$ through local clock $2R+8^{h-8}$. It charges the four position prefixes $4,5,6,7$ using [LeanQuartic](LeanQuartic.md). In particular no earlier repeat in $[Q,I)$ can precede the required repeat. A height at $Q$ of at least $6Q-35h$ would force exactly such an [earlier repeat](../../classification/lean/Classification/OctalTimingHigh.lean). Starting at or below $4Q$ is also impossible. We obtain the [strict bounds](../../classification/lean/Classification/OctalTimingBounds.lean)
$$
 4Q<w_Q<6Q-35h .
$$

## The remaining lag estimate

On the last uninterrupted nonnegative portion ending at $Q$ remove $R$ from the clock. Its rule is now
$$
 x_{t+1}+s_8(t)=x_t+s_8(x_t)+4,\qquad t-3-x_t\bmod7\in\{1,2,4\}.
$$
Tracing the portion [back to the boundary](../../classification/lean/Classification/OctalTimingPortion.lean) gives either a start at local clock zero or an entry of height at most $7h+5$. It suffices to consider this portion alone. The time of any earlier repeat before $Q$ need not be localized.

For each nonnegative multiple $C\le R$ of 64, any present height at least $8C$ by time $C+2$ would force height at least $48R$ at $7R$. The [proof](../../classification/lean/Classification/OctalTimingFast.lean) uses the speed-eight comparison, then retention or a bound for two extra steps. This contradicts $w_Q<6Q$. Taking $C=0$ excludes a start at clocks zero through two.

For $m=h-2$, the remaining hypothesis **Lag** says that a path starting at most at $7m+19$ with all these crossings excluded through $R=8^m$ ends at most at $7R$ at that clock. The statement is for paths present at $R$. If the initial clock is later, its entry is already below $7R$.

Finally remove $R$ once more from time. The [18-step grid estimate](../../classification/lean/Classification/OctalLagPeak.lean) gives a peak strictly below $28R$ from height at most $7R$ over seven words of length $R$ at coefficient three, for $m\ge70$. Only six words are needed here. The [independent integer search](verify_octal_grid.py) uses a search ratio of $202/200$ and verifies every exact inequality. Thus $w_Q<28R<4Q$, a contradiction.

[Timing.fromLag](../../classification/lean/Classification/OctalTimingLag.lean) assumes Lag for all sufficiently large orders and the two conditions for $(3,6,5)$ in [LeanSides](LeanSides.md). The [hand induction](EightLag.md) for Lag has yet to be formalized at this stage.
