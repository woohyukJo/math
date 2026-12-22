# A sufficient repeat before the middle window

Write $P=8^h$, $Q=P/8$, $R=P/64$ and assume $h\ge74$. As in [LeanQuiet](LeanQuiet.md), the second physical block has comparison coefficient $a+2$. For either cycle, a repeat at any input index between $R$ and $Q+1$ inclusive suffices to exclude all repeats in the required interval
$$
 Q+2\le i<2Q+8^{h-8}.
$$

Indeed the [ordering lemmas](../../classification/lean/Classification/OctalRunOrder.lean) show that the input advancing past a repeated row is the small reset. For any proposed later repeat take the [last nonnegative portion](../../classification/lean/Classification/OctalPortion.lean) since that reset. Its initial height is at most $7h+5$, even when it begins at a sign change. It ends at a height of at least $P$.

Up to clock $Q$, remove the prefix $R$ from the clock. The coefficient becomes $a+1$ since $s(R+t)=1+s(t)$ for $0\le t<7R$. The seven-word estimate of [LeanGrid](LeanGrid.md) gives height at most $7R+8^{h-19}$ at $Q$. In the next part remove $Q$ from the original clock. The coefficient is again $a+1$. The large-entry estimate of LeanGrid rules out a hit through local time $Q+8^{h-5}$. If the portion starts at or after $Q$, the same estimate applies directly. This proves [the exclusion](../../classification/lean/Classification/OctalAfterR.lean).

## A lower bound at coefficient four

For an allowed nonnegative comparison at coefficient 4, write $d=4$ on the comparison cycle $(1,2,4)$ and $d=2$ on $(3,6,5)$. If the starting clock is at most $d$, every target $8E$ with $64\mid E$ is reached by time $E+d$.

At a multiple $C$ of 64, a start at least $8C$ by clock $C+d$ can advance to the next target by clock $C+64+d$ if it is on or past clock $C$. The [local estimate](../../classification/lean/Classification/OctalFastLocal.lean) uses a [finite scalar test](../../classification/lean/Classification/OctalFastCheck.lean) in the low digits. Beyond local clock 63 the clock may carry, but subadditivity of the digit sum still gives the required lower inequality.

If the arrival is earlier than $C$, select the highest differing digit of the clock and the quotient of the position by eight. For the corresponding boundary of order $m\ge2$ the reverse coefficient for the deficit is $-11$. A barrier at $-7$ suffices. The [six small-order ranges](../../classification/lean/Classification/OctalFastSmall.lean) cover orders 2 through 73. At larger orders the [sparse pivot proof](../../classification/lean/Classification/OctalFastCeiling.lean) gives a ceiling with enough room for two recovery steps. These bounds imply a [strictly later return](../../classification/lean/Classification/OctalFastWait.lean) by the chosen clock plus two. The [global theorem](../../classification/lean/Classification/OctalFast.lean) follows by induction on remaining time.

## The physical label (1,2,4)

For $a=2$ the preceding results give [a sufficient pair of conditions](../../classification/lean/Classification/OctalFourth.lean) for the second block.

1. The arriving offset $u$ satisfies $8u\le9(7h)$ or $2Q\le u+R+8^{h-17}$.
2. At coefficient 4 with the indicated label, an exact nonnegative comparison entering at any clock with height at most $6Q+R+8^{h-17}$ cannot hit $P$ through clock $R$.

The first alternative of condition 1 gives an [immediate repeat](../../classification/lean/Classification/OctalFront.lean) at clock 0 or 1. Take its reset. In the other alternative take the initial nonnegative comparison by clock 2. Both give eligible heights for condition 2. The speed bound forces a high output by $Q+2$. The delay condition therefore locates the responsible input between $R$ and $Q+1$ as required. The two conditions themselves still need proofs.
