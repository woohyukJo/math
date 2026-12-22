# The large fifth-block input in base eight

Let $P=8^h$, $Q=P/8$, $R=P/64$ and $L=P/512$. At coefficient five on physical label $(1,2,4)$, for $h\ge80$, a signed state
$$
 w_{2Q}\ge6L-35(h-2)
$$
forces a repeat at an input in $[2Q,5Q)$. This is [GateBound.highAtTwo](../../classification/lean/Classification/OctalHighGap.lean). Removing the initial clock prefix $2Q$ leaves the nonnegative rule
$$
 x_{i+1}+s(i)=x_i+s(x_i)+3,\qquad i-2-x_i\bmod7\in\{1,2,4\},
$$
where $s=s_8$. We construct a path reaching $P$ by local clock $3Q$. Truncation at the first hit gives the asserted repeat in the signed process.

## An induction with a variable error bound

Call $x$ near $B$ at scale $D=8^m$ if some nonnegative integers $V,S$ satisfy
$$
 B\le x+1+V,\qquad V<D,\qquad s(z)\le S\ (0\le z\le V),\qquad V+9S<63m.
$$
The definition includes every $x\ge B$ for positive $m$. It records precisely the information used to recover from a fall below $6D$. For $m\ge74$, the condition $6D\le x+35(m+1)$ suffices. Use $V=35(m+1)$ and $S=7\lfloor m/4\rfloor$.

**Claim.** For $m\ge3$, from a clock-zero input near $6D$ at scale $D$, the comparison attains $16D$ by $3D$.

At $m=3$ the budget implies $x\ge2883$. The [kernel calculation](../../classification/lean/Classification/OctalHighBase.lean) reuses the residue-restricted lower bound of [LeanSides](LeanSides.md) with target 8192. The [independent calculation](verify_eight_fifth.py) uses complementary phases $3,5,6$. Its first hits take respectively 962, 963 and 962 steps, compared with 10753 at the larger starting scale in [EightFifth](EightFifth.md).

The induction uses an extra interval after the first hit. Starting with $16D$ attained by $3D$, the [two-step recovery](../../classification/lean/Classification/OctalEarlyTransfer.lean) at the pair $(3D,16D)$ gives at least $16D$ at a clock from $3D$ to $3D+2$. The [coefficient-two comparison](../../classification/lean/Classification/OctalHighLocal.lean) reaches $21D$ by $8D$. In this comparison the clock origin is moved to the positive position boundary, so the aligned lower bound also applies when recovery takes two steps.

For the step from $D$ to $8D$ start near $48D$ at scale $8D$. The [recovery argument](../../classification/lean/Classification/OctalHighStart.lean) reaches $48D$ in at most nine steps. Each step still below the target decreases the deficit by at least $7(m+1)-S$. The excess now has coefficient nine, and [Speed.twice](../../classification/lean/Classification/OctalDoubleSpeed.lean) gives $64D$ by $2D$. Recover at $(2D,64D)$ and apply coefficient two to reach $70D$ by $8D$.

At exactly $8D$ the [retention argument](../../classification/lean/Classification/OctalHighHold.lean) yields a state near $70D$ at scale $D$. The same argument applies at $14D$ and $21D$. All three multipliers $q$ have $s(q)=7$ and $s(q-1)=6$, so the same reverse bound works.

Remove $64D$ from position and $8D$ from time. The two digit sums lost are equal. The smaller claim with its extra interval gives enough to reach $84D$ by $16D$, stopping the translated path at the first attainment of the required $20D$ excess. At clock $16D$ the [wider retention bound](../../classification/lean/Classification/OctalEarlyHold.lean) gives at least $83D$. This is above $80D$, the threshold for a [coefficient-four launch](../../classification/lean/Classification/OctalHighQuick.lean) to $128D$ by $24D$. This proves the [induction step](../../classification/lean/Classification/OctalHighRaise.lean). The extra interval avoids the separate two-step reverse estimate at $(16D,80D)$.

## Return to the original scale

Apply the claim and the extra interval at $D=L$. Retain a state near $21L$ at clock $R$, hence above $2R$. Coefficient four gives $Q$ by $2R$. Recover there and use coefficient two to reach $14R$ by $Q$. Retain a state near $14R$ at clock $Q$. The [translated claim](../../classification/lean/Classification/OctalHighCopy.lean) with $D=R$ now gives at least $27R$ at $2Q$. This exceeds $3Q$, so coefficient four gives $P$ by $3Q$ as required.

Together with [LeanQuartic](LeanQuartic.md), this leaves only the following open interval to exclude at clock $2Q$ on the first label.
$$
 4L+8^{h-17}<w_{2Q}<6L-35(h-2).
$$
The conditional theorem [GateBound.fromGap](../../classification/lean/Classification/OctalHighGap.lean) assumes this exclusion for all sufficiently large placements and the two hypotheses for $(3,6,5)$ in [LeanSides](LeanSides.md). The timing and lag arguments in [EightMeeting](EightMeeting.md) are still needed to discharge the exclusion.
