# A smaller normalized transition interval

Let $\mu_b$ be the uniform distribution on any chosen doubling cycle modulo $D=b-1$, divided by $D$, as in [AllDepthThreshold](AllDepthThreshold.md). For sufficiently large $b$ put
$$
 \begin{aligned}
 R&=\log b,\qquad S=\log R,\qquad U=R^{2/3}S^{1/3},\qquad W=(R/S)^{1/3},\\
 \eta_b&=\exp(-U/30),\qquad h=\lceil10+W/2\rceil .
 \end{aligned}
$$
All logarithms in these definitions are natural. The following estimate is eventually stronger than [ShrinkingMargin](ShrinkingMargin.md), since $U/\sqrt R\to\infty$.

**Theorem.** The full conclusion of [AllDepthThreshold, Section 1](AllDepthThreshold.md) holds with margin $\eta_b$ and exponent $h$, uniformly over the cycle and the height of the target. For the lower comparison the condition is $\delta/b\le\Lambda(\mu_b)-\eta_b$ and for the upper comparison it is $\delta/b\ge\Lambda(\mu_b)+\eta_b$. The starting and phase hypotheses, including those on the initial count in the lower comparison, are unchanged.

## 1. Changing the number of scales

In [ScaleError](ScaleError.md) replace $\varepsilon$ by $\eta_b$ and the number of scales by the $h$ above. Keep
$$
 \tau=\eta_b^2,\qquad N_j=\lfloor b^{1/4}\tau^{3(j-2)}\rfloor,\qquad G=b^{-1/20}.
$$
We verify all estimates that use the old choices. By [DescentTime, (1)](DescentTime.md),
$$
 1+p_{h-2}-q_{h-2}
 \le\exp\big(-(1/24-o(1))U\big)=o(\eta_b).
$$
Indeed $(h-2)^2=(1/4+o(1))W^2$ and $\log(h-2)=(1/3+o(1))S$. This is the only place where the earlier requirement $2^{-(h-2)}=o(\varepsilon)$ was used. The stronger estimate supplies the same sign margins.

Next $UW=R$ and $U=o(R)$, so
$$
 \log N_h=(1/4-1/10+o(1))R,\qquad
 \log\big((\tau/32)^{h+1}\big)=-(1/30+o(1))R .
$$
In particular $N_h\ge b^{0.12}$ and $(\tau/32)^{h+1}\ge100G$ eventually. We still have $N_2\le b^{1/4}$, $N_j/N_{j-1}\le2\tau^3$, $h^2\tau=o(\eta_b)$, $h\tau=o(1)$ and $\tau^{-1}=b^{o(1)}$. Thus (1) of [RotationMargins](RotationMargins.md) applies with the same lower speed bound, and the base-scale discrepancy estimate there is unchanged. In the finite induction of ScaleError the per-period errors remain at most $b^{-0.11}$ with $N_j E_j=o(\tau)$. The velocity and ordering arguments therefore go through with the same constants.

## 2. Returning to arbitrary heights

The initial intermediate strip widths in [ShrinkingMargin, Section 2](ShrinkingMargin.md) are bounded below by $\eta_b/(32\cdot 2^h)=b^{-o(1)}$. The one-period gain still exceeds the possible loss since $b^{-0.11}=o(G\eta_b)$. For the reverse comparison the small-entry allowance is $\eta_b b^h/128$, larger than $(100h+5)b$. At a high carry the recovery cost $O(\eta_b^{-1} b^3)$ remains $o(b^{h-1-1/3})$. The number of periods for the signed restart is $O(1/(G\eta_b))=o(b\eta_b)$. The large-floor inequalities use only $h\ge6$, $h=O(\sqrt{\log b})$ and the displayed power bounds. Thus Sections 2–4 of ShrinkingMargin give the theorem with the new parameters. $\square$

## 3. Physical consequences

In the notation of [SublinearExponent](../rivers/SublinearExponent.md) we obtain
$$
 R_b(e;X)\ll_b H_X^{\,2b\eta_b+5}.
$$
For [BroadRows](../rivers/BroadRows.md), on one prescribed label the fraction covered on the right of every indicated row is at least $1-8\eta_b$ up to integer rounding, and on all labels at once it is at least $17/24-8\eta_b$. The assumptions of [RowRegions](../rivers/RowRegions.md) now leave at most $2b\eta_b+1$ groups undecided. In [NestedCuts](../rivers/NestedCuts.md) and [RowProfile](../rivers/RowProfile.md) the parameter called $\eta$ may be replaced by $\eta_b$, since all the integer margins used there are available and $b\eta_b\to\infty$. These statements concern all sufficiently large radices, with the exponent of the physical row chosen sufficiently large after fixing the radix.

This shrinks the **relative** error on the costs and in the spatial profile. The integer error still tends to infinity. The finite width certificate for the rotation alone cannot remove that error.
