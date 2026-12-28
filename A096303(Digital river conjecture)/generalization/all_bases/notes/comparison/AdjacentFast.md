# Neighboring fast coefficients required by an exceptional path

**Status.** Hand argument for every $b\ge128$ under the physical entrance hypotheses below. We use the projected comparison of [MeshTracking](MeshTracking.md) **at the next orbit** and an orbit-specific version of the counting barrier in [ZeroLeadRows](../rivers/ZeroLeadRows.md).

Put $D=b-1$, $s=s_b$, $F(x)=x+s(x)$. On a nonzero stable doubling cycle let $\sigma$ denote doubling and let $L$ denote its largest representative below $D/2$. Write $\mathcal P_j$ for the minimal rotation orbits, numbered so that $\sigma\mathcal P_j=\mathcal P_{j+1}$. Write $g_j$ for the first exact line coefficient at speed $b$ on $\mathcal P_j$. Phases at coefficient $a$ use $x-t+a-1\bmod D$.

## 1. A barrier using the largest low representative

We have $D/4\le L<D/2$ by the occurrence of the digit pair $01$ in the binary period. At every
$$
              L+3\le a\le\lceil b/2\rceil+8
$$
an ordinary clock-zero launch on this cycle reaches each sufficiently large target $E=q b^n$, $1\le q\le b$, by $E/b+1$ without loss of sign. A miss at $E/b$ has bounded deficit.

Use [TwoStates, (5)](TwoStates.md) as in ZeroLeadRows. Write the phase as $d_t$, let $\epsilon_t=\lfloor2d_t/D\rfloor$ and use the integer count
$$
 x(t)=bt+b-a+d_t+D m_t,\qquad
        k_t=\lfloor(b-a+d_t-m_t)/b\rfloor,\qquad
        \lfloor x(t)/b\rfloor=t+m_t+k_t.
$$
Maintain $m_t\ge-2$ outside carry recoveries. At entry this holds by nonnegativity. When $x(t)<bt$ and $m_t\ge-2$, one has $k_t\le\epsilon_t$, using $d_t+2\le L+2<a$ for low digits. Thus the count does not decrease by TwoStates, (5). When the quotient equals $t$, $m_t\ge-1$ and the next count is $2m_t+\epsilon_t\ge-2$.

At a higher quotient use the watched level $V$ and order $l=\nu_b(V)$ of [FastBand, Section 4](FastBand.md). A fall enters with deficit $z=V-1-x$ at most $K-D-a-2$, $K=Dl$, hence $l\ge2$. The reverse coefficient is $-D-a$. For $l\le b/4$, the digit sum through $K$ is at most $D+\lfloor b/4\rfloor$, so the deficit never increases. At $V/b+1$ a remaining deficit gives excess at least
$$
                  K+a-2-F(z)\ge2a-\lfloor b/4\rfloor>0 .
$$

For $l>b/4$ put $j=\lceil\log_b K\rceil$, $W=b^{j-1}$. Choose a pivot $Z\in[K,1.51K]$ with $s(Z)\le2D/3+2$. For $K\le1.5 W$ take $\lceil1.5b\rceil W/b$, for $1.5W<K\le2W$ take $2W$, and otherwise round up to a multiple of $W$ if the multiplier is at most $2D/3+2$. If it is larger, use $bW$. In the last case $K>(2D/3+1)W$. On the excess the upper cost is at least $D+a-s(Z)\ge7D/12+1$, with fresh entry at most $Dj$. For $j\le6$ this preserves the ceiling $6b+\lfloor b/2\rfloor$ as in MeshTracking. For $j\ge7$ use $3bDj$ by [SpeedB](SpeedB.md). In both cases the allowance is less than $0.21K$, giving peak below $1.75K$.

On this larger floor $s(z)\le0.08K$. For $l\le37$ use $1.75K<b^2$, and for $l\ge38$ use $1.75bl<b^{0.08l-1}$. Thus a negative excess at $V/b+1$ leaves deficit at most $0.83K$. The next update gives excess at least $0.09K+a-3>2b$, restoring the line. A nonnegative excess at $V/b+1$ already gives $m\ge-2$ by integrality and $a>3$. These recoveries keep the state positive, and $E-V\ge b^l$ provides room before the target clock. The count suffices for positivity outside the recoveries from clock two, with the first steps positive directly. At the deadline the count bounds the deficit, then the digit sum below $E$ repairs it in one step. This proves the barrier.

## 2. Delaying an actual hit

Suppose $\mathcal P_{j+1}$ has a hit on its stabilized list at $g_{j+1}=a$, and $6\le a\le L$. Then on $\mathcal P_j$ **every** sufficiently large clock-zero launch at coefficient $a+2$, or any fixed larger coefficient through $\lceil b/2\rceil+8$, reaches each such $E$ by $E/b+1$ without loss. Again the initial height cutoff is independent of the target order.

Use the witnesses $U$ in [MeshPassage, (4)](MeshPassage.md) with $n,B,T,l$ as there. For the desired parameter $p$ on $\mathcal P_j$ use the witness with parameter $\sigma p$, translate its clock forward by one, and use coefficient $a+1$. This is an ordered upper witness because $s(i+1)\le s(i)+1$. If its last step would fall past $lT$, discard that step. It has attained or approached $lB$ by $lT$ with shortage at most $D(n+1)+a<W=b^2$. Any required near attainment for a wait is in the last cell by the original projection. In the discarded-step case the penultimate value exists since the entry bound is far below $lB$.

Track with coefficient $a+2$ using the proof of MeshTracking. We specify the modifications. The sign and gap estimates there require only the ordered upper inequality for the witness. At the wait the initial deficit can now be as large as $2W$. In (3) there use $2W+b$ when $K\le2W$. Below $2W$ use digit sum at most $2D+1$, and on the interval from $2W$ to $2W+b$ use digit sum at most $D+2$. The case $K>2W$ is unchanged. For the initial recovery replace the clock bound by $m_0=\lceil b/8\rceil+2$. The rate of decrease $0.85K$ remains valid and $0.85\cdot24D m_0>2W+b$. Also
$$
                  Dn+a+1+m_0(2D+a+1)<W .
$$
The fresh-deficit argument there only needs the coefficient lower bounds, which remain true after the increase. In particular in the large-base part $a$ is itself a first fast coefficient, so PhaseCharge applies at $a$. The gap still has residue one. Thus recovery and all subsequent waits work. The conclusion at higher coefficients follows by translating the position upward by the coefficient difference as in [FractionalTracking, Section 4](FractionalTracking.md), or by the lower-bound argument in [NextFastTable, Section 1](NextFastTable.md). In the ordinary case the first mesh level can be taken above twice this fixed difference.

## 3. Consequences for the physical word

Use a nonzero physical label of period $\ell$, its **negative** stable lift, and the notation $c_i,C,N$ of [BothSpeeds](../rivers/BothSpeeds.md). Impose the numerical hypotheses there, the common early condition and $\Delta\le1$. Suppose also $4\le g_i-c_i\le0.60b$ on all the preceding orbits that occur in its failure test.

If there are two permanently disjoint paths then there is a string of $N$ consecutive indices in doubling order with the following necessary conditions. Write $\gamma_j=g_{j+1}$ and test all $x\in\mathcal P_j$ at a selected index $j$. Then
$$
  \boxed{\quad
    6\le\gamma_j\le L+2,\qquad
    x\le\gamma_j\ \ \text{or}\ \ 2x-D+1\ge\gamma_j,\qquad
    \gamma_j\le\gamma_{j+1}+1
       \ \ \text{if both indices occur}. \quad}                     \tag{2}
$$
If every orbit occurs the adjacent inequalities include the closing edge.

Indeed the post-hold orbits of the $N$ rows advance by one, by (6) of BothSpeeds. Their preceding orbits also advance by one. Number those preceding orbits as $\mathcal P_{j+1}$. In each row the column-zero comparison at $g_{j+1}$ from clock zero has unbounded starting height and fails to reach $(b-J_i)Q$ by $Q$, with $J_i\ge1$. To see the nonattainment, restore the removed spatial pivot of BothSpeeds. An earlier hit on this portion would produce a physical hold. Thus a lower test through the target's own fast deadline plus one, strictly before $Q$ for large heights, contradicts the row. PhaseCharge and Section 1 give the two coefficient endpoints.

Every preceding orbit in this string has a hit at its first fast coefficient. Otherwise every tag there has a miss and all sufficiently large ordinary launches succeed by FastDelay. Moreover [FixedBaseWindows](../rivers/FixedBaseWindows.md) excludes every occurrence of a representative $x\in[\gamma_j+1,(D+\gamma_j-1)/2)$ on $\mathcal P_j$, proving the middle test. If both $j,j+1$ occur and $\gamma_j\ge\gamma_{j+1}+2$, then $\gamma_{j+1}\le L$ and the hit on $\mathcal P_{j+2}$ gives Section 2 on $\mathcal P_{j+1}$. This is impossible by the same simple-target comparison. The proof only requires the occurrence of the two orbits, not a particular pair of adjacent clocks. $\square$

The [checks](../rivers/verify_binary_returns.py) include the modified margins and both arithmetic conditions on each tested orbit.
