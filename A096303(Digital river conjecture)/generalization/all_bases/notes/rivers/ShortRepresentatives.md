# Small representatives at polynomial exponents

Use $b$ sufficiently large, $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$ and $T_d(x)=x+s(x)+d$. Fix one nonzero label $\mathcal R$ of $x+d\bmod m$ of period $\ell$. Define
$$
  L=\log b,\qquad
  \epsilon=\exp(-(\log L)^{3/2}),\qquad
  \eta=\sqrt\epsilon .
$$
Let $C$ be the raised coefficient on the stable lift of the negative label, and put
$$
           P=b^p,\qquad d_p=P-Dp-(C+D-1).
$$
These are the drifts in [RepresentativeTowers, (1)](RepresentativeTowers.md) with $i=0$. Write $R(d,k)$ for the natural rank, counting first offsets at $b^k$ from starts below $d+Dk$ on the label.

**Theorem (hand argument).** At every sufficiently large integer $n$, take the $3\ell+1$ exponents $p=n-3\ell,\ldots,n$. For at least one of them, at drift $d_p$, every start of the label through
$$
                             X_n=b^{b^n}
$$
meets some representative $v$ with $0\le v<m$ by
$$
                          Y_n=b^{b^{\lceil(1+2\eta)n\rceil}}.       \tag{1}
$$
In fact at most $3(\ell-1)$ individual drifts fail even when one takes all the distinct drifts of RepresentativeTowers, (1), at $\lceil n/2\rceil\le p\le n$. This gives a bound at a much smaller scale than the first stage in that note. In (1) the exponent of $b$ in the meeting bound is $O_b(d_p^{1+2\eta})$ for the selected $p$ near $n$.

## Proof

At this base there are at least $\eta n/3$ usable heights $h$ in
$$
              (1+\eta/2)n\le h\le(1+\eta)n .                       \tag{2}
$$
Indeed by [TwoSlopes](TwoSlopes.md) the upper density of failures for any of the needed coefficients on the label is $O(L\epsilon)=o_b(\eta)$. Choose $b$ first, then $n$ sufficiently large. Use an arbitrary candidate $d$ at $p$ in the wider range, with terminal coefficient $A_i=C+i$ in the notation of RepresentativeTowers. At each usable $h$ put
$$
          J=b^h+Dh-A_i,\quad k=(J+1-d)/D,\quad
         U_d(h)=R(d+1,k-1),\quad L_d(h)=R(d-1,k+1).
$$
Here $k$ is integral, $d+D\le b^h/2$ eventually, and $k\sim b^h/D$ uniformly. By (2) $X_n<b^{k-1}$ and $b^k+d+Dk<Y_n$. Also $1\le U_d(h)\le\ell$ by [EarlyCuts](EarlyCuts.md), since $d=O_b(b^n)=o(k)$.

The rank comparison of [RepresentativeTowers, Section 2](RepresentativeTowers.md) applies at this $k$. In detail, the number of first offsets at $b^k$ from all starts below $b^{k-1}$ at $d$ is at most $U_d(h)$ by the second child. At $d-1$, the first offsets at $b^k$ from the natural inputs for $k+1$ are contained in
$$
                              Dh+O_b(\log h)
$$
by coverage at $A_i$. Indeed the drift on the last child before $b^k$ is $d-1+D$ with natural input bound $J$, and that child receives these paths at natural offsets. At drift $d$ the first exits of this set must have rank at least $L_d(h)$ by continuation through the second child.

This time the whole cluster is in **row zero**: $Dh+O_b(\log h)=O_b(n)=o(b^p)$. [SuccessiveRows](SuccessiveRows.md) at coefficient $A_i+D-1$ applies by the coefficient check of RepresentativeTowers, Section 3. Thus every cluster member meets its representative of the same phase below $b^k$. Equality $L_d(h)=U_d(h)$ now gives (1), since all available first offsets at $d$ are supplied by representatives.

Consequently failure at one such drift requires $L_d(h)<U_d(h)$ for every usable $h$ of (2). Select failing drifts in increasing order spaced by at least three, assigning them decreasing usable heights spaced by at least three. For any putative list of $\ell$ such drifts there are enough heights. For successive assignments $d<d'$, $h>h'$ we have $U_d(h)\le L_{d'}(h')$ by [NaturalRanks, (1)](NaturalRanks.md). Indeed $s'=d'-d-2\ge1$ and
$$
                 k'+1+s'\le k-1\le\psi^{s'}(k'+1).
$$
The first inequality follows from the height separation and $b^n=o(k')$, and already one iteration suffices on the right since $b^{k'}$ dominates $b^{(1+\eta)n}$. This would give $\ell$ strict increases of a positive integer bounded by $\ell$. A greedy spaced selection therefore costs at most $3(\ell-1)$ individual drifts. This proves both assertions. $\square$

The conclusion is finite. It will be used in [GrowingTargets](GrowingTargets.md) with an exponent just beyond (1), so the comparison and the later meeting both fit inside a prescribed prefix. See [the integer checks](verify_growing_targets.py) for the scale and spacing calculations.
