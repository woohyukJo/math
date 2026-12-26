# Removing the earliest crossings before counting clock prefixes

Fix $b\ge3$, $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$ and $T_e(x)=x+s(x)+e$. We work on a single physical doubling label $\mathcal R$ and use its negative stable lift $\mathcal P$ modulo $D$ for comparisons. Let $a_0$ be the computable unit-stride upper threshold of [GrowthEquivalence](../comparison/GrowthEquivalence.md) on $\mathcal P$. Define $R_{\mathcal R}(e;X)$ and $H_X=1+\log(2+e+\log_b^*X)$ as in [EntryExponent](../comparison/EntryExponent.md).

We save one more power in that note. The key is to be able to use many different drifts **larger** than the eventual test drift, all of the same order. Whenever too many inputs are close to a row boundary, one of these choices decreases the list. The remaining inputs must all spend a long time approaching the boundary.

## 1. Bound

Fix an integer $a$ with the following checkpoint property. For each fixed $C$ and all sufficiently large $h$, on the exact comparison
$$
 w_{i+1}=F(w_i)+a-s(i),\qquad
 w_i-i+a-1\bmod D\in\mathcal P,\qquad F(x)=x+s(x),
$$
a start at any clock $0\le i\le C$ with $h^2\le w_i<P=b^h$ reaches $P$ by clock $bP$ without a previous negative output.

**Theorem.** Under this property $r=a-a_0\ge0$ and for some fixed $p$,
$$
 \boxed{R_{\mathcal R}(e;X)\ll_{b,a}
 H_X^{\max(0,r-1)}(1+\log H_X)^p.} \tag{1}
$$
In particular the checkpoint property at just **one above** the upper threshold already leaves only a polynomial in $1+\log H_X$. The property does not have to hold at the threshold itself.

The following consequences for the sum over all labels have no unproved comparison hypotheses. For some fixed $p_b$ the factor $(1+\log H_X)^{p_b}$ multiplies each of these bounds:
$$
 \begin{array}{ll}
 H_X^{57D-2} & (b\ge3),\\
 H_X^{4D-2} & (b\ge11),\\
 H_X^{2b\eta_b} & (b\text{ sufficiently large}),
 \end{array}
 \qquad
 \eta_b=\exp\left(-\frac{(\log b)^{2/3}(\log\log b)^{1/3}}{30}\right). \tag{2}
$$
In particular an exponent $2b\eta_b+1$ suffices without a logarithmic factor in the last case. The estimates do not give a finite bound independent of $X$.

The checkpoint property supplies a nonzero record limit at coefficient $a$ by taking initial height $h^2+O_b(1)$ in the required residue at clock zero. This proves $r\ge0$.

## 2. Only late hits need to be counted away from the boundaries

Take a large integer $h$, $P=b^h$, $N=bP$, and $d=P-Dh-a$. The input interval for the drift $d$ will be $[0,2bP]$. Choose
$$
 L=(1+\lceil4\log_b h\rceil)^{110},\qquad
 t=L^{50},\qquad W=b^{h-14t}.
$$
Both $L$ and $t$ are bounded by fixed powers of $1+\log h$. Call an input near if it belongs to any interval
$$
 [jP-2h^2,jP+W],\qquad 0\le j\le 2b+1. \tag{3}
$$
Here and below only nonnegative integer inputs are used.

For the other inputs on the stable label write $X=iP+y$, $0\le y<P$. Then $i\le 2b$ and $w=P-1-y\ge h^2$. As long as this coordinate stays in $[0,P)$, each actual step advances the index by one and the stated comparison is exact. Its shifted phase is $-(X+d)\bmod D$. The checkpoint property gives a first hit at some clock $u\le N$. Each gain is at most $Dh+|a|$ until then, hence
$$
 u\ \ge\ \frac{W}{Dh+|a|+1}. \tag{4}
$$
The assigned row index is allowed to differ from the number of actual updates.

Apply [EntryExponent, Sections 1–3](../comparison/EntryExponent.md) starting at this hit with signed position $X=uP-1-v_u$ and depth $0\le v_u\le Dh+|a|$. Its clock is $u-1$. Use the same interval length $M=b^{\lceil4\log_b(h+2)\rceil}$. The candidate origins are the starts and ends of the active intervals $[jM,(j+1)M)$, $s(j)\le r$, and $N$. If an active interval supplies an origin, its right endpoint is at least $u-1$. Since $W$ dominates every polynomial in $h$, this requires
$$
 j\ \ge\ \frac{W}{3M(Dh+|a|+1)} . \tag{5}
$$
Thus among the $h+1-\log_b M$ digits of $j$, at least one nonzero digit is in the first $14t+O_b(\log h)$ places from the left. If $r=0$ there is no such $j$. Otherwise distribute one unit to those places and at most $r-1$ units to arbitrary places. Including the terminal origin, the number of origins is
$$
 O_{b,a}\big(1+(1+t+\log h)(1+h)^{r-1}\big).
$$
At each there are only polynomially many records in $1+\log h$ by [SpatialCompression](../comparison/SpatialCompression.md). The records depend on the actual position at the indicated row, so equal records suffice even from different initial rows.

Consequently, through any sufficiently wide block at drift $d$ the inputs outside (3) give at most
$$
 O_{b,a}\big(h^{\max(0,r-1)}(1+\log h)^p\big) \tag{6}
$$
different first exits. Width $b^{2h+6}$ is more than sufficient for all records since they occur by assigned row $2bP+O(1)$ with step sizes $P+O_b(h)$.

## 3. A choice that decreases any excessive near list

We describe two elementary conventions for consecutive local blocks. If a block has drift $d'$ and width $b^n$, its first exit offset is less than $d'+Dn$. A following block may be assigned any drift
$$
 d''=d'+1-D\tau,\qquad n''=n+\tau,\qquad \tau\ge1. \tag{7}
$$
This raises the ceiling by just one. Its label at $d''$ agrees with the shifted label at the boundary of the previous block since $b^n\equiv1\bmod D$. The actual prefix construction is in Section 4.

Begin with one block at
$$
 d_0=bP-D(h+1)-30D,\qquad n_0=2h+4.
$$
Include all stable inputs of the label under consideration below $d_0+Dn_0$. The estimate of [SparseClocks](SparseClocks.md) at exponent $h+1$ gives at most $H=h^{57D+2}$ offsets for large $h$. Keep the entire finite list of possible offsets at each later step, making all choices from that list before placing the physical blocks.

Before any test use at most $D-1$ steps of (7) with $\tau=1$ to make $d'+1\equiv d\bmod D$. Apply their first-exit maps to the list. This cannot increase its size. At the resulting cut, if at most $C_*=m(2b+2)$ offsets satisfy (3), use drift $d$ for the final block. Otherwise apply the following test. We need at most $H$ such tests since each one will strictly reduce the size of the entire list.

Take $H$ disjoint parameter intervals in $[5P/4,7P/4]$ in decreasing order, each of length at least $P/(10H)$ with gaps at least $P/(10H)$. The first test uses the first interval and so on. From its left endpoint $J$ rounded up, take the drift $d''$ of [DelayedRemainder, Section 1](DelayedRemainder.md) in the prescribed residue $d\bmod D$. Here $\lfloor\log_b J\rfloor=h$ and the parameters $L,t$ there are exactly those in Section 2. For large $h$, $L\le h^{1/200}$ and $4J b^{-L}=o(P/H)$, so the drift is inside the selected interval. It and the final drift can always be reached by (7) because the gaps also dominate all the intervening unit changes. The number of blocks is $O_b(H)$, so all offsets remain below $2bP$.

In that construction the row length $R=b^{h-L-t}$ divides $P$. Each center $jP$ is of the form $(v+kZ)R$, $0\le v<Z$, where $Z$ is the multiplier in DelayedRemainder. Here $k=O_b(1)$ since $ZR\ge J$. The available right width is $W$ and the left width exceeds $2h^2$ for large $h$. For each center all inputs differing by a multiple of $m$ give the same output after the prescribed number of local steps. Thus the inputs in (3) reach at most $C_*$ points. All their local steps fit because the time is at most $J$, the entire displacement is $O_b(P^2)$ and the block has exponent at least $n_0$. Since the number in (3) was larger than $C_*$, there is a strict decrease. This proves termination of the selection. The final block then gives (6) plus at most $C_*$ first exits, even if none of the remaining near inputs merge.

## 4. Placement and stable phases

First advance all original orbits by $\alpha$ steps. This leaves their meeting classes unchanged, gives stable shifted residues and replaces $X$ by an upper bound $X'\le 2^\alpha(X+e)+1$. As in [SparseBoundary](SparseBoundary.md), let $M_\nu$ have digit sum $\nu$ and satisfy $F(v)\le M_\nu+\nu$ for $0\le v\le M_\nu$. Write $J_0(X')=\min\{\nu:M_\nu\ge X'\}=\log_b^*X'+O_b(1)$. Choose $h$ large enough that
$$
 d_{\rm out}=\lfloor P/2\rfloor,\qquad d_{\rm out}-e\ge J_0(X')+1
$$
and all fixed lower cutoffs are satisfied, with $h=O_b(H_X)$. Use a containing block of width $b^K$, $K=\lceil 20bP\rceil$, at $M_{d_{\rm out}-e} b^K$. Its local drift is $d_{\rm out}$. The extremal prefix bound as in [SparseClocks, Section 3](SparseClocks.md) gives entrance offsets $O_b(P)$ even though the outer prefix may have many digits.

Inside this block use a repunit prefix $V_s$ of length $d-d_{\rm out}$ for the final block in the list, indexed by $s$. For the earlier pairs $d_i,n_i$ put
$$
 V_{i-1}=V_i b^{n_i-n_{i-1}}-1 .
$$
The blocks at $V_i b^{n_i}$ are consecutive, with effective drifts $d_i$, by (7) and $b\nmid V_i$. They fit: the final exponent is $O_b(P)$ since $d+Dn_s=d_0+Dn_0+s<2bP$, and even $n_s+d-d_{\rm out}+2<K$. Their first origin lies well after all $O_b(P)$ entrance offsets and one whole preceding block of width $b^{n_0}$. For example $V_0\ge b-1$ and in fact $V_0$ has unbounded length from the repunit. Steps inside the containing block are $O_b(P)$ by digit length. Thus each path enters the preceding block, whose drift is $d_0-1$. Every first offset for block zero is below $d_0+Dn_0$ and was included in the stable input list. Deterministic iteration implements the chosen maps. This proves (1).

## 5. Unconditional choices of the coefficient

For $a=30D$, the checkpoint proof in [ExplicitCeilings, Section 3](ExplicitCeilings.md) starts from any $w_i\ge i$ on the given clock. Its repair estimates are unchanged if the initial checkpoint is a bounded positive clock instead of zero. It gives the required hit by $bP$. The same applies to $a=3D$ for $b\ge11$ by [ShortMargins, Section 2](../comparison/ShortMargins.md). Alternatively, for the latter statement one can start the recovery argument there at that checkpoint. The respective upper bounds at $-27D$ and $-D$ give $a_0\ge1-27D$ and $a_0\ge1-D$, proving the first two estimates in (2).

For sufficiently large $b$ use the two costs of [EntryExponent, Section 4](../comparison/EntryExponent.md), and take $a=1-\delta_-$. We recall why the lower conclusion gives checkpoints beyond its stated initial clock range. At clocks zero and one a negative initial count means $w_i<i+\delta_-$. Since $\delta_-\le b/6$, the one-digit identity
$$
 w_{i+t}=i+t+\delta_-+2^t(w_i-i-\delta_-)
$$
gives a negative output by clock $I-1$ for $I=\lceil\log_2(2b)\rceil+4$, without prior loss of the single-digit range. All entries at clocks $0\le i\le I$ of sufficiently large height have nonnegative count and hence hit the target by its clock under [FasterMargin](../comparison/FasterMargin.md), since $I\le\sqrt b$ eventually. These are the required early conditions of [FiniteExit](../common/FiniteExit.md) at any sufficiently high power. Its aligned transfer applies to the stable residues modulo $D$ as well: every matched prefix subtraction preserves the shifted residue, and clock translations rotate the given cycle. From $h^2$ or more at a bounded clock, advance to the next positive aligned clock. The fixed number of gains or losses before it is $O_b(h)$ in total, so either the target has been hit or a checkpoint holds. This proves the required property. Since $r\le2b\eta_b+1$ by EntryExponent, the final estimate follows. $\square$

The [integer checks](verify_early_filter.py) test the changing block prefixes, residues, and the restricted count of clock origins. They use small proxy widths and do not certify the asymptotic constant in the drift construction.
