# A passage law from speed $b$ to speed $b^2$

Take $s=s_b$, $F(x)=x+s(x)$, $P=b^h$, $Q=P/b$, $L=\log b$. Consider the exact comparison
$$
                           x(t+1)=F(x(t))+a-s(t)                    \tag{1}
$$
from $0\le x(0)<P$, with no phase restriction. Let $T$ be the first clock with $x(T)\ge P$, stopping also on a negative output. We take the height sufficiently large after fixing the base. A vanishing error means that its limsup in $h$ tends to zero with $b$.

**Theorem.** Take any fixed $\rho>0$ and $\theta=x(0)/P\le1-\rho$. The following assertions are uniform over these inputs.

* If $aL/b^2\to c$ with $0<c<\infty$, then
$$
                        \boxed{\quad T/Q=(1-\theta)e^{-c}+o(1).\quad} \tag{2}
$$
* If $a/b^2\to\alpha$ with $0<\alpha<1$, then
$$
                         \boxed{\quad
                    \log_b(T/Q)=-\alpha+o(1).\quad}                  \tag{3}
$$
* More generally if $aL/b^2\to\infty$ and $\limsup a/b^2<1$, then
$$
                         \log(T/Q)=-(1+o(1))aL/b^2 .                \tag{4}
$$

The lower bound on the time applies to nonnegative upper portions in (1). The upper bound on the time holds for the lower rule and excludes any preceding negative output. In particular the transition to a fixed factor $M>1$ over speed $b$ at starting fraction zero occurs at normalized coefficient $aL/b^2=\log M+o(1)$. The statement about a fixed factor concerns a passage through the full power. It does not specify a cutoff for signed records or for the general meeting conjecture.

This gives the scale above [PassageExponent](PassageExponent.md), which treats the phase-dependent passage from speed one to speed $b$. Here we use [UpperBoost](UpperBoost.md) in one direction and sharpen the induction of [WeightedBoost](WeightedBoost.md) in the other.

## 1. A larger range of lower velocities

Fix $0<\epsilon<1/100$, and in this section write
$$
  A_0=\lfloor b^2/L^2\rfloor+1/2,\quad B_0=(1+\epsilon)b^2,
       \quad z=(a-A_0)/b^2,\quad \tau=(1-5\epsilon)L ,
$$
$$
  \psi_-(a)=\tau(z+\epsilon z^2),\quad
  G=e^{\psi_-(a)},\quad\lambda=\psi_-'(a),\quad
                       \kappa=2\epsilon\tau/b^4 .
$$
Use the digit extension $S_h$ and weight primitive $V_{\lambda,K}$ of WeightedBoost, (4). We claim that for a sufficiently large **fixed** number of weight digits $K=K(\epsilon)$ and all large $b$ the signed lower comparison of WeightedBoost, (2), satisfies
$$
                    V_{\lambda,K}(x(Q)/P)-V_{\lambda,K}(x(0)/P)
                                    \ge G                           \tag{5}
$$
whenever $\lfloor A_0\rfloor\le a\le B_0$, at every height $h\ge1$.

Here are the details needed for the change of range. In the induction choose a final time-grid depth $k_*\ge22$ with $(k_*-9)\epsilon>20$, and take $K=k_*+60$. Allow coefficients in $[A_0-3k_* b,B_0+3k_* b]$. On this interval
$$
     1/2<G\le b^{1-2\epsilon},\qquad
        \lambda\asymp L/b^2,\qquad \kappa b^2\asymp_\epsilon\lambda .
$$
The upper bound on $G$ follows from
$(1-5\epsilon)(1+\epsilon+\epsilon(1+\epsilon)^2)<1-2\epsilon$.
All constants in this section may depend on $\epsilon$.

For $h\le 500+3k_*$ the lower step on nonnegative inputs is at least $a-Dh\gg b^2/L^2$, giving normalized displacement $\gg b/L^2$ which dominates $G$. At larger heights the no-return and aligned unit estimates of WeightedBoost, Section 2, work with pivot depth $k_*+90$ and with all $k\le k_*$. Indeed every adjusted large coefficient there still dominates any fixed multiple of $b$. These estimates give (5) at $a\le\lfloor A_0\rfloor-1$ by its unit-interval calculation.

For $a\ge B_0$ we need the lower line at speed $b^2$ from clock zero through the first hit of $bP$. We check the smaller coefficient here. Write $D=b-1$. At a checkpoint $x\ge b^2t$ the next step preserves the checkpoint if the digits from position two upwards agree. Otherwise take the highest differing position $j\ge2$, next multiple $Y$ of $b^j$ after $b^2t$ and clock $C=Y/b^2$. As in [QuantitativeImages, Section 1](QuantitativeImages.md), a loss requires a fall below $Y$ and gives new deficit
$$
                   r=Y-1-x'\le D(j-2)-a-2 .
$$
Thus $j\ge b$ at large bases. On subsequent inputs below $Y$ until $C$ the reverse upper coefficient is $-2D-a$ with clock $C-1-t$, so $r\le3Dj$ by [SpeedB, Section 1](SpeedB.md). The same proof covers a return above $Y$ before $C$. At $C$ a remaining deficit falls by at least $Dj/2$ per step until recovery within six clocks since $s(r)\le Dj/2$ there. Until the checkpoint is restored, the excess over $Y$ is between zero and $O_\epsilon(b^2)$, so $s(x)\ge s(Y)$ and $s(t)=s(Y)+s(t-C)$. Each gain is at least $b^2+\epsilon b^2/2$ during the next $\lceil 20/\epsilon\rceil$ steps, enough to restore the checkpoint. There is room since $bP-Y\ge b^j$ for watched levels below the target. These are ordinary digits up to $bP$. An attainment of $bP$ contradicts the coarse no-return bound under a failure of (5), since $G=o(b)$.

For the remaining coefficients use WeightedBoost, Sections 3–4, with the same primary depth ten. We record the orders of all the errors where the larger $G$ matters.

* The change $d$ of an input coefficient is at most $2k_*b$ in absolute value. A regular cell of depth $k$ has endpoint difference $Z\le2G$ in local units. A subdivided cell has $O(1+G)$ children to subdivide, as there. Thus the unresolved mass is $O_\epsilon(((1+G)/b)^{k_*-9})=O_\epsilon(b^{-20})$ and $O_\epsilon(b^{k_*-K})$ suffices for the error in the primitive.
* In (14) of WeightedBoost use $O_\epsilon(b^2+(1+G)^3)$ for the second derivative, by summing the derivatives of the complete unit intervals. The summed second-order error is
$$
                  O_\epsilon(\kappa^2 b^2(b^2+(1+G)^3)).
$$
  The variation estimate, the bounds for endpoints of strings and the nonprimary error there are unchanged, of total size $O_\epsilon(\kappa b(1+G)^2+\kappa b^2W)$ where $W$ is the fast-cell contribution. The second-order error is $o(\kappa b(1+G)^2)$ over the entire range, since $\kappa b^3=o(1)$.
* In taking the consequence of the positive square in (12) retain the factor $G$. Thus failure of (5) gives
$$
               G\kappa E+W\ll_\epsilon\kappa b(1+G)^2               \tag{6}
$$
  and total weighted gain at least $G-O_\epsilon(\kappa b(1+G)^2)$. As there, $E$ is the sum of $d^2$ times relative cell length on regular cells.

For $G-1\ge b^{-3/4}$ the middle-third argument in Section 5 of WeightedBoost gives $E\gg b^2(G-1)/G$. For $G\le2$, this contradicts (6) as before. For $G>2$, (6) gives $E\ll_\epsilon bG=o(b^2)$, again a contradiction. In this calculation the discarded primary cells account for $O_\epsilon((1+G)^2/b)$ of the normalized forward displacement, which is $o(G-1)$ in both cases. The relative error from $\rho_{\lambda,K}=1+O_\epsilon(\lambda b)$ is also small enough.

When $|G-1|\le b^{-3/4}$ the proof in Sections 6–7 of WeightedBoost needs only $A_0$ half-integral, $\lambda\asymp L/b^2$, $\kappa b^2\asymp_\epsilon\lambda$, and the bounded-$G$ estimates above. In particular the grid for (20) there is still at depth ten, the total error in (18) is $o(\lambda N_0)$, and the constants in the estimates of $E$ can depend on $\epsilon$ since it is fixed before increasing $b$. This proves (5).

## 2. Measuring the passage time

Put $R=P/b^2$ and divide time into intervals of $R$ clocks starting at zero. In all the regimes of the theorem we may take $\epsilon$ so small that $a\le(1-2\epsilon)b^2$ eventually, and we have $a-A_0\gg b^2/L$ with a constant depending on the sequence. Before the first hit the lower rule from a nonnegative input stays nonnegative by SpeedB, part 1. In this paragraph only consider times through $2Q$, or stop at the first hit if earlier.

For the upper bound on the number of steps take a complete interval beginning at $jR$ before the hit and set $q=\lfloor x(jR)/Q\rfloor$. On this interval until the hit, the excess above $qQ$ follows the lower rule with $S_{h-1}$ and coefficient $a'=a+q-s(j)$. This follows from $x<P$ since the spatial prefix in units of $Q$ is a single digit. In particular $|a'-a|\le 2b$. Formula (5) gives advance at least
$$
                     (1-o_b(1))\, Q e^{\psi_-(a)}                    \tag{7}
$$
if there was no hit. Indeed $\lambda=O(L/b^2)$ and $|a'-a|\le2b$ give $\psi_-(a')=\psi_-(a)+o_b(1)$, and the density is $1+o_b(1)$ on the relevant units. The same lower conclusion for displacement is automatic if the normalized excess becomes larger than the range needed for (7) at the endpoint.

For the lower bound on the number of steps use [UpperBoost, (2)](UpperBoost.md) with $p=2$ on each such interval, including a final partial interval up to a putative early hit. The local coefficient is at most $a$, since the clock prefix can only lower it. The gain is at most
$$
             (1+o_b(1))\,Q e^{\psi_+(a)}+o_h(P),
       \qquad \psi_+(a)=\epsilon+(1+5\epsilon)L\,a/b^2-
                                               \epsilon L(a/b^2)^2 .
$$
For a fixed base only finitely many intervals are used. Thus allowing the rounding of one interval at each end, we obtain
$$
     (1-\theta)(1-o_b(1))e^{-\psi_+(a)}-1/b-o_h(1)
        \le T/Q\le
     (1-\theta)(1+o_b(1))e^{-\psi_-(a)}+1/b .                        \tag{8}
$$
The two sides apply to their respective inequalities. To make the last rounding term relatively negligible in the lower bound, restrict $\epsilon$ further so that $(1+5\epsilon)\limsup a/b^2<1$. The upper estimate gives the hit before $2Q$, so the time restriction is harmless. Taking $h$ sufficiently large, then $b$ large and finally $\epsilon$ arbitrarily small proves (2) and (4), including (3) as a special case. $\square$

For fixed $M>1$ this proof gives the sufficient constant $\log M+\eta$ in place of $C_M$ in (1) of WeightedBoost for each fixed $\eta>0$, with the height allowed to be sufficiently large at the given base. The matching exclusion holds at $\log M-\eta$ when positive, also for the exact rule. The elementary checks for the weights and coefficient changes are in [verify_higher_speed](verify_higher_speed.py).
