# Finite orders for the two successive grid coefficients

Use the band and notation of [GridTransport](GridTransport.md). Throughout, $b$ is sufficiently large, $D=b-1$, $s=s_b$, $\beta=\Xi+\Lambda$, $K=\beta b/\log b$ and $C$ is the raised coefficient. The phases belong to a single nonzero stable cycle $\mathcal P$ of length $\ell$ modulo $D$. Recall the unheld comparison
$$
 \begin{split}
        B=b^n,\quad V=B/b,\quad W=V/b,\quad S_n(y)=s(y\bmod B)+\lfloor y/B\rfloor,\\
        y(0)=z,\quad y(t+1)=y(t)+S_n(y(t))+C+L-s(t),\\
        M_{n,L}(z)=y(B)-2B,\qquad \mathcal V_{n,L}=M_{n,L}(\mathcal D_{n,L}).
 \end{split}
$$
Use integers $1.05K\le L\le1.47K$, and the domain $\mathcal D_{n,L}$ of all inputs of phase $z+C+L-1\bmod D$ in $\mathcal P$ in the union of cells
$$
              [-mV,-(m-1)V],\qquad
              \lceil0.51K\rceil\le m\le\lfloor0.97K\rfloor .
$$
Write $R_L$ for the eventual size of $\mathcal V_{n,L}$.

**Theorem.** Fix $\eta=1/200$ in [FiniteRepeated](FiniteRepeated.md). For all $n\ge n_0$ with $n_0$ bounded by a tower of fixed height in $b$, the following hold simultaneously.

1. In every computation on this domain,
$$
       V/2\le y(V)\le 2V,\qquad
       \left|-M_{n,L}(z)/V-(2K-L)\right|<0.005K .                   \tag{1}
$$
In fact $y(V)<V$. In particular $\mathcal V_{n,L}\subset\mathcal D_{n,L+1}$ if $L+1$ is in the band.
2. The ranks at fixed $L$ are nonincreasing in $n$ in this range. For neighbors in the band,
$$
          R_L\le|\mathcal V_{n+1,L}|
                       \le |M_{n,L+1}(\mathcal V_{n,L})| .          \tag{2}
$$
This does not require equality of ranks at these finite orders.
3. Take any subcollection of inputs in $\mathcal D_{n,L}$. For each initial phase $p$ let $h_p$ be the diameter of the inputs of this phase, zero on an empty set. Their **total** number of different outputs satisfies
$$
            \#\{\text{outputs}\}\ \le
                3\ell+\sum_{p\in\mathcal P} h_p/V+|\mathcal E_{n-2}| ,
                                                                    \tag{3}
$$
where $\mathcal E$ is from (2) of FiniteRepeated. In particular the exceptional set is charged once over all the phases.

The proof is a version of [GridDescent](GridDescent.md) that keeps the bounds before the order limit. In particular, the term $|\mathcal E_{n-2}|$ can be used at an order selected from a **finite** interval.

## 1. The first part of the clock

We take the heights above the fixed towers of [FiniteHarmonic](../comparison/FiniteHarmonic.md), [FiniteFastAgreement](../comparison/FiniteFastAgreement.md) and FiniteRepeated, with room for the indicated changes of order by bounded integers. All linear errors $O_b(n)$ below have multipliers of fixed tower height. We can require any of these errors to be less than $W/b^{30b}$, or less than $n^{10}$, at the cost of a fixed increase in the tower height. Likewise, any fixed number of steps bounded by such a tower contributes at most such a linear error when the positions are bounded by $3B$ in absolute value. The constant $D_b$ in FiniteRepeated can be chosen large enough for the starting bounds below. These starting bounds do not depend on that constant.

Let $T_0$ be the first clock with $y\ge0$. By the argument of (7) of GridDescent,
$$
                       (m-1)W-O_b(1)\le T_0\le mW .                \tag{4}
$$
Indeed adding $mV$ while negative gives an ordinary comparison at $C+L+D-m$ up to the simple target $mV$. SpeedB, part 2, gives the upper bound without a lower departure. For the other bound add $(m-1)V$ on the last nonnegative portion of this new position. Its entry is zero or $O_b(n)$, and the early-hit bound for interior targets of FiniteFastAgreement, Section 2, applies. All these fast coefficients are $b+c$ with $|c-a_0|\le 10K$. Here $a_0$ is the ordered upper threshold. The lead bound in (4) has fixed tower height.

After this release there is no hit of $B$ by $2V$. Each fresh nonnegative portion starts at $O_b(n)$ and the time lower bound of FiniteHarmonic at $C+L$ exceeds $2V$. A fresh negative excursion has magnitude at most $1.2Dn$, by the reversed coefficient $1-C-L$ on the complement of the clock below $B$, with floor $Dn+2b$, using (6) of that note. At $(m-1)W$ a positive position after release is at most $O_b(n)$ by (4).

We detail the slow-side upper estimate being used. At coefficient between $C$ and $C+0.98K$ from any polynomial floor as above, in a cell of length $P$ a power of $b$ at the orders needed here, a hit of $P$ is impossible before $(b-2)P/b$. Indeed the increment over $a_-$ is at most $0.99K$ by $C-a_-=o(K)$. For the excess above $P$ remove $(b-2)P/b$ in time and $P$ in position, giving upper coefficient at most $C+0.98K+1-(b-2)<-\lceil D/2\rceil-3$. The unrestricted ceiling of [SpeedB](../comparison/SpeedB.md) gives $O(b^3 n)$ peak on every such excess from a fresh crossing. This propagates through successive matched cells by removing the same prefixes in position and clock, since each inherited excess fits the polynomial floor. One can use the upper inequality by subadditivity after reaching the target.

On the nonnegative portions from $(m-1)W$ through $V$ the coefficient after this clock shift is $C+L-m+1$. This is in the stated range since $0.08K\le L-m\le0.96K$. This gives peak $(i+1)W+O_b(n)$ through $(m+i)W$, $0\le i\le b-m$. At $mW$ the signed entry also gives the lower bound by the simple target $W$ on the next cell, since its coefficient is $C+L-m\ge C$. Use the initialization of [RaisedCoefficient, Section 2](RaisedCoefficient.md) after a negative step. The gain until nonnegative on these early clocks is $Dn-O_b(\log n)$ or larger. A fall after reaching $W$ costs at most $3D(n-2)/2$ by the reversed bound at that pivot. Consequently
$$
             w_i=y((m+i)W)-iW,\qquad
                 -3D(n-2)/2\le w_1\le W+O_b(n).
$$
A further loss of $W/2$ is impossible. Use the complement below $B$ and round its floor upwards at mesh $W/b^2$ as in [FiniteLayers, Section 1](../comparison/FiniteLayers.md). The cost of the rounded pivot is at most $4D+1$, and the additional error $b^{O(b)}(n+1)$ is negligible compared with $W/b^2$. This argument checks positivity by first crossing.

The upper bound through $V$ also keeps every input below $V$, since $m\ge6$. As in GridDescent, (8), the two prefix subtractions now give exactly
$$
       w_{i+1}=G_{L-m}(w_i)\quad(1\le i<b-m),\qquad
                       y(V)=V-mW+w_{b-m},                          \tag{5}
$$
where the repeated cell has order $n-2$. Since its range is invariant by FiniteRepeated, Section 1, we have the first assertion in (1), including $y(V)<V$.

## 2. The band for the output

From $V$ remove its prefix in time. Up to the first hit of $B$ the rule is ordinary at $C+L-1$. The initial value in $[V/2,V]$ contributes at most $1/K$ to the normalized parameter. By (2)–(3) of FiniteHarmonic the absolute time $T$ of this hit satisfies
$$
                          T/V=2K-L+o(K)
$$
uniformly on the indicated finite orders, since the parameter stays in a compact subinterval of $(1,3/2)$. There is no preceding loss of positivity by the reverse estimate. Put $r=\lfloor T/V\rfloor$. On the excess above $B$ use clock prefix $rV$ on the final nonnegative portion to get upper coefficient $C+L+1-r$ before a possible hit of $2B$. This is within the slow range of Section 1 since
$$
                          (L-r)/K=2(L/K-1)+o(1).
$$
Thus $y(B)-B\le (b-r)V+O_b(n)$, and the same bound on peaks excludes $2B$. This use of the upper bound also applies to a portion up to any proposed hit.

On the other hand at $(r+1)V$ the signed depth from $B$ has negative magnitude at most $1.2Dn$, by the reverse estimate at a fall. Remove that time prefix and $B$ in position. The coefficient is $C+L-r\ge C$ and the simple target $(b-r-1)V$ is attained by the remaining deadline. After a fall, the two complement formulas up to this one-digit multiple and the reverse estimate give $y(B)-B\ge(b-r-1)V-O_b(n)$. These bounds prove the second assertion in (1). They also verify the full chart range $[-B,3B)$ for all inputs. The output phase is
$$
                    M_{n,L}(z)+C+L\equiv
                          2^B(z+C+L-1)\pmod D .                    \tag{6}
$$
Thus (1) gives the stated inclusion for neighbors.

## 3. The two projections

On $[V,2V)$ remove $V$ from both coordinates. By (4)–(5) and the estimates through $2V$ the position stays in $[0,B)$. Therefore for $z'=y(V)-V$,
$$
                     y(2V)=3V+M_{n-1,L}(z').                      \tag{7}
$$
If $z'$ lies just outside its smaller cell, the error from its endpoint is $O_b(n)$ by (5) and the invariant range. Replace it by an input of the same residue within $D$ of that endpoint inside the cell. The agreement at a grid point of FiniteFastAgreement gives the same state before the end of this computation. Hence the map at every order factors through the preceding output set. This proves nonincrease and the first inequality of (2), with no need for a finite bound on stabilization.

At order $n+1$ formula (7) gives the possible states $3B+v$ at $2B$ with $v\in\mathcal V_{n,L}$. Subtracting $3B$ in position and $2B$ in time on the next cell gives $5B+M_{n,L+1}(v)$ at time $3B$ as in GridTransport. Section 2's chart range for the child validates these prefixes. This proves the second inequality of (2).

Finally consider any initial phase $p$ and the cells touched by the chosen inputs of this phase. There are at most $h_p/V+2$ cells. In (5) there are $b-m-1\ge b/3$ steps. If $w_{b-m}$ is below $MKW/b$ or within $D_b(n-2)$ of $W$, (7) uses a grid-endpoint output. Indeed $MK/b<\beta/1000$ eventually, for this fixed $M$ of FiniteRepeated, and the negative allowance in FiniteFastAgreement includes the linear errors. On each endpoint we can use an input inside the cells within $D$ and in the required phase, which after subtraction at $V$ is $\sigma^V p$. Hence there are at most $h_p/V+3$ such values, counting the endpoints of the entire consecutive hull of the cells. Otherwise the pair $(L-m,w_{b-m})$ belongs to $\mathcal E_{n-2}$. This pair determines $z'$ in (7), regardless of $p$. Summing over $p$ and using the union of exceptional pairs proves (3). $\square$

The [integer checks](verify_finite_grid.py) cover the three charts, the count by phase and the union of exceptional outputs. The proof uses bounds at all sufficiently large orders starting below a fixed tower, while the exceptional count at a particular order is retained explicitly.
