# The normalized coefficient for speed $b$

Let $D=b-1$, $s=s_b$, $F(x)=x+s(x)$, and take the uniform probability measure $\mu_b$ on any doubling cycle modulo $D$ divided by $D$. Keep the phases $p_i$ in doubling order, with arbitrary starting rotation. In
$$
             x_{i+1}=F(x_i)+a-s(i),\qquad
                       x_i-i+a-1\equiv p_i\bmod D                    \tag{1}
$$
one may use $\le$ for the upper rule and $\ge$ for the lower rule, with the indicated phase imposed at every step. We use nonnegative inputs and consecutive clocks. Let $\Xi$ be the continuous function of [UnitFront](UnitFront.md). All constants below are for a fixed positive margin $\epsilon$.

**Theorem (hand argument).** Take $|a|\le 2b$. Uniformly over the cycles for all sufficiently large $b$, we have the following.

* If $a/b\ge\Xi(\mu_b)+\epsilon$, there is an absolute exponent $p_0=p_0(\epsilon)$ such that from clock zero and any height at least $b^{p_0}$, the lower rule reaches every target $E=d b^h$, $1\le d\le b$, by clock $E/b+1$ without a preceding negative step, for all sufficiently large $h$ at this base.
* If $a/b\le\Xi(\mu_b)-\epsilon$, for any fixed $C>0$ and all sufficiently large $b$ also depending on $C$, an upper portion from $o(b^{h+1})$ cannot reach $b^{h+1}/2$ on $[0,C b^h]$ as $h\to\infty$. Here the entry clock may be arbitrary in that interval.

In particular if $a_b$ is the least integer admitting upper passages from a fixed finite floor at arbitrary entry clocks on $[0,b^h]$ through $b^{h+1}-o_h(b^{h+1})$ along an unbounded sequence of heights, then
$$
                    a_b/b=\Xi(\mu_b)+o_b(1) .                       \tag{2}
$$
The same holds for the exact rule. For the upper bound on these least coefficients use the first assertion and the fact that the last gain is $O_b(h)$ before a first hit. Very negative coefficients below $-2b$ have the invariant ceiling of [SpeedB, Section 1](SpeedB.md). Thus least coefficients are well defined for sufficiently large bases. The definition only concerns a near passage and does not specify the sign of the final discrepancy.

The proof passes between **two** limits. A finite number of digits is chosen with the aid of the limiting rotation. The estimates are then propagated through arbitrary additional digits before making an assertion at unbounded heights.

## 1. One finite lower comparison

For the lower assertion work first on any sequence with $b\to\infty$, $\mu_b\to\mu$ and $a/b\to A\ge\Xi(\mu)+\epsilon$. Put $c=-A$. Use (2) of UnitFront at parameter $c$ to choose $j$, $w\in(0,1)$ and a comparison with a strictly larger parameter. We may take $p=j+2$. Put $B=b^p$, $T=B/b$. For $z$ in $[-B,B)$ use the signed digit sum
$$
 \sigma_p(z)=s(z\bmod B)+\lfloor z/B\rfloor .
$$
In local time $0\le t<T$ consider
$$
 z'\ge z+\sigma_p(z)+a-s(t),\qquad
               z-t+a-1\equiv p'_t\bmod D                          \tag{3}
$$
with the same rotation order. Starting at any clock zero through six with $z\ge-wB$, stop on reaching $B$. If not stopped, the path remains above $-B$ and ends at $z(T)\ge(1-w)B$.

Indeed the normalized cost in [DigitScales](DigitScales.md) is $(1-a)/b\to c$. Replace the path until its first exit by the ordered lower envelope truncated below $B$ as in Section 5 there. For clarity, start the envelope at the same initial value and minimize the successor over all higher inputs of the same residue below $B$. This envelopes the actual path from below until the actual target is attained. The minimizing argument differs from its lower endpoint by $O_p(b)$ and all envelope steps are $O_p(b)$. On scaling by $B$ in space and $T$ in time, any limiting lower path is bounded below by the strict comparison of UnitFront. The latter stays inside $(-1,1)$ and ends strictly above $1-w$. This excludes a lower exit and the claimed endpoint failure by compactness, also for a first attempted exit earlier than the final clock. The first six clocks have vanishing normalized length. This proves (3)'s assertion along the sequence.

Uniformity of the exponent bound follows by subsequences. If no bounded choice of $p$ sufficed for all large bases with this margin, choose a sequence on which every $2\le p\le n$ fails for the $n$-th member for every $w$. Extract a convergent subsequence of measures and normalized coefficients. The preceding argument supplies a fixed $p,w$, a contradiction. In applying the statement below, $p,w$ may be chosen from a finite list of such pairs by the same compactness, so $w$ stays bounded away from zero and one. One may equivalently cover the compact limiting parameter set by neighborhoods where the strict comparison still works.

## 2. Waiting at a higher carry

A clock interval starting at $uT$ is paired with the spatial pivot $uB$, for positive $u$. As long as $-B\le z=x-uB<B$, subtract both prefixes to get (3). For $z<0$ the coefficient in fact gains the nonnegative multiple $D\nu_b(u)$, since
$$
                s(uB+z)=s(u)+\sigma_p(z)+D\nu_b(u).
$$
The time prefix contributes $s(u)$, and the phase is translated correctly since $T\equiv B\equiv1\bmod D$. Thus from the allowed start at this pivot we either reach $(u+1)B$ before the interval ends or have the required starting height at the next pivot.

We must handle early attainment of a pivot $Y$ before $Y/b$. This includes the initial attainment of $B$ at clock zero. If the final target has been hit, stop. Otherwise suppose
$$
       x_i\ge Y,\qquad Y/b-b^{k-1}\le i\le Y/b,\qquad
                             k=\nu_b(Y)\ge p .
$$
At a fall below $Y$ from $i<Y/b$, let $k'$ be the highest differing digit of $x_i$ and $bi$, and $Y'$ the next multiple of $b^{k'}$ after $bi$. Then
$$
             k'\ge k,\quad Y\le Y'\le x_i,\quad \nu_b(Y')=k' .
$$
Indeed $bi$ lies in the last $b^k$ places before $Y$. We now watch $Y'$ and rename its order $k$, with $C=Y'/b$. In particular $C-i\le b^{k-1}$ and $C$ is a multiple of $T$.

On the fall the new deficit $v=Y'-1-x_{i+1}$ is at most $D(k-1)-a-2<Dk$ by the carry calculation of SpeedB, Section 2. Until clock $C$ or a return to $Y'$, its bound is
$$
                     v'\le F(v)-D-a-s(C-1-i).
$$
Its peak is at most $3Dk$. For $k\ge8$ the pivot proof in [TwoStates, Section 2](TwoStates.md) works with the present $a\ge\epsilon b$. The translated coefficient is at most $-D-\epsilon b+\lceil b/2\rceil\le-\lceil D/2\rceil-3$ for sufficiently large $b$. For the short-digit cap used there, $7b+\lfloor b/2\rfloor$ is still invariant by the same inequalities for large $b$. For $2\le k<8$ the floor $Dk$ itself is invariant since $s(v)\le D+7$ on it. These bounds are below $b^k-1$ at large $b$, so the complementary chart is valid. At an earlier return one can resume waiting, with the same choice of a higher level available on any further fall.

If still below $Y'$ at clock $C+t$ for $0\le t\le5$, then
$$
                   v'\le F(v)+1-Dk-a+s(t).
$$
For $k\ge8$ the digit sum up to $3Dk$ is at most $Dk/2$ as in SpeedB, so recovery occurs by clock $C+6$. For the smaller orders the digit bound $D+7$ and the floor $Dk$ give recovery within three steps. Thus we can restart (3) with nonnegative excess at a clock from zero through six in the next local interval. If already at least another whole pivot ahead, wait again instead. All higher levels watched before the final target remain below it, and their distances to it are at least $B$ when the target is a multiple of $B$.

Take $E=d b^h$, $h\ge p$, as in the theorem. From $x_0\ge B$ this procedure advances through later pivots without a loss through the lower edge, until a hit or a position at least $E-wB$ at clock $E/b$. Each wait advances time or increases the pivot, and the restart from a nonnegative excess fits before the next deadline. In the latter case, writing the position as $E-v$ with $1\le v\le B$, we have
$$
               s(E-v)-s(E/b)=Dh-1-s(v-1)+D\mathbf 1_{d=b}.
$$
This gives the hit on the next step for all sufficiently large $h$ at fixed base. Taking $p_0$ to be a common upper bound on the choices of $p$ proves the lower assertion.

## 3. A weighted upper estimate for many periods

We prove a stronger estimate. Take any sequence with $b\to\infty$, $\mu_b\to\mu$, $a/b\to A$, $|a|\le 4b$, and fix $\lambda>0$. Put $T_b=\lceil b/m_b\rceil$, where $m_b\to\infty$ and $m_b=o(b)$. For $P=b^h$ consider upper portions in $[0,T_b P]$ from heights at most $h^{12}$. Write $g_b(a)$ for the limsup as $h\to\infty$ of the maximum peak divided by $T_b bP$. Then
$$
                   \limsup_{b\to\infty}g_b(a)
                          \le e^{\lambda(A-\Xi(\mu))}.             \tag{4}
$$
The same result holds with any fixed polynomial in $h$ as the initial allowance.

Fix $p\ge2$ for now, and use $B=b^p$, $T=B/b$. Use weights $r^{s(j)}$ on the integer indices $j$ of spatial blocks of width $B$ and clock blocks of width $T$, where $r=e^{-\lambda/b}$. We normalize each spatial block to length one. Fix a large integer $M$ counting clock blocks. Use groups of $M$ consecutive clock blocks inside one aligned list of $b$ clock blocks, allowing a shorter group at either end. Let $\mathcal W$ be a sufficiently large constant depending on $p,M,\lambda$, to be fixed below. Erase the weight on spatial blocks whose indices lie in
$$
             [c b^l,c b^l+\mathcal W l),\qquad c,l\ge1 .
$$
Use $\mathcal V$ for the continuous nondecreasing primitive on positions with slope $r^{s(j)}/B$ on each retained block and zero on the others.

For a group beginning at clock $t_0 T$, consider a positive net change of $\mathcal V$. Let $q_*$ be a retained index of least digit sum among blocks with positive length between the positions at the two ends. Put
$$
     Z=x/B-q_*,\qquad Z_*=\max |Z|,\qquad
                          \gamma=(s(q_*)-s(t_0))/b .
$$
Then $Z_{\rm start}\le1$, $Z_{\rm end}\ge0$ and
$$
                 \Delta\mathcal V\le
                      r^{s(q_*)}(Z_{\rm end}-Z_{\rm start}).        \tag{5}
$$
Write $q=\lfloor x/B\rfloor$ at an intermediate input. If $q<q_*$ with highest differing digit $l\ge1$, then $q_*-q\ge\mathcal W l$, while $s(q)-s(q_*)\le Dl$. For a difference only in the units digit the digit sum is smaller. If $q\ge q_*$, use subadditivity. The clock prefix is at least $s(t_0)$ in weight of digits throughout this group, since its index increases within one list of $b$. Thus for $b\ge\mathcal W$,
$$
 Z'-Z\le \big(p+4+\gamma+(Z_*+1)/\mathcal W\big)/T .
$$
Summing forward for the positive side and backward for the negative side gives
$$
                         Z_*\le 2M(p+7+\gamma_+)                   \tag{6}
$$
for $\mathcal W\ge 4M$, just as in [GroupSpeed, Section 2](GroupSpeed.md). This argument uses only an upper bound on individual increments.

For negative $\gamma$ of sufficiently large magnitude in terms of $p$ the change cannot be positive, by (6) and the one-step bound. For positive $\gamma$ sufficiently large the ratio of (5) to $M r^{s(t_0)}$ is as small as desired, by (6) and $e^{-\lambda\gamma}$. Both cutoffs can be chosen independently of $M$ for fixed $p,\lambda$ and tolerance. Fix these cutoffs, then take $\mathcal W$ so large that (6) plus two is below $\mathcal W$ for the remaining range. In particular a shorter group has a bound $O_{p,\lambda,M}(r^{s(t_0)})$.

## 4. The finite rotation on a full group

For bounded $\gamma$ remove $q_*B$ from position and $t_0T$ from clock. If $q<q_*$, the choice of $\mathcal W$ excludes a difference above the units digit. Thus
$$
                     s(q)\le s(q_*)+q-q_*
$$
in both directions. For the local position $u=x-q_*B$ and clock $v=i-t_0T$, this gives
$$
 u'\le u+S_p(u)+a+s(q_*)-s(t_0)-S_{p-1}(v),\qquad
                 S_p(u)=s(u\bmod b^p)+\lfloor u/b^p\rfloor .       \tag{7}
$$
The clock identity is exact as $0\le v<MT$ and the group does not leave its aligned list. The phase restriction is preserved by these translations.

Use the ordered upper envelope of DigitScales, Section 5, on a sufficiently large fixed multiple of $[-B,B]$. It dominates this group, has its original starting value and has increments and argument changes $O_{p,M,\lambda}(b)$. To check the truncation, (6) bounds the lower end for the actual group. Choose the lower truncation below it. For an upper envelope input of magnitude at most $C B$ the upper increment is at most $D p+C+O_{p,M,\lambda}(b)$ by comparison with the digit bound on the whole truncated interval. Taking $C$ first sufficiently large and then $b$ large bounds the net possible rise on $MT$ steps strictly within the chosen multiple. The input itself is an available argument and gives the negative increment bound. A maximizing argument differs by at most the range of $S_p$ on this interval.

Pass to a subsequence with $\gamma\to\gamma_0$. The upper differential inequality supplied by DigitScales has function $f_{p-2}$ and parameter $-A-\gamma_0$. For any $\xi>0$ its endpoint over $M$ periods is dominated by that of a solution at parameter $-A-\gamma_0-\xi$ from the same starting height. By the finite-period ordering of RotationIteration, the displacement of this solution is at most
$$
                   M f_{p-1}(-A-\gamma_0-2\xi)+1 .
$$
Indeed the maximal displacement over $M$ periods is at most the minimum at the next lower parameter plus one, and that minimum divided by $M$ is at most the lower long-time speed there. By (5), dividing by $M r^{s(t_0)}$ and letting $\xi\downarrow0$, the limsup of the ratio for the full group is at most
$$
              K_{p-1}^+(\lambda)e^{\lambda A}
                            +e^{-\lambda\gamma_0}/M .              \tag{8}
$$
This is uniform over all full groups and original heights. A failure of the uniform bound gives a sequence to which the same subsequence argument applies. The sum of the time weights in a full group divided by $M r^{s(t_0)}$ tends uniformly to one, by $M$ fixed.

## 5. Summation

Write $L_\lambda=\sum_{i=0}^{D}r^i\asymp_\lambda b$. Put $n=h+1-p$, so a position interval of length $bP$ or clock interval of length $P$ has $b^n$ respective blocks. Each aligned spatial interval $[j bP,(j+1)bP)$ with $0\le j\le C_0 T_b$ contributes at least
$$
          r^j L_\lambda^n(1-O_{\mathcal W,\lambda}(1/b))
                         =(1-o_b(1))L_\lambda^n
$$
for fixed $C_0$. Indeed $j<b$ eventually. At orders $1\le l\le n$ the erased fraction is at most $\mathcal W l/L_\lambda^l$ by summing the free higher digits. For $l>n$ there is no positive multiple with index this small since $C_0 T_b=o(b)$. The initial polynomial height has negligible weight relative to $L_\lambda^n$ as $h\to\infty$ at fixed large $b$.

On the clock side the total unmodified weight is at most $T_b L_\lambda^n$. The shorter end groups in all complete aligned lists cost $O_{p,\lambda,M}(T_b L_\lambda^{n-1}+1)$, by summing over the prefixes of the lists. A partial first or last block is covered by the same bound using the proof of (6) with the corresponding partial clock interval. Stop at the peak. Summing (8), including the negligible errors and allowing one incomplete spatial interval, bounds the normalized peak by $K_{p-1}^+(\lambda)e^{\lambda A}$ plus the tolerance of the tails, $O_{p,\lambda}(1/M)$ and vanishing terms. One may first stop at $C_0 T_b bP$ with a sufficiently large fixed $C_0$ to exclude that level. Take $M$ arbitrarily large after the tail cutoffs, then the tolerance arbitrarily small. Finally let $p$ tend to infinity using (3) of RotationStep. This proves (4).

For a time interval $[0,C P]$ with fixed $C$, use instead at most $\lceil C\rceil$ aligned clock intervals. The proof gives a weight budget with this factor in place of $T_b$. If $A\le\Xi(\mu)-\epsilon$, choose $\lambda$ so large that $\lceil C\rceil e^{-\lambda\epsilon}<1/4$. The first half of a spatial interval of length $bP$ has weight bounded below by a positive fraction of $L_\lambda^n$, for example at least $0.4 L_\lambda^n$ for sufficiently large $b$ by summing the first $\lfloor b/2\rfloor$ leading digits. For an initial height $o_h(bP)$ the starting weight is still negligible: cover its normalized initial interval by a fixed small power fraction and then shrink that fraction. This proves the upper assertion by subsequences and continuity of $\Xi$. The same proof excludes any fixed positive fraction of the target by choosing the budget sufficiently small. $\square$

See [the phase count](../rivers/FrontCount.md) for the two uses of the threshold on a physical label. The [finite checks](verify_rotation_step.py) include the two prefix identities and the recovery comparison.
