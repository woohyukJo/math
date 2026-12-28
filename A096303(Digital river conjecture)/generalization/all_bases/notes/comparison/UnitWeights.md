# First unit speeds at fixed bases and the cost of a delayed launch

**Status.** Hand proof candidate at a fixed base. We replace the finite-peak coefficients of [LaunchRectangles](../rivers/LaunchRectangles.md) by the first actual unit speeds. The two thresholds can differ. If their difference is $m_i>0$, we use $m_i+1$ extra spatial cells. The earlier proof in [FirstUnitCoefficient](FirstUnitCoefficient.md) uses three extra cells per unit of difference and asymptotic estimates on the base.

Use $b\ge11$, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$. On the negative stable lift of a nonzero doubling label keep the orbits $\mathcal P_i$ of LaunchRectangles. At each integer $a$ the comparison on orbit $i$ is
$$
             x(t+1)=F(x(t))+a-s(t),\qquad
                         x(t)-t+a-1\equiv2^t p\bmod D,\quad p\in\mathcal P_i .
                                                                    \tag{1}
$$
Only nonnegative portions are used. Let $c_i$ be the exact finite-peak threshold of [ExactFloor](ExactFloor.md), $g_i$ the first speed-$b$ line coefficient, $c=\min c_i$, $g=\min g_i$. Let $\max c_i\le C\le\lceil b/3\rceil$, $\Delta=C-c$.

## 1. Comparison result

Assume a weight $0<r<1$ satisfies
$$
       L_r r^{g-c}\le1,\qquad
       r^{-\Delta-2}+r^b<1+r,\qquad L_z=\sum_{d=0}^D z^d .          \tag{2}
$$
Suppose at $C$ on each orbit some nonnegative portions from $o(S)$ reach at least $S-o(S)$ by clock $S$ along unbounded powers $S=b^n$. This follows in particular from the common early exit condition of [WeightedBridge](../rivers/WeightedBridge.md).

There is a first coefficient $a_i\in[c_i,C]$ admitting a unit line on each orbit. It is also the least coefficient admitting an infinite ordinary trajectory of speed one. At $a_i$ there is exactly one stabilized record for every tag, either a hit of strictly positive lead or a bounded miss. A miss of tag $p$ forces success at all sufficiently large inputs of parameter $p$ at clocks zero and one. Here success means nonnegative continuation with $x(t)/t\to1$.

Put $m_i=a_i-c_i$. If $m_i>0$ and
$$
            r^{-\Delta-2}+r^b<1+r^{m_i+1},                         \tag{3}
$$
then for some $\epsilon>0$, $K>0$ and all sufficiently large powers $S$, at $a_i$ every entry at a clock $t_0\le bS$ satisfying $t_0\ge K(1+x(t_0))$ has
$$
                   \boxed{\quad\text{peak through }bS
                                   \ \le\ (m_i+1-\epsilon)S .\quad}  \tag{4}
$$
A stopped path is included. The constants depend on the fixed comparison data. At $m_i=0$ the delayed linear estimate of ExactFloor will be used instead.

## 2. Squaring the weight

Write $z=r^2$, $L=L_z$ and $p_z=\log L/(-\log z)$. Two strict inequalities are
$$
                \Delta<p_z,\qquad 2p_z<g-c .                       \tag{5}
$$
For the first use $L\ge5r^4$ by the arithmetic and geometric means on the first five terms, and $r^{-2\Delta}<4r^4$ by (2). For the second use $L<L_r$.

For any coefficient $a$, in the cumulative mass $V_z$ of [BernoulliLines](BernoulliLines.md) a slope $b^v$ at line coefficient $A$ contributes the bound $z^{A-a}L^v$ to the derivative. For **every nonunit slope** this is bounded by
$$
                              z^{c-a}/L .                           \tag{5a}
$$
For $v\le-1$ use $A\ge c$ by ExactFloor. For $v\ge1$ we have $A\ge c+v(g-c)$ by the speed-$b$ definition and the higher-slope comparison of WeightedBridge, Section 2. Now use (5). This is a bound on the derivative contributions in BernoulliLines, (3), so it applies to total increments if every unit line also has contribution at most (5a), or if the unit term is separately included in the maximum.

At $a=C$ the bound (5a) is strictly less than one. If no unit line existed through $C$, all unit terms would be at most $z<1$ as well. A scaled limit from the hypothesis of Section 1 would contradict the resulting strict contraction between zero and one. Hence a first $a_i$ exists. At $a_i$ the unit line has strict support, since (5) persists on an open interval of weights. Apply [SupportedRecords](SupportedRecords.md) to obtain actual trajectories, stabilized records and the signed permutations. [ThirdPassage](ThirdPassage.md) excludes zero lead at $a_i\le C$ on the nonzero label, proving uniqueness. A smaller coefficient with an actual trajectory of speed one would already supply the corresponding line.

For a miss $[e]$ of tag $p$ the signed permutation at order $n$ produces $Dn+a_i-2-F(e)$ at clock one. The ordinary launch works as in LaunchRectangles, Section 2, with one change. To exclude a negative output followed by a fresh start later than $K_1 n$ use [TwoWeights, (3)](TwoWeights.md) at this supported line, with $K_1$ sufficiently large. The fresh height is at most $Dn+O_b(1)$, so the resulting uniform fractional gap at the next power contradicts its prescribed record. Protection through $K_1 n$ follows as there by the reverse estimate of [AnyStride](AnyStride.md). The launches exhaust the tail at clock one, which gives the assertion also at clock zero.

## 3. The first cell and the rest of the interval

Use $m=m_i\ge1$ locally in this section. Choose the unique $0<y<1$ with $L_y y^m=1$. At coefficient $a_i$ the cumulative mass $V_y$ has Lipschitz constant one in the sense of BernoulliLines, (4). Indeed the supporting parameter is now $m$. At a negative exponent the line coefficient is at least $c_i=a_i-m$, which suffices for every such exponent. Positive exponents are covered by (5) of Section 2 in its parameter form $\Delta<p_z<(g-c)/2$ and the same higher-slope bounds. The unit term uses the definition of $a_i$.

We claim that on $[T,bT]$ at $a_i$ a nonnegative portion entering at any clock with height at most $(m+1)T/b$ has peak at most $(m+1-\epsilon)T$, uniformly at large powers $T$. On $[T,2T)$ remove $T$ from the clock, giving $a_i-1$. A first hit of $T$ is impossible by local time $(m/b+\delta)T$ for a sufficiently small fixed $\delta>0$. In fact, at weight $r$ the increment bound at coefficient $a_i-1$ has constant at most $r^{1-m}$ by [WeightedBridge, Section 2](../rivers/WeightedBridge.md) applied on the orbit. At local time $mT/b$ the required strict inequality is
$$
             V_r((m+1)/b)+r^{1-m}V_r(m/b)<1
           \quad\Longleftrightarrow\quad
                        r^{1-m}+r^b<r+r^{m+1}.                     \tag{6}
$$
To see this multiply (3) by $r^3$, use $m\le\Delta$ and bound $(1-r^3)r^b$ by $(1-r^3)r^{m+1}$. Here $m+1<b$ follows from (2), since $r^{-b}+r^b\ge2$. Compactness and continuity give the stated extra time.

After a hit in this first cell, remove $T$ in space and $T+mT/b$ in time. The coefficient on an excess below $T$ is $a_i-m=c_i$. Each crossing starts with height $O_b(\log T)$ and delay at least $\delta T$. ExactFloor gives excess $O_b(\log T)$, proving the first-cell cap $T+O_b(\log T)$.

Now start the estimate at $2T$ with this cap, or with a later original entry. Use $V_y$ in units of $T$ through $bT$. The maximum possible limiting endpoint mass is
$$
          1+V_y(b)-V_y(2)=L_y-y<V_y(m+1).
$$
For the strict inequality use
$$
          y^{m+1}<y^b+y(1-y)
                      =y^b+y^{m+1}(1-y^b),
$$
which follows from $L_y y^m=1$. Thus a uniform $\epsilon>0$ works in the claim, also for the first cell. This is where the unit contribution at the **higher** coefficient $a_i$ is kept. On the first cell at $a_i-1$ it need not be dominated by the nonunit contributions.

Take $T\le t_0<bT$ and $K$ large enough to enter the claim. Its conclusion gives the required height at $bT$ for its next application. Repeat on consecutive powers up to $bS$. Entry exactly at $bS$ needs only the initial height bound. This proves (4).

## 4. Returning to physical blocks

Use all assumptions of [LaunchRectangles, (1)](../rivers/LaunchRectangles.md), including the common early test at $C$. Denote the width in that test by $W_0$. Put
$$
    L_i=\begin{cases}
              0,&m_i=0,\\
              m_i+1,&m_i\ge1 ,
          \end{cases}
    \qquad W_i=W_0-L_i,\qquad v_i'=C-a_i .
$$
Assume $W_i\ge1$ for every orbit. One may simply take $W_0\ge\Delta+2$ without knowing the $m_i$. Condition (3) follows when needed.

**Theorem.** The rectangle conclusion of LaunchRectangles holds using $v_i'$ and coefficient $a_i$ instead of $v_i$ and $c_i$, with the row in orbit $i$ having width $W_i$. In particular a necessary row has $a_i<C$ and **every tested phase has a positive-lead record at the first actual unit speed**. The unsuccessful launches in the row satisfy
$$
                   W_0 Q/b^2 < x(0)< v_i'Q,\qquad
      x(0)>W_0 Q/b\quad\text{except possibly in the last column}.    \tag{7}
$$
If some orbit has $a_i=C$ and $N\ge G$, where $G$ is the number of rotation orbits, the label therefore has one meeting class at every drift.

Here is the verification. Keep $Q=b^{h-1}$, $P=bQ$. We first need a cap at coefficient $a_i$ for a single cell of power length $S$. From height at most $W_0 S/b$ at any clock the peak is at most $S+O_b(\log S)$ through $S$. Indeed
$$
       V_r(W_0/b)+r^{-m_i}V_r((m_i+1)/b)<1
           \quad\Longleftrightarrow\quad
                      r^{-m_i}+r^b<r+r^{W_0}.
$$
The last inequality follows by multiplying the width test by $r^2$, as in (6). The next pivot therefore cannot be reached by $(m_i+1)S/b+\delta S$ for some $\delta>0$. Above the pivot remove $(m_i+1)S/b$ in time, giving $c_i$ on delayed crossings with height $O_b(\log S)$. This proves the cap by ExactFloor. The proof works on matched cells inside $[0,bS]$, since the higher carry of the spatial prefix at the last pivot can only lower that last coefficient.

Consequently a trajectory at coefficient $a_i$ entering at any clock from height at most $W_0 Q/b^2$, if present at $dQ$ for $2\le d<b$, satisfies
$$
             x(dQ)\le(1+L_i)Q+O_b(h)\qquad\text{or}\qquad
                                  x(dQ)\ge dQ-h^4 .                 \tag{8}
$$
In fact apply the cap at scale $Q/b$ to the $b$ successive cells up to $Q$. A first hit by $Q$ or a miss of deficit at most $h^4$ at that cut projects to a stabilized record at scale $Q/b$, and continues through $dQ$ by the permutations of SupportedRecords, exactly as in LaunchRectangles. Otherwise every crossing of $Q$ is delayed by $\gg_b h^3$ and has excess $O_b(h)$ at entry. Subtract $Q$ in both coordinates on the remaining inputs below $bQ$, and use (4) or the delayed bound of ExactFloor at $m_i=0$. This excludes any exit from the chart before the asserted bound, as $1+L_i\le W_0<b$.

For a successful launch at $a_i$, the high alternative by itself holds uniformly at all $dQ$, $1\le d<b$. A gap exceeding $h^4$ there delays every crossing in the following $Q$-cell. Use [SupportedRecords, (6)](SupportedRecords.md) on that cell after removing the two matching prefixes. The gap at the next cut is at least $\eta Q$ with $\eta>0$, so the argument repeats until $bQ$ and then at all subsequent orders. This contradicts speed one.

The admissible entrances in LaunchRectangles, Section 3, are unchanged. On the final unheld portion of block $j$ use $q=j+v_i'$ and $d=b-q$. A last hold at or after $qQ$ gives (8) with polynomial entry on the final nonnegative portion, hence an admissible arrival. A later sign change does the same. A last hold after $jQ$ is still necessary, so $v_i'>0$. Apply the same argument at the matched pivots $kQ$ after this translation, $0\le k<W_i$. The small outcome yields a terminal depth at most
$$
                        (k+1+L_i)Q+O_b(h)\le W_0 Q+O_b(h),
$$
inside the right allowance. The high outcome is inside the left allowance. The rest of the proof of LaunchRectangles, Section 4, now applies, with all large successes on miss tags supplied by Section 2 above. In particular $x(0)$ in (7) is the height at such a translated cut, and its upper bound follows by the common test at the higher spatial pivot. If this height is at most $W_0Q/b$, the cap at scale $Q$ makes the next translated height at most $O_b(h)$. This is impossible whenever that next column is also tested. This proves (7) and the theorem. $\square$

The [checks](verify_unit_weights.py) test the two changes of weight, the exact tail inequality, the translated digits at all three scales and the width accounting. The conclusions for unbounded orders use the hand argument.
