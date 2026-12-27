# Long strings in repeated cells at each individual order

In [ExactGrid](ExactGrid.md) the order average lets us use all coefficients in a compact interval at once. Here the order can be **any** sufficiently large integer. We count the coefficients themselves, and the exceptional terminal values, using two consecutive visits without a hold.

Keep $B=b^n$, $V=B/b$, $W=V/b$, $D=b-1$, $\beta=\Xi+\Lambda$ and $K=\beta b/\log b$. Use (1) of ExactGrid with $L=j$, setting $G_j(z)=y(B)-B$ and iterating at the same $j$ and order. As there use a nonzero stable cycle and one minimal rotation orbit of size $u$. Put
$$
   I=(l_0,l_1)=(\eta K V/4,M K V),\qquad \eta K\le j\le (1-\eta)K
$$
with $0<\eta<1/4$, with the invariant ends as in [RepeatedCells](RepeatedCells.md). The phase of a state $z$ is $z+C+j-1\bmod D$. Throughout take all sufficiently large bases, then all sufficiently large orders at each base.

For an integer $T\ge1$ let $E_j(T)$ count the distinct endpoints $w$ of trajectories from the allowed input range in RepeatedCells with
$$
                w=G_j^l(z),\qquad l\ge T,\qquad
                          l_1\le w<B-D_b n .                       \tag{1}
$$
For a phase $p$ let $H_j(p)$ count the different states **of that phase** at the end of a string of $u+1$ transitions staying in $I$, including its initial and final states. We can use exactly this length since longer strings can be shortened from the beginning.

**Theorem.** For any single $j$ in the indicated range and $T\ge10$,
$$
                         E_j(T)\ll_\eta \frac{u}{T\beta^2}.          \tag{2}
$$
For any fixed $k\ge1$ and any compact interval $J\subset(1/(k+1),1/k)$, restrict $j/K$ also to $J$. Over **all** such $j$,
$$
 \boxed{\quad
      \sum_j\max_p H_j(p)\ll_J \beta^{-4},\qquad
      \sum_j E_j(T)\ll_J
                \frac{u^2}{\beta^4 T\min(T,u)}\quad (T\ge10).
       \quad}                                                       \tag{3}
$$
The constants may also depend on $\eta,M$. In particular, cycles staying in $I$ at any of these coefficients have total length $O_J(u/\beta^4)$ and total number $O_J(1/\beta^4)$.

With $T=\lceil b/3\rceil$, (2) implies there are **no** endpoints (1) anywhere in the original range if $u<c_\eta b$ for a sufficiently small constant $c_\eta>0$. For the remaining orbits, (3) bounds their total number over $j/K\in J$ by a constant. Even including all reciprocal thresholds, the number of pairs $(j,w)$ in (1) on the whole cycle is $o(K)$, uniformly at every sufficiently large order. This last conclusion allows a growing error near the thresholds.

## 1. Visiting a prescribed range before the hit

Consider a transition from $z$ to $w$ both in $I$. We use the time window (4) of ExactGrid, with $q=j+1+v$, $v=C-c_r$, $c_r$ the first exact unit coefficient on this orbit. For integers $i\ge0$ write
$$
                     p_i=j-i,\qquad Z_i=y(iV)+p_iV .
$$
Use cuts with $p_i/K$ in a fixed compact interval inside $(0,1)$. They are before the hit of $B$, and the depth stays positive up to this hit. As in [SeparatingStates, (3)](SeparatingStates.md), the remaining time is $(p_i+o_b(K))V$. An unbounded initial height in units of $KV$ would give an earlier hit by the large-entry estimate of [HarmonicHolds](HarmonicHolds.md). The lower passage bound excludes a limiting parameter at most one. Therefore [UniformHarmonic](../comparison/UniformHarmonic.md) gives
$$
   \frac{\lfloor Z_i/V\rfloor}{K}
           =\Phi^{-1}(p_i/K)+o_b(1)
           =1+H_k-k p_i/K+o_b(1)                                  \tag{4}
$$
when $p_i/K$ is inside $(1/(k+1),1/k)$. The normalized phase at the cut is $Z_i+C-1\bmod D$. Each segment to the next cut applies the very same function
$$
  G_V(Z)=Y(V)-V,\quad Y(0)=Z,\quad
                 Y'=Y+S_{n-1}(Y)+C-s_b(t) .
$$
Indeed up to the hit the state is in $[0,B)$, so the position digit and the time digit can be translated exactly. By [HarmonicSteps, Section 4](HarmonicSteps.md), on a compact interior part of this range the integer index $\lfloor Z_i/V\rfloor$ increases by $k$ at each step, with at most one increase by $k-1$.

For (3), choose $\alpha\in(1/(k+1),\min J)$ and
$$
           A=\lfloor (1+H_k-k\alpha)K\rfloor .
$$
Record the first visit at index at least $A$, writing $(Z,p)=(Z_i,p_i)$ and $a=\lfloor Z/V\rfloor$. There are fixed positive margins on both sides of this visit by (4). The whole string from the initial cut until this visit lies in the same harmonic interval. Consequently
$$
                  A\le a<A+k,\qquad
          (k+1)j=a+kp+e-\lfloor z/V\rfloor,\qquad e\in\{0,1\}.       \tag{5}
$$
For the single-coefficient assertion (2) choose instead any fixed interval strictly below $\eta$ in one open reciprocal band, use its interior for $\alpha$, and take the first visit at index at least $A$ **after entering that interval**. The assertion about $a$ still holds and we do not require the identity in (5).

## 2. Counting records at this visit

We claim that the number of different pairs $(Z,p)$ over all the relevant transitions in either choice is
$$
                              O(u/\beta^2).                          \tag{6}
$$
First recall the two bounds of SeparatingStates, Section 2. For a fixed $Z$ the possible $p$ have diameter at most two. In fact the two positive pre-hit paths for $p,p+l$ differ by $lV$ until the first hit on the path with the smaller $p$. Their translated upper clock endpoints are $(p+1+v)V$ and $(p+l+1+v)V$. At the former clock, if $l\ge3$, the second path still has at least $(b-l-1)V+2b$ by the reverse bound. The coefficient above this pivot is $c_r+D-1$, so the path reaches $B$ within less than $V$ more clocks. This contradicts the strictly open lower endpoint for the second path.

For a fixed $(Z,p)$ the possible integers $\lfloor w/V\rfloor$ have diameter at most two. Indeed from the cut on the coefficient is $C+p$ with initial position $Z-pV$, and horizons $(b-i)V$ vary only over the last $O(K)$ cells of the clock. After subtracting $B$ in position the endpoint coefficient is $C+p+1$. Between two such endpoints the loss is $o_n(V)$ at fixed base by complementation. For the gain use the least multiple of $V$ at or above the earlier endpoint. The clock digit is $b-O(K)$, while the position digit at this pivot is $O(K)$. The excess coefficient is at most $-\lceil D/2\rceil-3$, giving at most $O_b(n)$ further excess by the ceiling in [SpeedB](../comparison/SpeedB.md). This is (4) of SeparatingStates. At a fixed $j$ the terminal value $w$ is determined exactly.

It remains to count $Z$. We use the following observation for any fixed index $J_0$ with $J_0/K$ in a compact subinterval of $(H_k,H_{k+1})$. Small positive outputs
$$
           G_B(Z')=(J_0+k)B+w',\qquad
    \lfloor Z'/B\rfloor=J_0,\qquad \epsilon KV\le w'\le M'KV
                                                                    \tag{7}
$$
have at most $O(u/\beta^2)$ possible values on this orbit for any fixed $0<\epsilon<M'$. Here $G_B$ denotes the same normalized comparison as $G_V$ at scale $B$.

To see this, (7) requires $k+1$ removals. By [HarmonicSteps, Section 2](HarmonicSteps.md) the parameter $X'=J_0/K-t_1/(KV)$ after the first removal tends to $H_k$ in the sense $X'=H_k+o_b(1)$. Outside this case the remainder would be at least $B/2$. The $k$th removal is at $(J_0/K-1+o_b(1))KV$. Set $L'=J_0+k$. After this removal and before the last one the coefficient is $C+L'$. The clock window for the last removal follows exactly as in SeparatingStates, (2), with $q=L'+1+v$. The argument there uses only the last crossing and the final small positive range. Thus for the cuts $(L'-i)/K\in[0.52,0.96]$ the proof of (3) there applies between the two removals. These cuts lie in the **first** harmonic interval regardless of $k$.

Use [GridTransport, Section 4](GridTransport.md) with its twelve indices on this orbit. In its proof the regular count is bounded by three times the first-interval rank at $\lfloor1.43K\rfloor+2$. This rank on the orbit is $O(u/\beta^2)$ by [CoefficientSweep, Sections 1–3](CoefficientSweep.md), restricting its finite sum and both projections to this orbit. Equivalently one may use [HarmonicRanks](HarmonicRanks.md) at $k=1$, since the regular inputs are within $o_b(K)$ cells of the required center. In the nonregular count the auxiliary union at first-interval indices satisfies $E_n\le O(u/\beta^2)+E_{n-1}/4$ by the same twelve visits, hence eventually $E_n\ll u/\beta^2$. For the single index in (7) one more application gives (7)'s bound. No physical hold is used and all the time shifts are multiples of a sufficiently large power of $b$, preserving the orbit.

Return to $Z$. Take its second predecessor in the normalized string. If that predecessor has remainder at least $V/2$, its successor at index $J_1$ also has large remainder. In the form $(J_1+1)V+z'$ we have
$$
             -z'/(KW)=d((J_1+1)/K)+o_b(1)
$$
by (4) of HarmonicSteps, where $d(X)=X-(k+1)(X-H_k)$. Indeed the preceding index differs from $J_1+1$ by only $k+1$ and the large remainder gives residual $(k+1)(X-H_k)+o_b(1)$. Thus the next visit uses an output of HarmonicRanks at $J_1+1$ and scale $V$, up to a fixed translation.

Otherwise the third predecessor has small remainder too. At its index $J_2$ that remainder $x$ must have
$$
          x/(KW)=\Phi^{-1}(J_2/K-H_k)-J_2/K+o_b(1).
$$
Away from this value the second predecessor would have large remainder, by HarmonicSteps. The right side before the error is strictly positive and bounded on the compact range, since $J_2/K-H_k$ is strictly between zero and $1/(k+1)$. Its own incoming increment was $k$, since a short increment always gives a large remainder. This third predecessor is therefore an output counted in (7) at scale $V$ and determines $Z$ three steps later. All these predecessors exist well inside the chosen band. There are $O_k(1)$ possible indices for each. This proves (6).

## 3. Determinism and the orbit count

Mark a record $(Z,p)$ by $\xi=\sigma^{pV}(Z+C-1\bmod D)$. This equals $\sigma^{jV}$ times the initial phase, so consecutive records along the same $G_j$ trajectory have tags related by $\gamma=\sigma^B$, one cycle of length $u$. Let $n_\xi$ count distinct records with tag $\xi$, over the full set in (6).

At fixed $j$ any one record determines the next state. For (1) a trajectory enters the upper range $[l_1,\infty)$ at most two steps before its endpoint. Before that it remains in $I$, by invariance of the lower end. Its states there cannot repeat, and the same record cannot occur twice since that would repeat an output in $I$. Each record determines the first upper arrival and allows at most three endpoints. We can use at least $T/2$ intermediate transitions per endpoint. This proves (2).

For (3) an ordered pair of successive records admits at most two different $j$. In (5) for the second record, the starting state is the first output $w$. Its possible floors have diameter at most two, so the right side has diameter at most three. There are at most two multiples of $k+1$ in such an interval. Knowing $j$ and the first record determines the rest of the trajectory.

Choose for each $j$ a phase maximizing $H_j(p)$. Use one realizing string for each of the counted states. For any fixed tag $\xi$, each string supplies exactly one pair with first tag $\xi$ among its $u$ pairs. Given the records of that pair and one candidate $j$, its distance from the end is determined modulo $u$ by the chosen final phase, hence determined exactly. Thus
$$
               \sum_j\max_p H_j(p)\le 2 n_\xi n_{\gamma\xi}.
$$
Taking a tag for which $n_\xi+n_{\gamma\xi}$ is at most its mean and using (6) gives the first conclusion. On each cycle in $I$ all phases are represented equally, at least once per phase, which gives both cycle assertions.

Finally take one path per endpoint of (1), using $t=\lfloor T/2\rfloor$ consecutive record pairs before the first upper arrival. There are enough pairs by the three-step upper bound. Let $f=\sum_j E_j(T)$ and let $M_\xi$ count uses with first tag $\xi$. A pair never repeats on one path and admits at most two $j$ and three endpoints for each. Thus
$$
          \sum_\xi M_\xi=tf,\quad
          M_\xi\le f\lceil t/u\rceil,\qquad
          M_\xi\le6 n_\xi n_{\gamma\xi}.
$$
For $f>0$,
$$
       \frac{tf}{\sqrt{f\lceil t/u\rceil}}
         \le\sum_\xi\sqrt{M_\xi}\le\sqrt6\sum_\xi n_\xi .
$$
Together with (6) this proves (3).

If the full period is below $b^{3/4}$, (2) with $T=\lceil b/3\rceil$ tends to zero since $\beta\gg(\log b)^{-2}$. Otherwise $\beta\gg1$ and (2) vanishes by integrality for $u<c_\eta b$. There are at most $1/c_\eta$ remaining orbits. Exclude fixed neighborhoods of total length $\epsilon$ of the finitely many reciprocal thresholds in the normalized range. On the remaining compact pieces (3) gives $O_{\eta,\epsilon}(1)$ endpoints. The excluded indices contribute at most $O_\eta(\epsilon K+1)$ by (2). Send $\epsilon$ to zero to get the asserted $o(K)$ bound. $\square$

The [checks](verify_repeated_visits.py) test index recovery, consecutive tags, reconstruction from a chosen terminal phase and the counting inequalities.
