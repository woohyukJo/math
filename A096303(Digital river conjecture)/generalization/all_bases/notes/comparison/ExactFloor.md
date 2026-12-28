# A growth test using only exact trajectories

**Status.** Hand proof candidate. The new threshold is defined using finite peaks. We do not assume that the ordered upper threshold equals the first exact macroscopic coefficient. No lower cutoff on the base beyond the existence of the specified nonzero cycle is needed.

Fix $b\ge4$, $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$, $F(x)=x+s(x)$. Fix a nonzero stable doubling cycle modulo $D$ and one minimal orbit $\mathcal P$ under multiplication by $2^{b^n}$ for all sufficiently large $n$. For $p\in\mathcal P$ use
$$
     x(t+1)=F(x(t))+a-s(t),\qquad
                   x(t)-t+a-1\equiv2^t p\pmod D .                  \tag{1}
$$
Stop at a negative output. A floor $H$ allows any nonnegative entry up to $H$ at an arbitrary clock. Let $K_a(H;p)$ denote the largest attainable height in the sense of a supremum, enlarged to include $H$. Write $K_a(H)$ for its maximum over $p$. All constants can depend on the fixed comparison data. Put
$$
                E(z)=\sqrt{(1+z)\log\log(10+z)}.
$$

## 1. The result

There is a first integer $a_{\rm f}$ at which the family of peaks is not bounded linearly in $H$. Let $a_0$ denote the first growing coefficient of [GrowthEquivalence](GrowthEquivalence.md) on the same orbit and $a_*$ the first exact macroscopic coefficient of [ExactAttainment](ExactAttainment.md). Then
$$
                    a_0\le a_{\rm f}\le a_* .
$$
For $b\ge11$ one can enclose this entire interval in $[1-\lceil3b/8\rceil,\lceil b/3\rceil]$ by [UpperDigit](UpperDigit.md).

**Theorem.**

1. Below $a_{\rm f}$, $K_a(H)\le bH+O((1+\log H)^{16})$ and a finite test of exact updates proves the linear bound. At $a_{\rm f}$ an entry at height at most $H$ and clock at least
$$
              U(H)=(H+2)\exp(C E(\log\log(H+3)))                   \tag{2}
$$
still has peak $O(1+H)$ for a sufficiently large fixed $C$.
2. In every interval $N\le h\le 2N$ of large integer heights, with at most $O(E(\log N))$ exceptions, there is a common clock exponent $n=n(h)$ for which
$$
          h-O(1)\le n\le h+O(E(\log h)).
$$
For **every** $p\in\mathcal P$ at coefficient $a=a_{\rm f}$ there is a nonnegative exact portion in (1) with
$$
 \begin{gathered}
     0\le t_0\le U(C_1 h),\qquad 0\le x(t_0)\le Dh+a-2,\\
             x(t)\ge b^h-(h+1)^4
                \quad\text{at some }t\le b^n .                    \tag{3}
 \end{gathered}
$$
3. In particular for every sufficiently large $H$, not just a sequence,
$$
       \boxed{\qquad \log_b K_{a_{\rm f}}(H;p)
                           \ge H/D-O(E(\log H))\qquad}              \tag{4}
$$
in each phase. The bound is also true for $K_a(H)$ at any larger coefficient. If $a_{\rm f}<a_*$, the clock gaps $n(h)-h$ in (3) must tend to infinity.

The point of (3) is the floor $Dh+a-2$. It is the actual upper size of a fresh launch across a matched pivot of order $h$. The proof uses the same floor for a whole interval of heights during the first search. Projection from an adjacent height then removes the larger search floor. We never repeat a modified piece of an upper path.

## 2. Exact bounded tests

Choose $s_0$ so the powers from $s_0$ onwards preserve the orbit. Call an integer $a$ bounded by the test if at some $r\ge\max(20,s_0,|a+1|+2)$ the following holds. On $0\le t<b^{4r+2}$ from floor $b^r$ require every **exact** portion at every integer $-Dr<c\le a$ with its own phase condition to have peak at most $2b^{2r}$ and endpoint at most $b^r$ if present at the final clock. Arbitrary new entries are allowed. Smaller coefficients keep this floor invariant by the elementary digit bound. This is a finite question. One may retain the entire set of reachable integers at each phase. Retaining only the maximum has not been justified for (1).

Here and in the sequel two elementary points are needed to transfer proofs from inequalities to equalities.

* A finite path at $c\le a$ can be embedded unchanged at $a$ by adding $Jb^k$ to the clocks, with $k\ge s_0$ large enough to contain the whole original clock range below $b^k$, and $s(J)=a-c$. The digits then add exactly and the new phase parameter is rotated within $\mathcal P$. This proves monotonicity of the peak over the orbit. It makes no comparison of two prescribed exact trajectories.
* On a clock block with prefix $j$ remove its whole aligned start and subtract $s(j)$ from the coefficient. On a nonnegative spatial excess above a power $P$ add one to the coefficient, **stopping at the first attainment of excess $P$**. The spatial digits before that output add exactly. For a general matched spatial prefix $iP$ the addition is $s(i)$ under the same stopping convention. Subtraction of both prefixes preserves the phase expression, with the parameter rotated by the removed clock. The estimates below that use this operation bound the excess strictly below the stopping height, or stop at that very crossing.

If the test succeeds, Section 1 of [FiniteBounds](../common/FiniteBounds.md) applies with these changes. For clarity, at higher floor $b^l$ it uses the power $P=b^{6l}$ and the lower floor $b^{l'}$, where $l'=\max(r,\lceil\log_b(6Dl+|a+1|+2)\rceil)$. In the initial clock block of the earlier return length the spatial pivot is not reached. In every other block the nonzero time prefix pays for the spatial unit and the entry and return estimates at $l'$ apply. The earlier peak there is strictly below $P$ by (2) of FiniteBounds. Thus the second operation is exact, and endpoint return follows by the same last-clock calculation. For the linear bound start at arbitrary $H$ and take the first power above $H+(1+\log_b H)^{16}$. Fresh entries to its excess are $O(1+\log H)$ and all are late enough for those polynomial estimates. Their peaks are $O((1+\log H)^6)$, below the pivot. This proves the first linear assertion. The same proof works simultaneously at all coefficients through $a$.

Conversely suppose the test never succeeds at $a$. As in [GrowthGap, Section 2](GrowthGap.md), for large $H$ put
$$
 r=\left\lfloor(H-|a|-3)/(2D)\right\rfloor,\qquad
 n=2r-\lceil\log_b(8H)\rceil,\qquad
 l=\left\lfloor\tfrac23(n-(|a|+2)/D)\right\rfloor .
$$
If the exact peaks on the first $b^n$ clocks from floor $H$ at all coefficients through $a$ were at most $b^l$, the final digit return in GrowthGap, (3), would restore the floor. Clock prefixes concatenate this bound on all later blocks. Now start below or at $b^r$, with pivot $b^{2r}$. The first $b^n$ inputs cannot cross it by the gain bound $H$. Every later excess starts at most at $H$ and stays at most at $b^l<b^{2r}$ by the same test on the local clock. This gives peak at most $2b^{2r}$, with return at $b^{4r+2}$ by that same final digit return. It would be a successful bounded test, a contradiction. Consequently $K_a(H)\ge b^{2H/(3D)-O(\log H)}$ by the first operation. This proves the test dichotomy.

At sufficiently negative coefficients the unrestricted linear bound of [CriticalSpeed, Section 1](CriticalSpeed.md) applies. At sufficiently positive coefficients the ordinary recovery estimate in [AnyStride](AnyStride.md) gives growth. Thus $a_{\rm f}$ exists. The ordering of the three thresholds follows from inclusion in the ordered upper rule and the exclusion of a nonzero macroscopic limit by a uniform linear bound.

## 3. Delayed entries and a persistent gap

Put $a=a_{\rm f}$. For a floor $H$ at coefficient $a-1$ the linear estimate and the final return calculation give an aligned block of length $O(H^2)$ on which the peak is $O(1+H)$ with return to the floor. In fact the length
$$
                   H\exp(O(E(\log(H+2))))
$$
suffices by [AdaptivePrefixes, Section 4](AdaptivePrefixes.md), taking a ceiling equal to the linear bound. A partial first block has the same endpoint return, including a late fresh entry, by the restart version there with the floor rounded up to a power of $b$. Thus after this clock at coefficient $a$, the nonzero prefix removal gives the same linear peak.

Let $Q=b^j$ and $S=b^n$ with $j$ large. We claim
$$
 n-j\ge C_2 E(\log(j+2)),\quad x(S)\le Q-j^3
     \quad\Longrightarrow\quad
            x(t)\le Q+O(j)\quad(t\ge S)                            \tag{5}
$$
through the available portion. On $[S,bS)$ remove $S$ in time and $Q$ in position on an excess. The clock weight drops by exactly one on this entire range and the effective coefficient is $a$. An entry of size $O(j)$ is delayed by $\gg j^2$ local clocks by the single-step bound below $Q$. This exceeds the preceding return length for that floor, giving the linear peak and excluding excess $Q$. To restore the gap at $bS$, apply the last decreasing word of [ClockRates, Section 3](ClockRates.md) as in [SurvivorRecursion, (3)](SurvivorRecursion.md). Its clipped complement uses only an inequality satisfied by the actual path. The input hypotheses follow from the just-proved bound throughout $[S,bS]$. Thus $x(bS)\le Q-j^3$ whenever this endpoint is present. Repetition proves (5).

Finally an entry of size $H$ after (2) lies in a partial power interval $[S,bS)$ where removal of $S$ alone gives the linear bound at $a-1$. Choose $Q$ the first sufficiently large power above twice that bound. Then $j=\log_b(2+H)+O(1)$ and the endpoint $bS$ satisfies (5) by the choice of $C$ in (2). This proves the claimed uniform delayed bound. Rounding up the fixed constants handles bounded floors.

## 4. Simultaneous search and subdivision

For all $N\le h\le2N+1$ use one floor $H_*=N^6$. Let $n(h)$ be least so that some allowed exact portion from $H_*$ attains $b^h-h^4$ by clock $b^{n(h)}$. There is a path from this floor attaining $2b^h$ by Section 2. The linear step estimate of [LinearComparison](LinearComparison.md) bounds $n(h)$ from below by $h-O(1)$. For the upper bound use (5) at $j=h$ and $n=h+\lceil C_2 E(\log(h+2))\rceil$. A path to $2b^h$ must already have entered by this power by (2), and if still short of $b^h-h^4$ throughout, it cannot reach $2b^h$ later. This proves the bounds on $n(h)$.

Put $P=b^h$, $T=b^{n(h)}$. Every such exact portion through clock $T$ satisfies
$$
               x(t)<P-h^4\quad(t\le T/b),\qquad
               x(t)\le P+O(h)\quad(t\le T).                        \tag{6}
$$
The first assertion is minimality. On $[T/b,T)$ use the exact excess over $P$ with the clock translated by $T/b$. The coefficient is again $a$, and the crossing from below enters at $O(h)$ after a delay $\gg h^3$ on this local clock. The delayed bound excludes a first excess $P$ and gives (6). A later original entry from $H_*$ has the same delay before reaching the pivot. All constants are independent of the particular height in the range.

It follows that $n(h+1)\ge n(h)+1$ for $N\le h\le2N$. The nondecreasing integers $n(h)-h$ vary over an interval of length $O(E(\log N))$. Apart from that many heights, therefore, $n(h+1)=n(h)+1$. Fix such a height and use a witness reaching
$$
                         bP-(h+1)^4\quad\text{by } bT .             \tag{7}
$$
Stop at this attainment. In the $j$th clock interval $[jT,(j+1)T]$, $0\le j<b$, subtract $jT,jP$ from the coordinates. Whenever the excess is in $[0,P)$ the comparison is exact. We will prove both cell bounds
$$
 \begin{split}
 x(t)&\le(j+1)P+O(h)\qquad (jT\le t\le(j+1)T),\\
            jP-h^4\le x(jT)&\le jP+O(1)\qquad (1\le j<b).         \tag{8}
 \end{split}
$$

For the first line use induction over the cells. Inherited positive excess is at most $O(h)$ and a fresh one is at most $Dh+O_b(1)$, both below $H_*$. Apply (6) on the translated nonnegative portions **up to their first hit of $P$**. On later excesses above $(j+1)P$, the same proof as in (6) applies directly. Indeed the first crossing is delayed from $jT+T/b$ by $\gg h^3$ since the state there or earlier has not reached $(j+1)P-h^4$. The time prefix now has sum $j+1$ and the position prefix has sum $j+1$ when $j+1<b$. For the last cell we already stop short of this pivot or on its first crossing. Thus (2) bounds these new exact excesses by $O(h)$ before any possible next spatial carry.

For the sharper endpoint bound in the second line, just before $jT$ the last fixed number $L$ of inputs have time digit sums at least $Dn(h)-O_{b,L}(1)$. An inherited excess over $jP$ of size $O(h)$ loses at least $Dh/2$ at every such step on that side. A fresh crossing on these clocks gives excess at most $D(h-n(h))+O_{b,L}(1)=O(1)$ from above, by the digit bound below $jP$ and the lower bound for $n(h)$. Choose $L$ larger than twice the implied coefficient of $h$ in the first line divided by $D$, plus four. This proves the endpoint upper bound even on a portion starting inside the final clocks.

If $x(jT)<jP-h^4$, or the path has not yet entered at this cut, reaching $jP$ in its cell requires $\gg h^3$ clocks from its beginning. By (2) the peak there is at most $jP+O(h)$. This restores the same gap at the next cut, contradicting (7) by iteration. The first line rules out (7) before the last cell. This proves (8).

## 5. The size and phases of the launches

For each $1\le j<b$, follow the final nonnegative excess over $jP$ up to the first attainment of $(j+1)P-(h+1)^4$ in this cell, available by (7)–(8). Use the state at the left boundary if the portion was already present. Its initial height there is at most $O(1)$ by (8). In case of a new crossing in the cell the height is at most
$$
          (-1)+(j-1)+Dh+a-j=Dh+a-2 ,
$$
since an input below $jP$ has digit sum at most $j-1+Dh$ and the clock prefix contributes at least $j$. Thus the entry bound in (3) holds uniformly. The delay bound follows from (2), since a peak $O(h)$ would not suffice. Subtracting $jP,jT$ until this first attainment is exact. These operations give parameters $2^{jT}p_0$ for the parameter $p_0$ of (7). They cover the entire minimal orbit because it is transitive under $2^T$ and has size at most $b-2$. This proves (3).

For a given large $H$, choose $h$ at or immediately below $\lfloor(H-a+2)/D\rfloor$ outside the exceptional set of Section 4. One may take $N$ to be the ceiling of half that last integer. The loss in $h$ is $O(E(\log H))$. Then $Dh+a-2\le H$ and $b^h-(h+1)^4\ge b^{h-1}$, proving (4). Finally any bounded subsequence of $n(h)-h$ as $h$ tends to infinity supplies a nonzero record limit from zero, directly by (3). This proves the last assertion. $\square$

## 6. What this leaves open

The proof of [GrowthEquivalence, Sections 4–5](GrowthEquivalence.md) clips states and repeats a piece using an inequality at a higher carry. Neither operation is imposed here. In particular, (4) allows the possibility that $K_{a_{\rm f}}(H)$ is finite for every fixed $H$ and grows very rapidly with $H$. The nonnegative portions for different powers in (3) can be different paths. A bound on the gaps $n(h)-h$ on just one infinite subsequence would give $a_{\rm f}=a_*$ and then an ordinary infinite path by ExactAttainment.

The [checks](verify_exact_floor.py) test the exact prefix rules, coordinate changes, phase coverage and the exceptional-index count. The assertion about infinite heights is the hand argument above.
