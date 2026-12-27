# A long transient at the ordered threshold before a failed entrance

Let $D=b-1$, $P=b^h$, $Q=P/b$, $R=Q/b$, $s=s_b$ and $F(x)=x+s(x)$. Fix the full negative stable lift $\mathcal P$ of a nonzero physical label of period $\ell$. Write $\sigma$ for doubling on the lift. Put $a_0,C,\Delta=C-a_0$ as in [RaisedCoefficient](RaisedCoefficient.md). Let $\omega=1-U-a_0/b$ be the width in [RadixCount](RadixCount.md), so $\omega\gg(\log b)^{-2}$ and $\Delta=o(b\omega)$. Use $J_b$ from [PhaseBridgeSubdivisions](PhaseBridgeSubdivisions.md), reduced if necessary so $J_b<b/10$, and set
$$
                      \delta=J_b/b^2,\qquad
                 I_h=[\delta Q,\ \Delta Q+2b] .
$$
The case of an empty interval is allowed. Use sufficiently large bases and then sufficiently large $h$ at the given base.

Only one **ordinary** exact comparison is needed. For an integer $z\in I_h$ with $z+a_0-1\bmod D\in\mathcal P$, run
$$
    x(0)=z,\qquad x(t+1)=F(x(t))+a_0-s(t),\qquad
                     \mathcal T_h(z)=x(P)-Q.                        \tag{1}
$$
Leave the map undefined on any path leaving $[0,P)$ through clock $P$. For iteration require the next state to be in $I_h$. A step from $I_h$ giving a value at least $\omega P/4$ is called an escape. It is the final step and its output is outside $I_h$. The scale in the subtraction is $Q$, whereas the time used is $P$.

**Theorem.** Consider any allowed length
$$
                    0.78b\le A_q=C-q+D-1\le0.80b                  \tag{2}
$$
and the $q$ consecutive blocks of width $P^2$ with coefficients $C-i$ for $1\le i\le q$, followed by the test at $A_q$. Give the first block any stable input of the label, of offset at most $P+Dh+O_b(1)$. If the last offset $x_q$ fails the two-row test (3) of RadixCount, then there are $q-\Delta$ **distinct** inputs
$$
        z_{\Delta+1},\ldots,z_q\in I_h,\qquad
        z_{i+1}=\mathcal T_h(z_i),\qquad
                           \mathcal T_h(z_q)\ge\omega P/4.          \tag{3}
$$
In particular, if at some fixed external drift there are more than $\ell$ permanent meeting classes on this label, then (1) must have paths of every length (3) for every sufficiently large $h$. Already $q-\Delta\gg b$. The stronger necessary condition is on the *last* input. Let $\mathcal P_r$ be the minimal rotation orbit of its phase, $c_r$ its first exact unit coefficient, and $d_r$ the finite lower bound of [FiniteUnitBracket](../comparison/FiniteUnitBracket.md). Then
$$
 \boxed{\qquad
   (c_r-a_0)Q+J_bR < z_q
           <(\min(C,d_r+2)-a_0)Q+2b .
                   \qquad}                                         \tag{4}
$$
The incoming normalized phase at $c_r$ is an early tag, and $c_r\le d_r+1$. In fact, on a label with $\ell\ge b^{3/4}$, the test can be enlarged so that **all** tags of this orbit must be early and admit arbitrarily large unsuccessful ordinary launches along unbounded failures. Both endpoints in (4) apply whether or not this orbit occurred in the exceptional run before block zero. The time translation in (1) keeps the entire path in a **single** minimal orbit.

This gives a test for the upper count $\ell$. It does not give a test for the conjectured count one.

## 1. A small input at $a_0$ cannot start the escape

On the nonnegative exact rule at $a_0$ through $P$, with entry at any clock and height at most $\delta Q$, suppose that the terminal value is present and all the inputs stay below $P$. Then
$$
            x(P)\le Q+O_b(h)\qquad\text{or}\qquad
                                  x(P)=P+O_b(h).                    \tag{5}
$$
Here we allow termination at a hit of $P$ on the last step.

First consider a path present by clock $Q$. On the $b$ smaller cells through $Q$, each of duration $R$, apply the first-cell upper bound of [FirstUnitCoefficient, Section 1](../comparison/FirstUnitCoefficient.md). Indeed the first height is at most $J_b R/b$ and the positive excess at each later matched cut enters at $O_b(h)$ by that bound, by a crossing or by a late original start below the cut. No cell before the last can hit $Q$. A first hit of $Q$ by clock $Q$, or an unhit terminal value at that clock at least $Q-h^4$, projects to the last cell. Subtract $Q-R$ in position and time on the last nonnegative portion over this pivot, starting no earlier than its clock. The inherited entry, if any, is $O_b(h)$ and every fresh one is of this size. The cut gives an exact record of order $h-2$ with polynomial entry and miss allowance $(h-2)^5$, since $h^4<(h-2)^5$ eventually.

In the rotation orbit of the path such a record at $a_0$ is impossible if $a_0<c_r$. Otherwise it belongs to the stabilized list of FirstUnitCoefficient. The same record, including its tag, occurs at order $h-1$ and so has the continuing alternative in (5). Indeed the absolute clock and position of the hit or miss at $Q$ are specified by the record. The future exact rule agrees with the one from any witness at $Q$. The phase is preserved in the projection up to rotation by a multiple of $R$.

If instead the gap below $Q$ exceeds $h^4$, then all later crossings above this level are delayed by $\gg_b h^3$ clocks relative to $Q$, by the digit bound below $Q$. The same applies to a path entering later below $\delta Q$. Each nonnegative excess over $Q$ starts at $O_b(h)$ and has coefficient exactly $a_0$ after subtracting $Q$ from both coordinates. The late bound at the ordered threshold, [GrowthEquivalence, Section 1](../comparison/GrowthEquivalence.md), gives peak $O_b(h)$, proving the first alternative of (5). The zero multiplier of $Q$ in the late excess bound is essential here.

## 2. Removing the moving spatial pivot

Write $x_i$ for the first offset after block $i$ of coefficient $C-i$ and $w_i=P-1-x_i$. The local drift is $P-Dh-C+i$. Throughout $\Delta+1\le i\le q$ it has comparison coefficient strictly below $a_0$. As in [RadixCount, Section 4](RadixCount.md), a hold or a sign change in any of these blocks leaves offset $O_b(h)$ or $P+O_b(h)$ at its end. The same is true from either end range at entry. These two ranges together are preserved through all the remaining blocks.

In more detail, a fresh nonnegative depth starts at $O_b(h)$ after a hold or a sign change, and remains of that size by subcriticality. A negative excursion stays of that size by complementation. From offset $O_b(h)$ subtract the spatial pivot $iQ$ at clock zero. This gives coefficient $C$ and a large positive start, forcing a hold by the simple-level comparison in RaisedCoefficient. An initial offset just above $P$ is read at the next row with a small signed depth. All step sizes give $x_i\le P+Dh+O_b(1)$. Constants are uniform over this finite list at a fixed base.

Since (3) of RadixCount admits both end ranges, a failure requires the ordinary nonnegative depth rule in **every** one of the indicated blocks, with no hold and a full $P$ steps in each. Necessarily
$$
             w_{i-1}<iQ+2b,\qquad w_q>(q/b+\omega/3)P-1 .          \tag{6}
$$
The first assertion uses the same pivot $iQ$ and the second is the failed entrance condition. Write $y_i(t)$ for the depth in block $i$ and set
$$
            L_i=(i-\Delta)Q,\qquad
            z_i=w_{i-1}-L_i,\qquad X_i(t)=y_i(t)-L_i .
$$
Whenever $X_i\ge0$, the position prefix adds exactly since $y_i<P$ and the prefix in units of $Q$ is a single digit. The new coefficient is $C-i+(i-\Delta)=a_0$. Also $X_i(P)=w_i-L_i=z_{i+1}+Q$, using the same definition at $q+1$. The normalized phase of the translated depth agrees with that of the original comparison. At successive entrances it changes by $2^P$ since $Q\equiv1\bmod D$.

If $z_i\le\delta Q$, or $X_i$ ever falls below zero, apply (5) on the last nonnegative portion when present. It starts from at most $\delta Q$ or a fresh $O_b(h)$ crossing. The upper alternative near $P$ is impossible since $X_i<P-L_i\le P-Q$. Thus $z_{i+1}\le O_b(h)$, which also holds when the endpoint is negative. Repeating this implication contradicts
$$
                  z_{q+1}>(\omega/3)P+(\Delta-1)Q-1
                                      \ge\omega P/4 .
$$
This proves $z_i>\delta Q$ and positivity throughout, in the sense of a nonnegative trajectory. Now (6) gives the upper end of $I_h$ and the genuine iteration (1). A repeated input would force a cycle inside $I_h$, contradicting escape. This proves (3).

Equivalently, add $(i-\Delta-1)Q$ back at the $i$th step of (3) and place the clocks in consecutive intervals of length $P$. These paths are portions of a **single ordinary comparison at $a_0$**. Indeed the time and position prefixes have the same digit sum on the inputs, since the restored position is $y_i-Q<P$ and $y_i\ge L_i\ge Q$. The last increase in (3) takes place after at least $q-\Delta-1$ whole periods of this ordinary comparison.

## 3. The narrower interval at the last input

In block $q$ subtract the spatial prefix $(q-v)Q$, where $c=c_r$ and $v=C-c$. The new coefficient is $c$ and the initial height is $x=z_q-(c-a_0)Q$. The endpoint, in these coordinates, is at least $\omega P/3-1$ and below $P-(q-v)Q$. In particular it is separated from both zero and $P$ at the fixed base. Here $q-v\gg b$ and $3\Delta+5=o(b\omega)$. There cannot be a loss of sign in the translated comparison. A fresh nonnegative portion would give one of the two alternatives of [FirstUnitCoefficient, (2)](../comparison/FirstUnitCoefficient.md), both impossible. The same rules exclude an initial negative height.

If $x\le J_b R$, the first cell of length $Q$ gives a peak at most $Q+O_b(h)$. Remove that pivot in both coordinates on the last nonnegative excess. From this entry of size $O_b(h)$ the terminal position in the original translated coordinates is at most $(2+3\Delta)Q+O_b(h)$ or is $P+O_b(h)$, again impossible. Hence $x>J_bR$.

For the upper end of (4) put $A=\min(C,d_r+2)$ and subtract the spatial prefix $(q-C+A)Q$. If the starting excess is at least $2b$, then [FiniteTracking](../comparison/FiniteTracking.md) when $A=d_r+2$, or RaisedCoefficient when $A=C$, forces the remaining simple target $(b-q+C-A)Q$ by its clock or misses by at most a bounded amount. In applying FiniteTracking the signed order below this translated pivot is $h-1$, since the pivot has one nonzero digit in units of $Q$. The same lower proof applies. In its Sections 2–4 use $q=h-1$ at the initial pivot only (here $q$ denotes the order in that proof). This order still exceeds the fixed mesh exponent by more than ten. The initial height is nonnegative, any negative value in the initial recovery or tracking has magnitude below $Q$, and all later waits and comparisons are at positive pivots with the ordinary digits. Indeed an initial negative excursion before a hit is bounded by $O_b(h)$ even on the entire clock by [AnyStride](../comparison/AnyStride.md) on the complement, with coefficient increased by $D$ on using $P-1-t$ instead of $Q-1-t$. A prior hit forces a physical hold. A bounded miss leaves only $O_b(h)$ distance below $P$ even at the end of the block: complement the physical depth below $P$ and apply [AnyStride](../comparison/AnyStride.md) with coefficient $q-C$ and reversed clock $P-1-t$. This would give offset $O_b(h)$. Thus the upper bound in (4) holds. In particular $c_r<\min(C,d_r+2)$.

If the incoming tag were a miss, [RecordLaunches, Section 2](../comparison/RecordLaunches.md) would make this start successful at $c$. This is impossible. In fact the value at $P$ is below $P-Q$ since $q-v>1$. On the ordinary continuation, any crossing above $P$ is delayed by $\gg_b P/h$ at the shifted origin. On $[P,bP]$ each nonnegative excess enters at $O_b(h)$ with the same coefficient $c$ and phase orbit. By (5) of FirstUnitCoefficient its peak is at most $3(c-a_0)P+O_b(h)$. Thus there is again a gap of a fixed fraction at $bP$ since $1+3\Delta<b/2$. Iterating excludes unit speed, exactly as in Section 4 of RecordLaunches. A later negative output also excludes success.

Finally any $q$ in (2) can be placed after a prefix as in RadixCount, Section 3. All fixed earlier starts arrive with stable phases. Successful entries at $A_q$ give at most $\ell$ common visits by that note. If no path (3)–(4) exists for a permitted length at arbitrarily large heights, those placements therefore give at most $\ell$ permanent classes at every drift. Conversely, $\ell+r$ distinct permanent classes force at least $r$ different escape outputs at **each** permitted length, at all sufficiently large heights. Distinct trajectories give distinct final offsets, and at fixed $q$ that offset is an injective affine function of the last output in (3). $\square$

## 4. A second long transient in a single block

Keep the lengths (2), and allow a wider two-row entrance in place of the one in RadixCount. We require only
$$
                  w_q> qQ+\lambda P-1,\qquad
                   \lambda\ge\omega/3,\qquad q/b+\lambda<1 .
$$
The original choice uses $\lambda=\omega/3$. Write $c=c_r$, $v=C-c$ and $k=\min(C,d_r+2)-c\in\{1,2\}$. For every $0\le j\le M=\lfloor\lambda b\rfloor-3\Delta-7$ put
$$
            X(t)=y_q(t)-(q-v)Q,\qquad
                       u_j=X(jQ)-jQ .
$$
Then
$$
       \boxed{\qquad J_bR<u_j< kQ+2b .\qquad}                       \tag{7}
$$
Moreover the $u_j$ are pairwise distinct unsuccessful starts at $c$, with tags rotating by $\sigma^Q$. If $j<M$, the level $(j+1)Q$ of $X$ is either attained at $jQ$ or attained before $jQ+(\Delta+2)R$ in that cell.

For the lower bound repeat the argument of Section 3 after subtracting $jQ$ from both coordinates. The terminal height in the new variable exceeds $(\lambda b-j)Q-1>(3+3\Delta)Q$. A negative entry or a fresh crossing gives the small-or-continuing dichotomy. An input at most $J_bR$ gives the same dichotomy after the first cell. The continuing height would be $(b-j)Q+O_b(h)$, impossible since the final gap is at least $(q-v)Q$. The upper bound uses the extra position shift $kQ$ as in Section 3. The remaining simple target $(b-j-q+v-k)Q$ is positive and its clock fits. All prefix additions are exact up to the relevant hit. The early timing claim follows on the last part of the cell by subtracting the time prefix $(\Delta+2)R$ and the spatial pivot $(j+1)Q$ as in [RecordLaunches, Section 5](../comparison/RecordLaunches.md). The coefficient is then at most $c+1-(\Delta+2)<a_0$, giving only $O_b(h)$ excess at the next cut from any later crossing.

At the large time $P$ in the original comparison the gap is at least $(q-v)Q$. For the comparison from $u_j$ the corresponding time is $(b-j)Q$. From then through local time $P$, its position could rise further. To exclude success directly, take the earlier matched cut $dQ$ with
$$
                       d=b-j-3(c-a_0)-2 .
$$
If the deficit there exceeds $h^5$, the delayed estimate through $P$ gives a gap of at least $Q$ at $P$, excluding success as in Section 3. Otherwise the loss after this cut is at most $o_h(P)$ by complementation below $P$, contradicting the terminal gap since $q-v>3(c-a_0)+3$. The ordinary translated path stays nonnegative through $(b-j)Q$, as the last-portion argument already showed. Thus each $u_j$ is unsuccessful and its tag is early.

On every step between the cuts the translated ordinary solution at $c$ from $u_j$ gives $u_{j+1}$ after $Q$ updates and subtraction of $Q$. If two inputs coincided, the intervening finite string could be repeated in these translated coordinates. Every translated segment has nonnegative inputs. Reinstating the prefixes $jQ$ reproduces the physical $X$ through its final clock as long as there is no hit of the physical upper boundary, which is guaranteed by the failed test. Indeed the time prefix adds on all inputs before the next cut, and the position is less than $P$ with nonnegative excess over the pivot. The periodic continuation would give $X(P)\ge P$, a contradiction.

For $\ell\ge b^{3/4}$ use $\lambda=0.505$. In this range [HalfCell, Section 1](HalfCell.md) gives $U=1/2+o(1)$ and $C/b\le-0.007$. At $A_q$ the left width in [SuccessiveRows, (2)](SuccessiveRows.md), as a fraction of $P$, is
$$
            2-U-A_q/b-\eta=q/b+1-U-C/b+2/b-\eta>q/b+0.505
$$
for large $b$, since $\eta=o(1)$. Its coefficient and phase hypotheses hold by the same note on these long labels. Its $O(\log b)$ cells fit inside the block. This allows exactly the enlarged test, with some fixed positive right allowance. The earlier arguments use only inclusion of the two end ranges and the lower bound on $w_q$. Now $M>b/2$ for large bases, while the size of a minimal rotation orbit is less than $b/2$ by HalfCell. The step $\sigma^Q$ generates that orbit. Thus at any unbounded sequence of such failures, some orbit has **every** tag early with arbitrarily large unsuccessful ordinary starts on every tag. This last statement follows by choosing a repeated orbit from the finitely many choices at the fixed base. In particular, a single miss or a tag with universal success of sufficiently large starts on each minimal orbit rules out an excess over $\ell$ on these labels.

There is a further restriction in this range. In (7) the lower bound can be increased to
$$
                              u_j>0.504Q.                            \tag{8}
$$
If the bound fails at any $j\le M$, apply the large-entry dichotomy of HalfCell, Section 2, to the remaining comparison, with spatial cell $Q$ and $J=\lfloor0.505 b\rfloor$. That dichotomy at coefficient $c$ does not require $C-c=1$. Its first cell uses $1-U-c/b-J/b\ge0.001$ and the bound at $c-1$, which hold here. The terminal requirement above $(3+3\Delta)Q$ and the gap below the continuing height exclude both outcomes. This proves (8).

The [integer checks](verify_late_escape.py) test the moving pivot, the agreement of the long and short clocks, and the equalities of phases at different choices of coefficient. The small physical examples use trial coefficients. All leave the stipulated range within their first large block, so they test the coordinates on subintervals only. They do not supply examples of (3).
