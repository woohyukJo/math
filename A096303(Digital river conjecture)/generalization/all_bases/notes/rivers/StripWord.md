# Two comparisons on one word of $b^2$ clocks

**Status.** A conditional hand theorem with an integer implementation in [strip_word.c](strip_word.c). It gives a lower bound on the finite-peak thresholds and a common early exit. In the second comparison one word supplies both the reverse bound before a carry and the forward launch after it.

Fix $b\ge2048$, $D=b-1$, $M=b^2$, $B=b^3$. Take the stable lift of the negative of a nonzero doubling label modulo $D$. Its representatives are $d_i$, with $0<d_i<D$, $d_{i+1}=2d_i-D\epsilon_i$ and least period $\ell$. Any initial rotation is allowed. Let $s$ denote the base-$b$ digit sum. For signed integers put
$$
  S(x)=s(x\bmod M)+\lfloor x/M\rfloor
      =x-D\big(\lfloor x/b\rfloor+\lfloor x/M\rfloor\big),\quad
  A(x)=x+S(x).
$$
On $[0,B)$ this is $A(x)=x+s(x)$. On each residue progression modulo $D$, $A$ is nondecreasing, since an increase by $D$ can increase each floor by at most one. On the entire integer line $A(x+k)\le A(x)+2k$ for $k\ge0$. Also $A(x+jM)=A(x)+j(M+1)$ for integral $j$.

At cost $\delta$ the update in the word is
$$
      x' = A(x)+1-\delta-s(i),\qquad x-i-\delta\equiv d_i\pmod D,
                   \qquad 0\le i<M .                              \tag{1}
$$
The residue condition propagates. At a floor or a ceiling use the largest integer on the input progression at most the indicated number. All clipping is on the inputs.

## 1. Two lists of witnesses

Let $d_+,d_-$ be integer costs, $k_+,k_-\ge0$ integers and $K\ge10$ an integer. Require
$$
 \begin{gathered}
   0\le k_\pm\le b/16,\qquad k_++1\le d_+\le b/6,\qquad
                         -b/6\le d_-\le d_+,\\
   K+1+k_-\le b/8,\qquad 0\le d_-+K+1,\qquad
                     d_-+K+1+k_-\le b/6 .
 \end{gathered}
$$
Write $\mathcal S_k=\{jb+r:j,r\ge0,\ j+r\le k\}$, with integer $j,r$. Suppose the sets of initial phases $P_+,P_-\subseteq\mathbb Z/\ell\mathbb Z$ satisfy
$$
        P_++\mathcal S_{k_+}=\mathbb Z/\ell\mathbb Z,\qquad
        P_--\mathcal S_{k_-}=\mathbb Z/\ell\mathbb Z.              \tag{2}
$$

**Upper word.** For each start in $P_+$ use (1) at $\delta=d_+-k_+$. Start at the floor $28D$, taking a maximum with this floor through the row $\lfloor i/b\rfloor=k_+$ and with $25D$ thereafter. Require that all inputs and outputs are nonnegative and below $B-k_+$ and that the last output is at most $25D-k_+$.

**Lower word.** For each start in $P_-$ use (1) at
$$
       \delta_s=d_-+K+1+k_- .
$$
Start at the largest value at most $-3D$ on its progression. At every input take the minimum with the ceiling $(K-1)M-1$. Write $Y_i$ for those inputs and $Y_M$ for the last output. Require
$$
   Y_i\ge-M/2\quad(0\le i\le M),\qquad
   Y_i\ge M+2D\quad(M-(K+1+k_-)b\le i\le M).                      \tag{3}
$$

**Theorem.** For the exact finite-peak coefficients $c_i$ on all rotation orbits of this label,
$$
                   2-d_+\le c_i\le C=1-d_- .
$$
The common early exit condition of [WeightedBridge, Section 1](WeightedBridge.md) holds at $C$. The two conclusions use the two words independently.

The first bound follows from [PhaseCover, Section 2](PhaseCover.md) with $c=2-d_+$ and $k_+$ for the shift budget, followed by [DigitWitness, Section 5](../comparison/DigitWitness.md). Its coefficient is $1-d_++k_+$ on the samples. We have only prolonged the larger restart floor to the end of its last row, which increases the upper comparison. The remainder of the proof treats the lower word.

## 2. Delay and translation

For the lower word, (2) permits a delay $h\in\mathcal S_{k_-}$ aligning the phase of a target at time $i+h$ to the sample at $i$. One may first specify a further fixed delay $jb$ and align from the resulting phase, since (2) covers every rotation. Write $H=jb+h$ and use the letter $\delta$ for the cost in target coordinates. If
$$
        \eta=\delta_s-\delta-s(H)\ge0,\qquad
                 \kappa=\eta\bmod D ,
$$
the difference between corresponding heights has residue $-\kappa$ since $H\equiv s(H)\pmod D$. Any lower rule
$$
      x_{i+H+1}\ge A(x_{i+H})+1-\delta-s(i+H)
$$
preserves $x_{i+H}\ge Y_i-\kappa$ until the end of the target word. Indeed
$$
 A(x_{i+H})\ge A(Y_i-\kappa)\ge A(Y_i)-2\kappa,\qquad
                       s(i+H)\le s(i)+s(H).
$$
The resulting slack $\eta-\kappa$ is nonnegative. The ceiling in the sample can only help. This argument also starts at any later aligned input with the same height inequality.

We use the following elementary protection during an unmatched prefix. From any height at least $-3D/2$ the lower rule preserves this bound while $\delta+s(i)\le D+b/5$. On nonnegative inputs $A(x)\ge0$. On $[-b,0)$ write $x=-b+r$ to get $A(x)=2r-2$. On $[-3D/2,-b)$ write $x=-2b+r$ with $r\ge b/2$, giving $A(x)=2r-b-3\ge-3$. This proves the assertion.

## 3. The decreasing clock

Consider a nonnegative reverse portion with decreasing clock $u$, coefficient $c'\le d_-$, and
$$
     w'\le w+s(w)+c'-s(u),\qquad w-u+c'+1\equiv-d_i\pmod D .
$$
Here the phase advances with the steps. On each descending $M$-block subtract the clock prefix from the coefficient, giving $c''\le d_-$. Take $i=M-1-(u\bmod M)$ and complement at $B$ as in [ShortPeriodBand, Section 3](ShortPeriodBand.md). Until a first proposed failure of $w<B$, the new coordinate
$$
                      x=B-1-w-(b-K)M
$$
has the lower rule of Section 2 at $\delta=c''+K$. This follows from the complement digit totals $3D,2D$ and the translation identity for $A$.

Use $j=0$ and choose $h$ by (2). Then $\eta\ge1$. At a full word start $x\ge0$ suffices. Through the first $h$ steps we have $\delta+s(i)\le D+b/5$ by $h\le k_-b$ and the cost conditions. Thus the lower bound $-3D/2$ reaches the comparison with $Y_0-\kappa$. For a fresh entry $w\le M/4$ at any clock we have $x\ge (K-1/4)M-1$, which also suffices on an already aligned input by the sample ceiling. Hence $x\ge-M/2-D$ on the aligned portion, excluding a first failure. At every aligned end (3) gives $x\ge M+2D-\kappa>0$, so
$$
                  w<B,\qquad w+1\le KM\quad\text{at the end}.       \tag{4}
$$
The comparison restarts at the next descending block. The argument applies also if the portion terminates earlier.

## 4. A signed line at the beginning of the forward clock

Use cost $d_-$ and the signed convention of [ShortPeriodBand, Section 2](ShortPeriodBand.md) at height $B$. On $[-B,B)$ the signed update is the lower rule of Section 2 with an additional $D$ at negative inputs. After a larger borrow the further term is nonnegative. Stop at the first attainment of $B$. At clock zero we allow height at least $-KM$, or we may start nonnegative after omitting at most $8b$ steps.

Write $J=K+1$, $c=d_-+J$, and define, at the actual phase,
$$
                     L_i=bi-JM+c+d_i-D .
$$
This has the target residue. We claim that by clock $Jb$ the height is at least $-3D/2$. On the negative inputs until first reaching a nonnegative value compare from below to $L_i$. We have $L_0\le-KM$ and $-B<L_i<0$ for $0\le i<Jb$ because $0\le c\le b/6$. With $u=i\bmod b$ and $a=\lfloor(c+d_i-D)/b\rfloor$ the exact slack of the lower rule at this line is
$$
      A(L_i)+D+1-d_--s(i)-L_{i+1}
          =D\left(\epsilon_i-1-a-\left\lfloor\frac{u+a}{b}\right\rfloor\right).
                                                                    \tag{5}
$$
To see this, expand $S(bi-JM)=s(i)-J$ and adjust its two floors. If $a=-1$ the right side is nonnegative. If $a=0$ then $d_i\ge D-c>D/2$ and $\epsilon_i=1$. Monotonicity of $A$ on the progression proves the comparison. In particular $L_{Jb}\ge-D$. After any earlier nonnegative input, or from a nonnegative delayed start, use the unmatched-prefix protection of Section 2.

Now use $H=Jb+h$ with $h$ chosen by (2). The protection extends from $Jb$ through $H$, and $s(H)\le J+k_-$. The lower word applies since $Y_0\le-3D$. Its lower bound keeps the state in the signed range, and (3) gives height at least $M$ at the end unless the higher target has been reached.

In the later $M$-blocks numbered $j=1,\ldots,b-1$, subtract $jM$ from the height. The digit cost $j$ from the clock prefix cancels the spatial translation exactly. From nonnegative relative height use Section 2 with delay $h$ alone and target cost $d_-$. The true height stays positive since $jM-M/2-D>0$. Each block adds a full spatial cell of height $M$, and the last reaches $B$ strictly before its deadline since the second bound in (3) starts before $M-h$.

The ordinary start at clock zero or one permits a first negative output through clock $M$. Otherwise the same comparison from a nonnegative entry gives the first gain. Heights at least $B$ through clock $M+1$ already have the required block lead.

## 5. Arbitrary orders

Use the waiting and recovery proof of [ShortPeriodBand, Section 5](ShortPeriodBand.md). Its reverse argument for a fresh entry at most $M/4$ needs only the bound below $B$ and the end estimate for the signed start, which are supplied by (4). For precision, the induction on reverse entries below $b^v$ at coefficient at most $d_--1$ uses the pivot $b^v$, $v\ge3$. At $v\le300$ the excess is at most $305b<M/4$ on entry, and its increased coefficient is at most $d_-$. At $v>300$ the same split at $\lfloor v/2\rfloor$ and the same size bounds apply. At a watched carry of order $k\ge3$, a larger entry $A_0=Dk+d_->M/4$ gives $k>b/5$ and $w+1\le5bA_0<b^k$. At the matched clock the deficit decreases by at least $3A_0/4$ while positive, since $|d_-|\le b/6$ and the two digit sums in the recovery estimate are at most $D(8+\log_2 k)$ through $8b$ steps. This gives the allowed delay above. For smaller entries use (4) directly.

Thus every watched carry restores the strict block lead. The common exit holds with initial clock bound $M+1$, and starting at sufficiently large fixed heights on each progression gives $c_i\le C$ by the definition of the finite-peak threshold. $\square$

## 6. A one-variable map for a segment of a clock row

We give a way to check the two finite hypotheses without taking every step separately. It produces one-sided bounds, so a failure of this implementation need not be a failure of the word. Keep the clock in a row $i=qb+u$ with fixed $0\le q<b$. On the strip $jM\le x<(j+1)M$ its update is
$$
              A(x)+1-\delta-q-u
        =2x-D\lfloor x/b\rfloor-Dj+1-\delta-q-u .
$$
Use the right expression at any height as the **free update** of strip $j$. It is strictly increasing on each progression modulo $D$. Relative to the actual update it gives an upper bound for $x\ge jM$ and a lower bound for $x<(j+1)M$.

Take the normalized coordinate $w$ defined by
$$
                Q=q+u+\delta-j,\qquad
                x=jM+bQ+d_i-Dw .
$$
This is an integer coordinate by the phase condition. Its order is the reverse of height order. For the free update the clock variable $Q$ increases by one and
$$
           \boxed{\quad T_i(w)=w+1-\epsilon_i+
                        \lfloor(w+d_i)/b\rfloor .\quad}             \tag{6}
$$
Indeed $\lfloor x/b\rfloor=jb+Q-w+\lfloor(w+d_i)/b\rfloor$. Substitute and use $d_{i+1}=2d_i-D\epsilon_i$. The same calculation gives the endpoint for $u+1=b$, at which the next row will use its own $Q$.

In (6) the clock digits, coefficient and strip index have disappeared. For a fixed consecutive piece of phases the same free map works on every occurrence of that piece. Two further maps impose one-sided restarts. Put
$$
              R_i(Q)=Q+\lfloor(Q+d_i)/D\rfloor .
$$
Within strip coordinates the first height on the progression at least $jM$ has $w=R_i(Q)$. The last height strictly below $(j+1)M$ has $w=R_i(Q-b)+1$.

For a segment $I$ starting at phase $i$, store three maps $T_I,C_I^0,C_I^1$. The first is the composition of the free maps. The other two record, respectively, the minimum output obtained from one restart at $R_{i+t}(Q+t)$ and the maximum output from one restart at $R_{i+t}(Q+t)+1$, over all input offsets $t$ of the segment. In each case use the free maps from the restart up to the end. Thus for one step the tables are $T_i,T_i\circ R_i,T_i\circ(R_i+1)$. For $I$ followed by $J$,
$$
 \begin{split}
   T_{IJ}&=T_J\circ T_I,\\
   C^0_{IJ}(Q)&=\min(T_J(C_I^0(Q)),C_J^0(Q+|I|)),\\
   C^1_{IJ}(Q)&=\max(T_J(C_I^1(Q)),C_J^1(Q+|I|)).
 \end{split}                                                       \tag{7}
$$
This follows by locating the last restart and using the monotonicity of $T_J$. In particular the output with a minimum against the indicated input bound at **every** step is $\min(T_I(w),C_I^0(Q))$. The maximum version with the other bound is analogous.

## 7. Bounds when the strip changes

Use a segment of $n\le b/16$ steps in one row, with current height $x$ after clipping. Choose the nearest multiple $kM$ to $x$, taking the higher at a tie. Let $w,Q$ be the coordinates at strip $k$. At strip $k-1$ these are $w-b,Q+1$.

The accepted upper word uses $0\le x<B/2$ at segment starts. The lower one uses $-M/2\le x<(K-1)M$. In either case the actual trajectory begun at this bound, with the required clipping, moves by at most $4b$ per step, including the next clipping. Indeed on the provisional range within $M/4$ of entry the magnitude of the digit sum is bounded by $3D$ and the clock charge is at most $2D$. Each signed increment is between $-4b$ and $4b$. The floor rule moves a height only up to the floor, the ceiling rule only down to the ceiling, within one residue spacing. On the upper word the restart floor can decrease only at a row boundary. This proves the range by first crossing. For the upper word nonnegativity also follows from the floor $25D$ and the cost bound. Thus only strips $k-1,k$ can occur.

The following formulas bound the output coordinate in the chart at $k$. Write $T=T_I$ and $C^s=C_I^s$.

* **Upper height, $k\ge1$.** Take the larger of
$$
                T(w-b)+b,\qquad \min(T(w),C^0(Q)).
$$
The first uses the free update of $k-1$, which bounds heights from above throughout. The second uses strip $k$ with every smaller height raised to the first allowed value at or above $kM$. This increases its update by monotonicity. The restart floor of the upper word is inactive here. Both bounds are lower bounds in $w$.

* **Upper height, $k=0$.** With restart floor $aD$, $a=25$ or 28, use $\min(T(w),C^0(Q-a))$. This raises the restart to the first admissible height at least $ab$, which dominates the prescribed restart.

* **Lower height, $k<K-1$.** Take the smaller of
$$
                    T(w),\qquad \max(T(w-b),C^1(Q+1-b))+b .
$$
The first uses the free lower bound from strip $k$. For the second truncate every higher input down to the last admissible height below $kM$, and use the free update of $k-1$. Both expressions give upper bounds in $w$. The ceiling of the lower word is inactive here.

* **Lower height, $k=K-1$.** Use just the second expression in the preceding case. This is exactly the required ceiling in the lower chart.

The comparison in each case is inductive. For example on the upper side the artificially raised input dominates the actual one on the same progression. At that raised input the free update of the higher strip dominates the true update, and that free update is monotone on the progression. This also proves the claim if the artificial upper path leaves its strip. The height endpoint corresponding to output $w'$ in the chart at $k$ is
$$
                   x+bn+d_{i+n}-d_i-D(w'-w).
$$
If the starting distance to $kM$ exceeds $4bn$, a single free update on the appropriate side suffices, allowing an additional $28b$ distance on the upper side for $k=0$. All these comparisons propagate the phase exactly.

When the lower check needs a floor $E$, either $-M/2$ or $M+2D$, require $x-4bn\ge E$ for a segment taken in one step. If this fails, halve the proposed length until the test holds or the segment has just one step. On a single step check the input bound and perform the original update. Test the last output separately. This proves the lower bound on **every** input, including interior ones. The upper range estimate above leaves the required reserve below $B$. At the last output the separate check is $x+k_+\le25D$. Propagation from one segment to the next is valid by monotonicity, since clipping on the progression is itself monotone.

## 8. Implementation and size

[The C program](strip_word.c) accepts a list of integers per certificate,
$$
                  b,\ m,\ a,\ \ell,\ d_+,\ d_-,\ k_+,\ k_-,\ K,\ v .
$$
Here $m\mid D$ is the odd reduced denominator, $0<a<m$ is a unit, and $d_0=(D/m)a$. The program checks the period including minimality. For each shift budget the union of the circular intervals $[jb,jb+k-j]$ modulo $\ell$ is $\mathcal S_k$ modulo $\ell$. Sweep two copies of the circle, remembering the furthest covered point. If the longest covered interval has length $h$, capped at $\ell$, take samples at $0,h,2h,\ldots$ below $\ell$. The cyclic gaps between samples are at most $h$. Thus translation by that interval or its negative proves (2).

The program supports $2048\le b\le131072$. It cuts the phase list, repeated to a multiple of $\ell$ if needed, into aligned intervals of power-of-two length up to $\min(2^v,b/16)$, with $0\le v\le12$. A segment is contained in one row and one copy of this extended list. All entries and intermediate outputs use signed 64-bit heights. The lengths and normalized coordinates use 32-bit signed integers. The compiler intrinsics for locating a power of two have an equivalent loop in the source.

Each table stores intervals on which the displacement from its argument is constant. These displacements are nondecreasing. For storage, clamp the quotient of each leaf map $T_i,R_i$ to $[-5,5]$ on its formal domain. At the actual queries this is exact. Indeed $|x-kM|\le M/2$, $0\le k\le b/2+1$ and $0\le\delta\le b/6$ give $|w|,|w-b|<3b$ for the charts in use. The restart arguments $Q$, $Q-a$ and $Q+1-b$ in their respective cases have magnitude below $3b$ even after the offset within a segment. The restart correction is at most five units in magnitude. Each free step changes the coordinate by at most six, so these evaluations stay within $4b$, where both quotient clamps are exact. An order bound for each clipped sequence follows by taking the indicated minimum or maximum of these free evaluations.

For a segment of $n$ steps each map has $O(n)$ constant-displacement intervals. For the free map the displacement range has length at most $10n$. Each restart map has the same order of range by its single-restart expression. More explicitly its displacement is between $-5n$ and $6n+1$. Taking minima or maxima preserves the nondecreasing property of the displacement. Composition uses one ordered scan of the two lists of breakpoints, since the earlier map is increasing. A minimum or maximum uses their sorted union with the shift in (7). The code also indexes each list by a coarser mesh for lookup, locating the final interval by forward comparison. An index is stored only after checking the list fits 16 bits. Sentinels at $\pm10^8$ are outside all breakpoints in use. Each formal leaf breakpoint has magnitude at most $6b$, and along any composition or translation its movement is at most $6n+1$ per subdivision level. With at most 12 such levels all signed arithmetic on these breakpoints fits in 32 bits. Height products are bounded by $4b^3$.

The preparation time and storage are $O(L\log b)$ words for extended list length $L$. Tables are shared by all starting phases and the two costs. The test can shorten a segment at a guard, so no uniform speedup on every input is assumed. The small [verification script](verify_strip_word.py) checks the coordinate identities and compares the compiled segment bounds with ordinary step-by-step updates.
