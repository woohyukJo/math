# Smaller restart heights and two terminal intervals

**Status.** Conditional hand theorem. The implementation in [row_tests.h](row_tests.h) combines two words of length $b^2$ with a shorter test for skipping interior rows. This note proves the implications of those tests. [WordEntrance](WordEntrance.md) gives the separate numerical hypotheses for coalescence.

Use $b\ge257$, $D=b-1$, $M=b^2$, $B=b^3$, $s=s_b$. As in [StripWord](StripWord.md) take a nonzero stable doubling cycle $d_i$ of period $\ell$ on the **negative** lift. Write
$$
 S(x)=s(x\bmod M)+\lfloor x/M\rfloor,\qquad A(x)=x+S(x).
$$
The identities $A(x+jM)=A(x)+j(M+1)$ and $A(x+D)\ge A(x)$ hold on the whole integer line. Also $A(x+t)\le A(x)+2t$ for $t\ge0$. In the two words use
$$
 x_{i+1}=A(x_i)+1-\delta-s(i),\qquad
        x_i-i-\delta\equiv d_{r+i}\pmod D,\qquad 0\le i<M.           \tag{1}
$$
The subscript $r$ selects the initial phase. A floor or ceiling at $v$ means clipping the input from below or above at the largest value on its progression at most $v$.

## 1. The tests

Take integers $d_+,d_-,k_+,k_-,J,K$ with
$$
 \begin{gathered}
 0\le k_\pm\le b/16,\qquad k_++1\le d_+\le b/6,\qquad
            -b/6\le d_-<d_+,\\
 J\ge3,\qquad 3\le K\le J+1,\qquad J+k_-\le b/8,\qquad d_-+J+k_-\le b/6.
 \end{gathered}                                                     \tag{2}
$$
For $\mathcal S_k=\{jb+v:j,v\ge0,\ j+v\le k\}$ with integer $j,v$, require the tested rotations $P_\pm$ to cover the phase circle by
$$
             P_++\mathcal S_{k_+}=P_--\mathcal S_{k_-}
                              =\mathbb Z/\ell\mathbb Z .
$$
The budgets may be different. Both may be zero.

**Upper word.** At $\delta=d_+-k_+$ start at the floor $5D$. Allow this floor throughout rows $0,\ldots,k_+$ of the clock, then $4D$. Require nonnegative inputs and outputs strictly below $B-k_+$, with last output at most $4D-k_+$.

**Lower word.** At $\delta_s=d_-+J+k_-$ start at the last admissible height at most $-3D$. Impose the ceiling $(K-1)M-1$ at each input. Write $Y_i$ for these inputs and $Y_M$ for the last output. Require
$$
 \begin{array}{ll}
  Y_i\ge-M/2 & 0\le i\le M,\\
  Y_i\ge M+D & M-(J+k_-)b-1\le i\le M-Jb,\\
  Y_i\ge D & M-k_-b\le i\le M .
 \end{array}                                                       \tag{3}
$$

**Signed prefix.** For every starting phase, a signed start at clock zero from the first admissible height at least $-KM$ must reach $-3D/2$ or higher by clock $Jb$. Stop on doing so. On the earlier inputs require $x\ge-B$ and use (1) with $\delta=d_-$ and the additional summand $D$. Section 3 proves this automatically when $K<J$. For $K\ge J$ it is a test of at most $Jb$ inputs per phase.

**Theorem.** On every rotation orbit of this cycle the exact finite-peak threshold $c_i$ satisfies
$$
                    2-d_+\le c_i\le C=1-d_- .
$$
The full cycle satisfies the common early exit condition at $C$ of [WeightedBridge, Section 1](WeightedBridge.md). The upper word gives the first inequality. The lower word with its signed prefix gives both remaining conclusions.

The parameter $K$ bounds a spatial deficit, while $J$ measures a delay. They need not move together. The two terminal intervals in (3) have different purposes. The forward comparison can wait through $J$ rows even in later blocks. It needs the full spatial gain only at the earlier interval. At the later interval the reverse comparison needs to recover a nonnegative height.

## 2. A small pivot before the general induction

Put $a=1-d_+\le-k_+$. First obtain the upper test at coefficient $a$ on every rotation, with initial bound $5D$, restart $4D$ and return to $4D$. Use the proof of [PhaseCover, Section 2](PhaseCover.md). For a shift $h\in\mathcal S_{k_+}$ take $\tau=k_+-s(h)$. An input on the target at clock $i$ is at most the corresponding sample input at $i+h$ plus $\tau$ by induction. The congruence of this difference is $\tau$ modulo $D$. The two facts used in the step are $A(x+\tau)\le A(x)+2\tau$ and $s(i+h)\le s(i)+s(h)$. The larger restart on the sample contains the shifted initial input. Thus the bound at clock $M-h$ is at most $4D$.

During the remaining $h$ inputs, the high clock digit is at least $b-k_+$. At low digit $u$ and height below $5b$ the increase is at most $4+D+a-(b-k_+)-u\le3-u$. Its positive parts in a row sum to six, and each suffix of a full row has nonpositive sum. This proves the bound $4D+6<5b$ throughout, including restarts, and the required return. The peak remains below $B$.

Next, at any coefficient $a-\eta$ for integral $\eta\ge0$, the same start and restart give a return to $5D$ and peak below $B+D$. For $\eta\ge D$ the interval up to $5D$ is invariant on nonnegative portions. Indeed $x+s(x)\le6D$ there, by separating the last digit row $4b\le x\le5D$ from $x<4b$. For $\eta<D$, transfer to $x-\eta$ on its nonnegative portions as in [DigitWitness, Section 5](../comparison/DigitWitness.md). The phase now agrees, and a fresh entry from $x<\eta$ is at most $a-2$. This proves the assertion even if the original height reaches $B$. Removing a higher clock prefix only reduces the coefficient and rotates the initial phase. Thus an entry up to $4D$ at any clock gives the same peak bound, by restarting at the entry and concatenating whole words.

For a floor $H$ in [ExactFloor](../comparison/ExactFloor.md), allow any nonnegative start up to $H$ at any clock, and any coefficient at most $a$. We prove a linear bound for the peak. The key is to handle all $H\le b^4/2$ at the **single pivot** $b^4$. No crossing of this pivot can occur at a clock below $M$, since each step before crossing gains at most $4D$. A crossing gives excess at most $4D$. On each nonnegative excess portion the pivot contributes one spatial digit, paid for by the nonzero prefix of the clock above its last two digits. The translated phase is correct since both a power and the sum of its digits are congruent to one modulo $D$. The preceding word bound keeps the excess below $B+D<b^4$. Hence the peak is below $2b^4$.

For larger integral $H$ use induction on $H$ and put
$$
 v=\max(11,1+\lceil\log_b(2H)\rceil),\quad Y=b^v,\quad H'=vD<H.
$$
Use $m=4$ if $H'\le b^4/2$, otherwise $m=\max(11,1+\lceil\log_b(2H')\rceil)$. Set $j=2m+1$. Then
$$
                H+(b^j+1)vD<Y,\qquad 2b^m<Y.                       \tag{4}
$$
For $m=4$ use $v\ge11$ and $j=9$. Otherwise $v>b^4/(2D)>25$ and $b^j\le\max(b^{23},4b^5v^2D^2)$, which gives (4) already at $v=25$ and thereafter by the ratio at successive integers.

There is no crossing during the first block of $b^j$ clocks. In each later block the clock prefix pays for the added spatial digit of the pivot. Every fresh crossing gives nonnegative excess at most $H'$. Apply the smaller-floor result to each such portion and to any incoming excess at most $H'$, stopping if it becomes negative. Its peak is at most $2b^m$. In the last $2b^m$ steps the low clock cost is at least $(m+1)D-1$, while the excess digit sum is at most $mD+1$. Thus an inherited positive excess decreases by at least one each step until it ends. Any fresh crossing during that interval leaves at most $H'$ at the block boundary. This establishes the incoming bound inductively, and the peak is below $2Y=O_b(H+1)$. This proves $c_i\ge a+1$.

## 3. Delays at the two ends of a carry

Recall the lower comparison of [StripWord, Section 2](StripWord.md). For a target of cost $\delta$ aligned to a sample with delay $H$, let
$$
             \eta=\delta_s-\delta-s(H)\ge0,\qquad
             \kappa=\eta\bmod D.
$$
If the target at clock $i+H$ is at least $Y_i-\kappa$, the same holds at the next step under a lower inequality in (1). Indeed the difference has residue $-\kappa$, and the update loses at most $2\kappa$ while gaining at least $\eta$. The sample ceiling preserves the comparison. During a prefix with $\delta+s(i)\le D+b/5$, a height at least $-3D/2$ stays above or at this level, by the same section. These statements allow negative costs.

**Reverse clock.** As in StripWord, Section 3, use the decreasing clock $u$ and a nonnegative portion of
$$
             w'\le w+s(w)+c'-s(u),\qquad
             w-u+c'+1\equiv-d_i\pmod D,\qquad c'\le d_--1.
$$
On a descending $M$-block remove the high clock cost from $c'$ to give $c''$. Complement at $B$ and translate to $x=KM-1-w$, $i=M-1-(u\bmod M)$. The lower rule has cost $\delta=c''+K$ until a first proposed failure of $w<B$. Take delay $H=h\in\mathcal S_{k_-}$ from the covering condition. Then $\eta\ge J-K+1\ge0$. At a full start, $x\ge0$ suffices to pass through the unmatched prefix, since $\delta+s(i)\le D+b/6$ there. At a fresh entry **anywhere** with $w\le M$, we have $x\ge(K-1)M-1$, sufficient even for an already aligned input. Thus $x\ge-M/2-D$, excluding the proposed failure. At an aligned end the last interval of (3) gives $x\ge D-\kappa>0$. In particular
$$
         w<B\quad\text{throughout},\qquad w+1\le KM
                                \quad\text{at the end}.             \tag{5}
$$
This restarts at the next block and also applies to reverse portions ending early, with only the first bound needed before the aligned end.

**Forward clock.** At cost $d_-$ use the signed start of StripWord, Section 4. At clock zero allow a height at least $-KM$, or allow a nonnegative start after omitting at most $3b$ inputs. At negative inputs in $[-B,0)$ the lower rule gains at least an additional $D$. Up to the first time either height reaches $-3D/2$, comparison to the signed prefix follows from monotonicity of $A$ on the progression. Prefix protection applies from then on to the actual height, since it must reach that level at least as soon as the test height.

When $K<J$ the signed prefix itself follows from a line. With $c=d_-+J$ compare on negative inputs to
$$
                   L_i=bi-JM+c+d_i-D,\qquad 0\le i\le Jb .
$$
We have $L_0\le-KM$, $-B<L_i<0$ for $i<Jb$, and $L_{Jb}\ge-3D/2$. In (5) of StripWord the quotient $\lfloor(c+d_i-D)/b\rfloor$ can now be $-2,-1,0$. The first two give nonnegative slack immediately. In the last case $d_i\ge D-c>D/2$, also giving nonnegative slack. Thus the comparison applies until a nonnegative height, after which prefix protection suffices.

Choose $H=Jb+h$, with $h\in\mathcal S_{k_-}$ aligning the sample after the fixed delay. Since $d_-+J+k_-\le b/6$, prefix protection works through $H$, and $\eta\ge0$. The sample applies from there. In each subsequent $M$-block numbered $j=1,\ldots,b-1$, subtract $jM$ from the height. The added spatial digit cancels the high clock cost. Use the **same fixed delay** $Jb$ before the new choice of $h$, starting with nonnegative relative height. On every such block the relative height stays above $-M/2-D$, so the original height remains positive. In each block the middle interval of (3) applies at both $M-H-1$ and $M-H$. Hence the gain is at least $M$ both one step before the end and at the end unless the target $B$ has already been reached. The final block reaches $B$ strictly before the clock reaches $B$.

## 4. Recovery at arbitrary orders

The reverse coefficient in (5) is one lower than $d_-$. To keep this saving through the induction, use (5) where a nonzero clock prefix pays for the extra spatial digit. The last $M$ clocks have a direct bound, irrespective of the phase.

**Peak lemma.** At reverse coefficient $c'\le d_--1$, for $Y=b^v$, $v\ge2$, any entry at most $Y+M$ satisfies
$$
                         w+1\le 2Y+\tfrac73 B .                     \tag{5a}
$$
Consider a nonnegative portion of the excess $z=w-Y$. By subadditivity of $s$ it has reverse coefficient $c'+1\le d_-$, and the residue is unchanged since $Y\equiv1\bmod D$. It enters up to $M$ at the start or up to $(v+5)b$ at a fresh crossing, by $s(w)\le vD$ before the crossing.

For $2\le v\le64$ both bounds are at most $M$. On each descending block of $M$ clocks except the last, removing the high clock prefix gives coefficient at most $d_--1$. Thus (5) bounds $z$ by $B$ and returns it below $KM$. On the last block the incoming or fresh height is at most $KM$. Until a first proposed crossing of $3B$, use $s(z)\le 3D+2$. Each upper step allowance $3D+2+b/6-s(u)$ is positive for $0\le u<M$, and the sum on the whole block is
$$
                 (3D+2+b/6)M-DM=\tfrac{13}6 B .
$$
Since $K\le b/8+1$, we get $z+1\le KM+1+13B/6<7B/3$. This excludes the crossing and proves (5a).

For $v>64$ use induction with $n=\lfloor v/2\rfloor$ and $v'=\max(3,\lceil\log_b((v+5)b+1)\rceil)$. We have $v'\le3+v/16$ and $n\ge2(v'+2)+6$, using $v+6\le b^{1+v/16}$ for $v\ge65$. In each descending block of $b^n$ clocks with nonzero prefix the excess coefficient after translation is again at most $d_--1$. The induction hypothesis from any fresh entry gives $z+1<5b^{v'}$. An inherited excess below this bound first decreases until below $b^{v'}$ or until it ends. Indeed the initial $b^{v'+2}$ clocks cost at least $D(n-v'-2)$ each, while $s(z)\le D(v'+1)$. This suffices to restart the induction. In the last block $5b^{v'}+b^n(v+5)b<Y$, using the step bound up to a proposed first crossing of $Y$ by $z$. This proves (5a) for every $v$.

**Waiting and recovery.** When a state leads the clock in distinct blocks of width $B$, take their highest differing place $k\ge3$ and the next multiple $C_0$ of $b^k$ above the clock. Wait for that clock or for an earlier exit from the common parent. The earlier exit restores a strict block lead or hits the target. During the wait use $w=C_0-1-x$, $u=C_0-1-i$ as in [EffectiveTail, Section 3](EffectiveTail.md). The reverse coefficient is $d_--1$ and the entry bound is $H_0=Dk+d_-$. If $H_0\le M$, (5) gives the required signed start at the matched clock. A first entry at that clock itself has deficit at most $M+1\le KM$.

Otherwise $k>b$. Choose the least power $Y\ge M$ such that $H_0\le Y+M$. Then $Y\le M+b(H_0-M)$. By (5a),
$$
                w+1\le2Y+\tfrac73 B
                    \le 2bH_0+2M+B/3\le\tfrac52 bH_0<b^k .
$$
This justifies all complements by first crossing. At the matched clock any remaining deficit $r=C_0-x>0$ obeys
$$
        r'\le r+s(r-1)+d_- -Dk+s(i-C_0).
$$
Up to $3b$ local steps and while $r\le\tfrac52 bH_0$ the two digit costs total at most $D(8+\log_2 k)$. Since $k>b\ge257$, this plus $2|d_-|$ is at most $H_0/6$. The decrease is at least $5H_0/6$ per step, so recovery fits in $3b$ steps. The signed argument of Section 3 now restores the strict block lead before local time $B$, using the additional nonnegative gain $D(k-3)$ on longer borrows.

Each passage advances the clock and ends strictly before the larger power target unless it has been reached. This proves passage for every sufficiently high power. From clocks zero or one allow a first negative output through clock $M$. Otherwise the comparison gives its first gain as above. Starts at least $B$ through clock $M+1$ already have a strict block lead. This proves the common early exit with $I=M+1$. On every rotation orbit choose a fixed sufficiently large initial height of the correct residue at clock zero. Passage to arbitrarily high powers forces failure of the linear peak bound at $C$, hence $c_i\le C$. $\square$

## 5. Skipping interior rows

In row $q$ write the clock as $qb+u$. Subtracting $jM$ from the height gives the effective cost $c=\delta+q-j$. In this coordinate the rule is
$$
          z'=A(z)+1-c-u,\qquad z-u-c\equiv d_i\pmod D .             \tag{6}
$$
A certificate for one artificial row can bound many successive rows. Fix an integer $0\le h<b$ and take starting phases $p=0,h+1,2(h+1),\ldots$ below $\ell$. The gaps on the circle are at most $h+1$. In the following tests the sample phase starts at $p$ at the first stated time, then advances by one. The term $u$ in (6) is used literally even outside $[0,b)$.

**Upper barrier.** For cost $Q$ take $0\le U<M$. Run (6) at $u=-h,\ldots,b$, starting at the first admissible height at least $U$. At each displayed time, including the endpoint, raise to the first admissible value at least $U$ for $u\le0$, and at least zero thereafter, if necessary. Require height at most $2M$ throughout and at most $U-D$ on $[b-h,b]$.

On the actual upper word take $1\le j<b/4$. If $c\ge Q$, an entry at most $jM+U$ gives an output at most $jM+U$. Indeed align $u=0$ to a sample at $-v$, $0\le v\le h$. The actual height after translation minus the sample has residue $\kappa=(c-Q+v)\bmod D$. It is at most $\kappa$ initially. A step of (6) preserves this upper bound since $2\kappa-(c-Q+v)\le\kappa$. The true restart relative to $jM$ is below zero. Each sampled raising preserves the comparison. Thus the translated height is at most $2M+D$ throughout and at most $U$ at the end. Nonnegativity of the actual heights follows from the restart at least $3D$ and the cost bound.

**Lower barrier.** For cost $V$ take $0\le L<M$. Run (6) at $u=0,\ldots,b+h$ starting at the last admissible value at most $L$. At each displayed time, including the endpoint, clip above at $L$ through $h$ and at $M-1$ thereafter. Require height at least $\lfloor M/3\rfloor$ throughout and at least $L+D$ on $[b,b+h]$.

Take $0\le j\le K-2$ on the actual lower word. If $c\le V$, an entry at least $jM+L$ gives an output at least $jM+L$. Align the start to time $v$ of a sample with $0\le v\le h$. Now use the lower difference bound $-\kappa$, $\kappa=(V-c+v)\bmod D$. The step costs supply slack $V-c+v-\kappa$. The actual ceiling relative to $jM$ is at least $M-1$ before rounding. Since the sample is at most $M-1$ and the difference has the correct residue, that ceiling preserves the lower inequality. Throughout the row the relative height stays above $-M/2$. The stronger intervals in (3) are left outside the skipped rows.

Consecutive rows with the same $j$ can now be skipped, checking the cost at the first row on the upper side and the last row on the lower side. Advance the phase by $b$ times the number of rows. Resume at the greatest admissible height at most $jM+U$ or the least admissible height at least $jM+L$, respectively.

The program uses $h=\lfloor b/90\rfloor$, $U=\lfloor M/192\rfloor$ and $L=\lfloor .87M\rfloor$. It tries $Q=\lfloor .11b\rfloor,\lfloor b/6\rfloor$ and $V=\lfloor .91b\rfloor,\lfloor .83b\rfloor$. A side with no successful test uses no skips. These choices affect the running time and the strength of the certificate only.

## 6. Checking a segment

Use the three one-variable maps of [StripWord, Sections 6–8](StripWord.md), implemented in [strip_segments.h](strip_segments.h). The following details justify the longer segment length and extra compositions enabled for this test.

* The upper check requires starts below $B/4$ and uses restart heights $aD$ with $a=4,5$. In the map it can raise these to the first admissible heights at least $ab$ as before. The single-chart shortcut retains the larger old reserve $28b$. On the lower check use $-M/2\le x<(K-1)M$ and $|\delta_s|\le b/6$.
* For $n\le b/7$ steps within a row a bound on the movement from the clipped start is $\lceil7bn/3\rceil$. In the provisional interval within $M/2$ of the start, the upper path after clipping is nonnegative and its $S$ is at most $2D+b/4+1$. The lower path has $-1\le S\le2D+b/8+1$. With $0\le s(i)\le2D$ the raw step in each case has magnitude at most $7b/3$. After clipping, an upper restart can exceed the clipped start by at most $D$, and a lower ceiling can fall below it by at most $D$. These facts give the movement bound by induction, since $\lceil7bn/3\rceil<M/2$. Thus only the two strips adjacent to the nearest multiple of $M$ are needed. Checking the lower guard from this movement bound, or falling back to shorter segments down to individual steps, proves the bound on every input. The middle interval in (3) is enlarged to whole rows, and the last output is checked separately.
* The coordinate bounds $|w|,|w-b|<3b$ of StripWord still hold by $|x-jM|\le M/2$, $|\delta_s|\le b/6$ and the upper bound on the starting height. A restart argument has magnitude below $3b$ including the offset. The maximum displacement $6n$ plus a restart correction of at most six leaves all required queries within $4b$. Thus the same leaf clamps and lookup bounds are valid.
* Within the exact period the program stores maps for aligned binary segments up to the largest power of two at most $\min(b/7,4096)$. If an entire period fits, assemble its chart from the binary expansion of its length, in time order. Doubling this chart repeatedly gives the chart of $2^j$ complete periods up to the same length cap. Use these only at phase zero. Formula (7) of StripWord accepts unequal lengths. There are at most 24 composition levels along any branch, with breakpoints bounded in absolute value by $6b+24(6\cdot4096+1)<10^8$. The 16-bit table index is checked before use. Heights fit signed 64-bit integers.
* The phase cover is obtained by taking the longest circular interval contained in $\mathcal S_k\bmod\ell$ and spacing samples by its length, exactly as in StripWord. This completes the justification of the finite word tests.
