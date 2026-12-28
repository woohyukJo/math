# Counting the next hit as well as the last high cut

**Status.** Hand argument with an integer certificate for the coefficient inequalities and the cycle arithmetic. This lowers the base condition in [FixedFastTransfer](FixedFastTransfer.md) to 128. [FourUnitSurvival](../comparison/FourUnitSurvival.md) allows the former lower bound on $g$ to be replaced by a gap of four.

Use $b\ge128$, $D=b-1$, $s=s_b$ and $F(x)=x+s(x)$. On one minimal rotation orbit $\mathcal P$ of size $u$ of a nonzero stable cycle let $c$ be the exact finite-peak threshold and $g$ the first exact speed-$b$ coefficient. Write $\sigma$ for doubling.

**Theorem.** Suppose
$$
   (g\ge\lceil b/3\rceil\ \text{or}\ g-c\ge4),\quad g-c\le0.60b,\qquad
         \sigma^{-1}\mathcal P\cap[g+1,(D+g-1)/2)\ne\varnothing .    \tag{1}
$$
Then at $g$ every sufficiently large clock-zero or clock-one launch of normalized parameter in $\mathcal P$ stays nonnegative and has speed $b$. Consequently the full label criterion in Section 5 of FixedFastTransfer holds in this range. It still needs the common early condition and its stated arithmetic and orbit hypotheses.

For the positivity required by FixedFastTransfer use ThirdPassage in its original range, and otherwise FourUnitSurvival, since the ordered upper threshold on the orbit is at most $c$. For $b\ge1024$ this is the only change to that proof. It suffices now to treat $128\le b<1024$, and to assume a hit occurs on the stabilized list at $g$. At $g$ there are then $u$ records and we have the signed table at $g+1$, by [NextFastTable](../comparison/NextFastTable.md). The main extra fact in Section 3 below is exact. Even if two spatial intervals overlap in the earlier estimate, their continuations in the next word cannot meet the two distinct time requirements. For the shorter bases we also use both ends of the reset interval, and allow a choice of signed clock prefix.

## 1. Common bounds on the words

Use the rule (2) of [WrapWindows](WrapWindows.md) at height $h$, with $M=b^h$, $Q=M/b$, $k=b-d$, $Y=kM$, reset parameter $0<L\le M$, $L\equiv 2k\bmod D$ and coefficient $g+q$. The index $q$ decreases by one at each word. An initial hit is counted at clock zero and other hits at their output clocks. The step following a hit is a reset to $L+O_b(h)$. All ranges below have $L\ge Q/100$ and initial heights in $[L/2,Y+2Dh]$. The retention argument there gives positivity through each word and the same estimates for each bounded list of words. The stable phase of an input with clock $i$ is $w-i+g+q-1\bmod D$. It doubles even on the reset, and is unchanged on switching from the end of one word to the start of the next.

Write $p=\lfloor0.60b\rfloor$, $\rho=0.285$ for $b<640$ and $0.30$ otherwise. This is the improved terminal allowance justified in [DenseEntry, Section 1](DenseEntry.md). Throughout the proof use the **same** loss
$$
          Z=|\mathcal H_{h-1}|-|\operatorname{im} G_{h-1}^{K_0}|,
              \qquad K_0=\lceil23b/40\rceil-5
$$
of [FastChains](../comparison/FastChains.md) on this orbit. Its upper mean is at most $u$.

Recall the charge for a nonnegative $g+1$ comparison up to duration $d'Q$, $4\le d'\le b$, from at most $M/20$ at an arbitrary clock. If below $d'M$ throughout and
$$
               (K+4+\rho b)M<X(d'Q)\le(d'-2)M,\quad 1\le K\le K_0,  \tag{2}
$$
the last high record before the first low cut from cut two on is in a terminating component costing at least $K$ in $Z$. The cost holds also at the common length $K_0$ by image inclusion. Let $l$ be that high index, $t=d'-l$. For $t\ge5$ the low alternative gives $X(d'Q)\le(l+3+\rho b)M$ because continuation would end at $(d'-1)M+O_b(h)$. At fixed terminating record and fixed $t$, $X(d'Q)-(l-1)M$ is determined. Indeed one removes $lQ$ in time and $(l-1)M$ in position and uses the same ordinary trajectory at $g$ from the state determined by the record. This is the translation in WrapWindows, Section 4.

The [certificate](verify_fixed_base_windows.py) uses two weights $r,z$ satisfying (5) of [FastDelay](../comparison/FastDelay.md). It checks this by
$$
        L_v v^p\ge1,\qquad b v^{\lfloor0.95 b^2\rfloor}<1,\qquad
                  L_v=\sum_{i=0}^D v^i,\quad v=r,z .
$$
Say that an integer $t$ passes the timing test at $(k,q,x)$ if
$$
   r^q(r^x-r^k)>1-r^t,\qquad
                      (k-1)r^{k+q-1}>t+2.                          \tag{3}
$$
Then a first hit from height at most $xM+o_h(M)$ has clock greater than $tQ$ by the first test. The second gives the same lower bound on the **duration** from any reset to a further hit. These are the two mass estimates of WrapWindows, Section 2, using the grid endpoints directly in the first case and at most two partial clock cells in the second. The second test with $t=b/2$ is imposed as well, so a third hit is impossible. Both inequalities persist when $q$ is decreased. In all words with $q\ge1$ the first hit occurs by $kQ+1$ by NextFastTable.

Set $x_0=4+\lceil\rho b\rceil$. For each digit used, at the initial index $q_*$ find $t>q_*$ passing (3) at $(k,q_*,x_0)$ and $1\le x_1<x_0$ with
$$
                  1-z+z^{t-q_*}(1-z^{b-t})<1-z^{x_1}.             \tag{4}
$$
Call an input at most $x_0 M$ moderate. A moderate input gives output less than $x_1 M$ in any word with $1\le q\le q_*$. In fact the mass after resetting is bounded by $1/L_z$ plus the mass of the remaining clock multiplied by $z^{-q}$. This is precisely (4) after multiplication by $1-z^b$. A second hit would violate the same bound. Also, after an actual second hit its reset gives this small output bound if it fits in the word, by the duration estimate in (3). A hit on the last output instead gives an initial hit in the next word.

For $q\ge2$ an input at least $(k-q+1)M$ is called high. It gives a hit strictly before $(q-1)Q$, by removing that spatial prefix and using the strictly early estimate of NextFastTable at $g+k+1\ge3D/4+4$. The certificate retains only digits with $k+7\ge3D/4+4$ and uses $g\ge6$ by PhaseCharge. The upper bound $g+k+1\le1.6 b$ follows from FastLines. A hit before $(q-1)Q$ has the consequences of WrapWindows, Section 2. For $q>d$ it gives a second hit or a high input at $q-1$. For $q\le d$ a second hit is forced by $(k+q-1)Q+1$. These conclusions use only the lower comparison after the reset and retention. In particular when the input is already a hit, the next one is by $kQ+1$.

## 2. Inner choices at both ends of the spatial interval

Use words $q=5,4,3,2,1,0$ and $3\le d<b/3$. For a retained digit choose $1\le J\le0.29b$ with (3) at $(k,2,x_1)$ and $t=p+J+3$. Use either
$$
       Q/100\le L\le JQ,\qquad\text{or}\qquad
                          M-dQ+Q/100\le L\le M .                    \tag{5}
$$
A hit after $tQ$ at $q=1,2$ with its reset in that word gives an upper bound at the deadline of $JQ+O_b(h)$ in the first range or $M+O_b(h)$ in the second. Apply the subcritical excess estimate of WrapWindows with the respective position pivot and the clock prefix $tQ$. The coefficient is at most $g+2+J-t<c$ in both cases.

Therefore an input at most $x_1 M$ at $q=2$ suffices for agreement among all paths of that same phase and size. In the first range they enter word one in the common interval of NextFastTable and meet there. In the second range they enter word one below $M+O_b(h)$, which fits (3) in the limit also when $x_1=1$. That first hit is again late with its reset by clock $kQ+2$, and the output is bounded above by $M+O_b(h)$. To check the other side, start at the later of $kQ$ and the reset output. If $M$ has not been reached since the reset, retention gives a height at least $kQ+Q/100-o_h(M)$. Removing $kQ$ from both coordinates gives $g+1$ for target $dQ$ from clock zero, one or two. The lower test gives this target in time. Hence at the end any deficit below $M$ is at most $Dh+o_b(h)$ by the reverse bound. In word zero remove $M$ in position. This gives exactly the signed rule of order $h$ at $g+1$ and its common record by NextFastTable, Section 2, before $Y$ can be attained.

The same conclusion holds if a second hit occurs at $q=2$ by its guaranteed deadline following an early first hit. Its reset fits and passes the required time test by separation. Consequently every moderate input at $q=3$ or earlier in the list is sufficient, and so is any high input or first hit before $(q-1)Q$ at $q=5,4,3$. Indeed the high case either gives a small output or remains high until the second hit is forced by $q=2$ at the latest.

Fix two paths of the same phase which have not agreed by the end. At least one of them must avoid these sufficient input and reset bounds. On such a path both $q=5,4$ have just one hit, in
$$
                            [(q-1)Q,(q+1)Q).
$$
For the upper endpoint, a reset after a hit at or beyond $(q+1)Q$ gives on the last nonnegative excess above $M$ a comparison at $g$ on removing that time prefix. Use WideFast from the entry $O_b(h)$ through $(b-q-1)Q$. A terminal state below the pivot is small already. Otherwise the terminal height is at most $(4+\rho b)M$ or $(b-q)M+O_b(h)$. These are moderate or high at $q-1$. For $q=4$ the test
$$
                         r^4(r^{k-6}-r^k)>1-r^5
$$
then bounds its input $w_4$ by
$$
                       (k-6)M<w_4<(k-3)M.                           \tag{6}
$$
The right side follows from the high-input exclusion.

In word five remove $5Q$ in time and $M$ in position on the last nonnegative excess after the reset. At clock $5Q$ a post-reset excess above $M/20$ would, at $g+1$, attain or come within bounded deficit of the smaller of $(b-5)M$ and $(k-1)M$ in time. This gives another hit or an input at word four at least $(\min(b-4,k))M-o_h(M)$, which contradicts (6). The excess stays positive in this use by retention. Thus the last portion starts within $M/20$, possibly later by a fresh crossing. By (6) its endpoint $w_4-M$ satisfies (2) with
$$
         d'=b-5,\qquad K\le K_0,\qquad K<(1-\rho)b-d-11.
$$
An earlier hit of $d'M$ is excluded by retention. We have
$$
                       d-1\le t<d+5+\rho b .                        \tag{7}
$$
Indeed the position above $(l-1)M$ at the endpoint is positive by retention from the last high cut, and $w_4-M<(k-4)M$ gives the lower bound. The low alternative and the lower bound in (6) give the upper bound.

### Varying the signed clock prefix

Use these inner words for the signed comparison of Section 1 of [FixedFastTransfer](FixedFastTransfer.md). In that notation the inner height is $h'$ and the signed order is $r_*=h_{\rm outer}-1$. Use the present $M=b^{h'}$, $Q=M/b$, $k=b-d$ in
$$
                 L=Dh'+k+kM-Dr_* .
$$
For the outer digit $d_o$ the signed coefficient is $A=g+d_o+1-2D$. Choose a complemented prefix with
$$
             s(v)=g+5+k-A-D=4+k-d_o+D,\qquad v\bmod b=5 .
$$
The six words now have exactly the required indices $5$ down to zero, by the formula of that section. The initial bound there applies because $L$ is a fixed positive fraction of $M$ at each fixed base. The cost above the units digit is at least $u$, using $d_o<b/4$. Make these remaining units distinct ones at positions that are positive multiples of the order of $b$ modulo $u$, or one greater than those multiples. For $u=1$ no prescription is needed. This realizes every residue of $v$ in the coset of $D\mathbb Z$ modulo $u$ specified by its digit sum. All chosen prefixes are fixed integers at this base and fit at large orders.

If two signed paths of the same normalized phase fail to agree, each such prefix requires a witness of (6)–(7). At the different word-five origins their phase indices under $\sigma^M$ form a coset of size $u/G_0$ with $G_0=\gcd(D,u)$. The terminal tag is that phase advanced by $5Q+lQ=(b-t)Q$. Equivalently at a given terminal record the allowed $t$ form one residue class modulo $G_0$, since $\sigma^Q$ also generates the orbit and $M=bQ$. A fixed $t$ determines the incoming phase. Thus these witnesses require at least
$$
           B_u=\left\lceil
          \frac{u/G_0}{\lceil(6+\rho b)/G_0\rceil}\right\rceil
$$
different terminal records, by (7). Retain digits with $B_u K>u$. For every such digit a failure requires $Z>u$. Since $Z$ is integral of upper mean at most $u$, a positive lower density of inner heights has $Z\le u$. They work simultaneously for both ranges and all retained digits, phases and outer choices.

## 3. Outer choices and the next word

Use four words from $q_*=d+3$ down to $d$, with $3\le d<b/4$. Take $Q-Q/(4b)\le L\le Q$ and require (3) at $(k,d,x_1)$ with $t=p+d+2$. In the final word seek a hit **after** $tQ$ and by $(b-1)Q+1$ with its reset, and no later hit. This is enough for Section 3 of FixedFastTransfer. Indeed the only use of the lower time bound for this reset was to bound the excess over $Q$ by $O_b(h)$. The present clock prefix gives coefficient $g+d+1-t<c$ as required. All those signed calculations are unchanged. The number of words removed in its Section 2 is now four, with the number of remaining words $j=3,2,1,0$.

For a failure at a given digit the first two words, of indices $q=q_*$ and $q-1$, again require just one hit each. Their output clocks must satisfy
$$
                     [(s_0-1)Q,s_0Q)\quad
                         \text{at index }s_0=q,q-1 .                \tag{8}
$$
Indeed a moderate output from either gives input at most $x_1 M$ in the last word by (4). A high output propagates until a second hit, which gives a small output, an initial hit at the next index, or the required late reset in the last word. The separation part of (3) at $(k,d,x_1)$ applies to this last second hit. The high-input argument excludes an early first hit. A first hit at or after $s_0Q$ gives a moderate or high output at the next index by removing $s_0 Q$ after the reset, using WideFast at $g$ from $L+O_b(h)<0.30M$. As in WrapWindows this gives (8).

Choose an integer $e_0\ge1$ with
$$
                 r^{q-1}(r^{k-q+1-e_0}-r^k)>1-r^{q-1}.
$$
Thus the output $w_*$ in the first word, which is the next input, satisfies
$$
                     k-q+1-e_0<w_*/M<k-q+2 .                        \tag{9}
$$
The lower bound is the mass required to reach $Y$ by the time in (8). The upper bound excludes a high input. Remove $(q-1)Q$ in time after the first reset. The coefficient is $g+1$ and the reset height fits $M/20$. The endpoint satisfies (2) with
$$
        d'=b-q+1,\qquad K\le K_0,\qquad
                  K<(1-\rho)b-d-q+1-e_0-4 .
$$
Again retention excludes a previous attainment of $d'M$. As in (7),
$$
                         2\le d-1\le t<d+e_0+3+\rho b .             \tag{10}
$$

Here is a strengthening of the cost in WrapWindows. **For fixed final phase, a terminal record and a duration $t$ can serve just one digit $d$.** Suppose the same record and $t$ occurred for $d_1<d_2$, and put $s'=d_2-d_1$. By Section 1 the endpoint above $(l-1)M$ is identical in the two witnesses. Since $l=b-q+1-t$, the second word starts in the second witness at precisely $s'M$ below its starting point in the first. Its target is also $s'M$ lower and its coefficient is $s'$ higher.

Up to the first hit in that word the difference thus remains exactly $s'M$. Indeed the smaller position $x$ is nonnegative below $(b-d_2)M$ and $s(x+s'M)=s(x)+s'$. This proves equality of the two hit clocks by induction. But the two half-open intervals in (8) for these clocks are disjoint. This contradiction uses neither the estimated width in (9) nor an independence assumption about the words.

For a fixed final phase $\pi$, the terminal tag is $\sigma^{-3M-tQ}\pi$. Thus $t$ is determined modulo $u$. Take any nonempty subset of $n$ retained outer digits, let $K_*$ be their minimum length $K$, and let $T_*$ be the maximum over them of the greatest integer strictly below the right side of (10). A failure for every one of these digits, possibly with different $L$ and initial states, costs at least
$$
                  Z\ \ge\ K_*
               \left\lceil\frac{n}{\lceil(T_*-1)/u\rceil}\right\rceil .
                                                                    \tag{11}
$$
This count is for a **single** prescribed $\pi$. A digit without failure works for all its choices of $L$ and initial states simultaneously at that phase.

## 4. The overlap

Let $A_{\rm out}$ be the largest right side of (11) among the tested initial segments of the outer list. The upper density of heights without a working outer digit for the prescribed phase is at most $u/A_{\rm out}$. The inner choices in (5), transferred to candidate outer heights by $r_*=h_{\rm outer}-1$, supply the fraction
$$
           A_{\rm in}=\frac{1}{bD}
             \sum_{\text{retained inner }d}(J+d-0.02)             \tag{12}
$$
of $[1,M]$, up to a vanishing rounding error, at every sufficiently large good inner height. In fact the length of each range in (5) is divided by $D$ in the height variable. They are disjoint for the same digit and for distinct digits since $k$ changes by at least one. They lie inside $[M/2,M]$ for large $M$ since $d<b/3$, $d\ge3$, and $h'=o(M)$.

The [integer certificate](verify_fixed_base_windows.py) gives
$$
                           A_{\rm in}>u/A_{\rm out} .
$$
Use the inner choices at an inner height between $\sqrt{\log_b V}$ and $\tfrac12\log_b V$ as in FixedFastTransfer, Section 1. The overlap therefore gives the needed outer height for every sufficiently large $V$ and every fixed final phase. The clock-one translation and the propagation of an interval of failures in Sections 2–4 there prove the theorem. $\square$

The certificate chooses weights numerically and checks both support inequalities and all power comparisons by integer bounds of denominator $10^{20}$. The timing and mass tests are strict. In (4) it uses the inequality after multiplying by $1-z^b$, so one reset interval contributes $1-z$. It rounds $K$ down strictly even at an integral endpoint and rounds $T_*$ down in the same way. It checks 1,838 base and orbit-size combinations from 7,692 nonzero cycles. Three bases in the range have no nonzero cycle. The smallest certified difference in the last inequality is $17971/2240100$, at $b=132$, $u=65$. These checks concern the comparison of the two height ranges for the possible periods. They do not test (1) on actual values of the coefficients.
