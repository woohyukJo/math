# A bounded set of endpoints from the last reset

**Status.** Conditional comparison lemma at a fixed $b\ge128$. The conclusion counts values at fixed order while the reset height varies. We need no uniqueness of the signed table and no distribution hypothesis on its tags.

Write $D=b-1$, $s=s_b$, $F(x)=x+s(x)$. On one minimal rotation orbit $\mathcal P$ of a nonzero stable cycle use the exact finite-peak threshold $c_0$ of [ExactFloor](ExactFloor.md) and first coefficient $g$ for speed $b$. Assume
$$
                           4\le g-c_0\le0.60b .                       \tag{1}
$$
An ordinary comparison at $a$ uses $x'=F(x)+a-s(t)$ and normalized phase $x-t+a-1\equiv2^t p\bmod D$, $p\in\mathcal P$. In this note require the following test at $g$.

**Passage test.** At clock zero from every sufficiently large initial height, the ordinary comparison at $g$ attains every sufficiently large simple target $jV$, $V$ a power of $b$, $1\le j<b$, by $(j+1)V/b$ without a previous negative output. An initial height already at the target or above counts. The cutoffs are uniform in the height and target.

Uniform success at $g$ suffices by [FastDelay, Section 5](FastDelay.md), using the next multiple. The test also follows from the simple-target conclusions of [AdjacentFast](AdjacentFast.md) without an infinite continuation argument.

## 1. The rule and the conclusion

Set
$$
 M=b^h,\quad B=M/b,\quad k=b-4,\quad Y=kM,\quad
             p_*=\lfloor0.60 b\rfloor,\quad M-0.8B\le L\le M-0.3B,
               \quad L\equiv2k\bmod D .
$$
Take consecutive words indexed by $d=-2,-1,0,1,\ldots,d_*$, where $0\le d_*\le p_*-4$. In each word use clocks $0\le i<M$, coefficient $a=g-d$, and
$$
 w'=\begin{cases}
           F(w)+a-s(i) & 0\le w<Y,\\
           F(w-Y)+a-1+L-s(i-1)& w\ge Y,\ i>0,\\
           F(w-Y)+a+L-Dh & w\ge Y,\ i=0 .
      \end{cases}                                                   \tag{2}
$$
Pass the final output to the next word. Start with $L/2\le w\le Y+2Dh$ and phase $w+a-1\in\mathcal P$ modulo $D$. The phase expression $w-i+a-1$ doubles at each update, including resets, and agrees across the change of coefficient. Word origins preserve $\mathcal P$. A hit is an input or output at or above $Y$. Its update is called a reset.

**Theorem.** Take any sufficiently large integer $l$, $H=b^l$, $\kappa=b-9$, and any integer $h$ with
$$
                   0.01H\le Dl+\kappa+\kappa H-Dh\le0.02H .          \tag{3}
$$
At this fixed $h$ the set of all final values $W$, over **all** the choices of $L$, starting heights, phases and $d_*$ above, has cardinality bounded independently of $h$. Every such value satisfies
$$
                               M-o_b(M)\le W<Y .                     \tag{4}
$$
The implicit constants may depend on the fixed orbit. The heights (3) work simultaneously for all orbits satisfying the hypotheses.

## 2. Finite images on a shorter signed clock

We first give the inner comparison. At signed order $h$ use
$$
 \sigma_h(z)=\begin{cases}
       s(z)&z\ge0,\\
       Dh-1-s(-1-z)&-b^h\le z<0.
 \end{cases}
$$
On the **last** $h^2$ inputs before clock $B$ suppose
$$
 z'=z+\sigma_h(z)+A-s(t),\quad
       -Dh-o_b(h)\le z\le O_b(h),\quad
                   z-t+A-1\equiv2^t p\bmod D,\quad p\in\mathcal P .  \tag{5}
$$
Here $A=g-d+1-D$ with $0\le d\le p_*-4$. Then $z(B)$ takes boundedly many values at fixed $h$ as in (3). We only impose (5) on this terminal interval.

We detail two facts about ordinary portions. At coefficients $g+4$ through $g+7$ from clock zero or one and sufficiently large positive height there is passage by the fast deadline plus one. Indeed [FastTrialGap, Section 5](FastTrialGap.md) gives $f\le g\le f+4$. If there is a trial success then Section 1 there gives the witnesses for [FractionalTracking](FractionalTracking.md). Apply it from $f+4$ upwards. In the fallback $g\ge\lfloor b/2\rfloor+2$ use [ZeroLeadRows, Section 2](../rivers/ZeroLeadRows.md) and the translation for larger coefficients in [NextFastTable, Section 1](NextFastTable.md). A bounded miss at the deadline is repaired on the next step by the digits below the target.

At $g+4$, starts from $[\delta H,0.25H]$ at zero, for any fixed $\delta>0$, give just boundedly many states by $2H/b+1$, before $3H$. Here it suffices to project the **second** record as in NextFastTable, Section 3. The first cap of FastDelay applies with $d_0=g+4-c_0+2$ since
$$
                          1.042(0.25+0.60+8/128)<1 .
$$
The first attainment of $H$ by $H/b$ thus leaves positive excess $O_b(l)$ through that clock. Any deficit after attainment is at most $Dl+o_b(l)$ by the reverse estimate of [AnyStride](AnyStride.md). A miss has bounded deficit by the lower test. On the second cell use the signed origin of order $l$ at $H$. The signed lower test follows from FractionalTracking, or initial repair within two steps and ZeroLeadRows in the fallback case. The positive portions start at polynomial height. As $g+4\le\lfloor b/2\rfloor+7$, [FastBand, Section 3](FastBand.md) bounds leads and overshoots, and the lower test bounds misses at the cut. There are only boundedly many possibilities for this second record. The updates from any of them through $2H/b+1$ are deterministic. Positivity in original coordinates through this observation follows from retention by AnyStride. No exclusion of a zero lead is needed.

Put $L'=Dl+\kappa+\kappa H-Dh$. In (5) take four words of length $H$ with clock prefixes
$$
           U=b^{h-1-l}-1-v+j,\qquad j=0,1,2,3,\qquad
                 s(v)=g+7+\kappa-A-D .
$$
The prescribed digit sum is $\kappa+6+d$. Choose a fixed $v$ with units digit three. All four words fit in the prescribed last $h^2$ clocks since $h\asymp_b H$. For $u=\kappa H+z$ the ordinary coefficient is $Dh-Dl-\kappa+A-s(U)=g+7-j$. On attaining $\kappa H$ the update is instead $F(u-\kappa H)+g+7-j+L'-s(i)$ at local clock $i$. These are exactly [WrapWindows, (2)](../rivers/WrapWindows.md). The phase is unchanged by the coordinate translation, with all removed clock prefixes multiples of $H$.

Initially $L'/2\le u\le\kappa H+2Dl$. The lower bound follows from (5). On the preceding $h$ clocks the costs are $Dh-O_b(l)$ by complementation at $B$. Thus an inherited positive run of order $O_b(h)$ ends within bounded time. Fresh nonnegative states are $O_b(l)$ and immediately fall, and on the last bounded number of inputs before the word the cost is at least $Dh-Dl-O_b(1)$. This gives the stated upper bound. Each reset gives $L'+O_b(l)$ and the retention argument of WrapWindows keeps all states above a fixed positive fraction of $H$ between resets. For the finite collection of prefixes the $o_b(h)$ and $O_b(h)$ in (5) are understood to be uniform.

For clarity we check the four words with indices $q=7,6,5,4$ at their new digits. First hits occur by $\kappa H/b+1$, including the first hit after an initial reset, by the ordinary lower test. Use the weak weight $r_0$ of FastDelay with $r_0^b>0.959$. From height at most $\alpha bH+o_b(H)$ a hit in duration $\nu H$ requires in the limit
$$
             b\nu+2\ \ge\ (\kappa-\lceil\alpha b\rceil)
                      r_0^{\kappa+q-1} .                            \tag{6}
$$
This follows from digit mass in first-digit units as in WrapWindows. From a reset use $\lceil\alpha b\rceil=1$, giving duration greater than $0.85H$. Thus a third hit is impossible. For a hit after $0.78H$ the reset, if it fits, gives terminal height below $0.03H$. Indeed use the spatial prefix $\lceil0.02 b\rceil H/b$ and time prefix $\lfloor0.78 b\rfloor H/b$ on every nonnegative excess. The coefficient is below $c_0$ since
$$
                   0.60 b+7+\lceil0.02b\rceil<\lfloor0.78b\rfloor .
$$
All crossings start at $O_b(l)$, so ExactFloor precludes even one further spatial cell. This proves the bound and excludes a later hit.

At $q=7$ the output is at most $(4+0.30b)H$ or is itself a hit. A second hit was just covered. Otherwise after the reset consider the last excess above $H$ from time $8H/b$ on. A large entry already there, above $H/20$, forces the remaining $(\kappa-1)H$ by the passage test at $g$. The removed prefixes give exactly this coefficient, and $\kappa+8<b$. Otherwise the entry is small, possibly a later crossing. [WideFast](WideFast.md) at the remaining $b-8$ cells gives the stated upper bound since a continuing record would force another hit.

At $q=6$ an input which is a hit gives another hit by $\kappa H/b+1$ and the separation estimate above applies. From the other range (6) gives first hit after $0.54H$. Use $z_0=\exp(-4.7/b)$, an allowed weight by WideFast. From the reset to the next hit or end the position mass in units of $bH$ is bounded in the limit by
$$
 \frac{1}{L_{z_0}}+
        \frac{\exp[-4.7(0.54-1/b-6/b)]}{1-\exp(-4.7)}
                  <1-\exp[-4.7(0.07-1/b)]\le V_{z_0}(0.07),
$$
where $L_z=\sum_{a=0}^D z^a$ and $V_z$ is cumulative digit mass. Thus the output is below $0.07bH$. At $q=5$ the duration in (6) is now greater than $0.78H$, so the output is below $0.03H$. At $q=4$ the bounded second-record observation applies. Its boundedly many outputs at fixed $h,l$ determine all later states through $B$ under (5), including the clocks after these four words. This proves the asserted finite image for the required $A$'s.

## 3. The hit times on the longer clock

Return to (2). Each hit gives a height at most $Y+2Dh$ by the digit bound, and each reset gives $L+O_b(h)$. As in WrapWindows, a drop by a fixed fraction of $M$ is impossible on any ordinary part, by complementing at $bM$ in space and $M$ in time, using AnyStride. The words remain positive.

Use $\rho=0.285$ for $128\le b<640$, $\rho=0.30$ otherwise. This is the terminal factor of [DenseEntry, Section 1](../rivers/DenseEntry.md), using the slack in FastDelay. We will use the following implication of FastDelay. For $a=g$, on a nonnegative portion started at any clock through $M$ from height at most $M/20$, consider a target $jM$ with $2+\rho b<j<b$. Either this target is attained by $(j+1)B$ or the peak through $M$ is at most $(2+\rho b)M$. A portion ending before either time is interpreted only up to its end, and we use this assertion for portions lasting until attainment or the full end.

Indeed if a record projects at $2B$, it continues to $(j+1)B$, forcing attainment. Otherwise any later crossing of $2M$ has delay $\gg_b h^4$ from $2B$ and entry $O_b(h)$. This includes an original entry after that cut, since it must gain more than $M$ in steps of size $O_b(h)$. Apply the delayed bound there after removing the two matching prefixes. Before the cut the first two caps give at most $2M+O_b(h)$. This proof gives the peak estimate even when a proposed first hit stops the comparison before $M$.

**Preparing the input.** At $d=-2$ a hit is forced by $(k+3)B$. If none has occurred by $2B$, remove this prefix in time and use the passage test at $g$ with target $kM$. Any two hits in a word with $d\ge-2$ have separation greater than $0.85M$ by (6) with the new digit $k$ and $q=-d$. After a hit later than $0.85M$, any reset that fits leaves output at most $M+O_b(h)$. On excesses above $M$ remove $\lfloor0.85b\rfloor B$ in time, giving coefficient below $c_0$ with fresh entries of height $O_b(h)$. Thus there cannot be three hits.

If the first word has only one hit and the output exceeds $M$, consider the final excess above $M$ after the reset, from time $3B$ on. The coefficient is $g$. With excess already above $M/20$ at $3B$ the passage test at target $(k-1)M$ forces a second hit. For a later crossing or a smaller entry use the implication just proved with $j=k-1$, since $k+3<b$. Hence the input at $d=-1$ is at most $(3+\rho b)M$ or is itself a hit.

**Induction over the remaining words.** At $d=-1$ there is a hit by $(k+2)B$, counting only hits after clock zero. If needed wait until $B$ and remove that time prefix to apply the passage test. In the case of an initial hit its reset has occurred at clock one and the same argument applies. At $d=0$ a hit by $(k+1)B$ is forced directly from the positive input by the passage test.

For $1\le d\le d_*$ we claim the alternative
$$
 \begin{array}{ll}
  \text{a hit by } (k-d+1)B, &\text{or}\\
  \text{no hit and output at most }(d+2+\rho b)M .&
 \end{array}                                                        \tag{7}
$$
If there is a hit, use the last nonnegative excess over $dM$ through it. Otherwise use the last such excess through the end when the output exceeds $dM$. The removed spatial prefix gives coefficient $g$ exactly up to attainment of $(k-d)M$ in the translated position. For initial excess greater than $M/20$ use the passage test. A fresh entry has height $O_b(h)$. Thus for every other entry use the implication above at $j=k-d>2+\rho b$. This proves (7). In particular a late new entry cannot give a late first hit.

In all words $-1\le d\le d_*$ any first hit after clock zero occurs **after** $(p_*+2-d)B$. This assertion and the following output bound hold by induction. At $-1$ use the prepared input or the reset on clock zero. From the preceding output bound after a hit or from (7), a bound for the input in all cases, after the initial reset if needed, is
$$
                      (\max(3,d+1)+\rho b)M+o_b(M).
$$
The weak mass test gives the asserted delay since
$$
    0.959\big(k-\lceil\max(3,d+1)+\rho b\rceil\big)
                                 >p_*+2-d .                        \tag{8}
$$
Here the clock mass through an integer number of cells is bounded by that number of first-digit units. There is no loss for two partial cells. For (8) it suffices to check $0.959((1-\rho)b-8)>0.60b+3$ at $b=128$ and $640$ with their respective $\rho$. For $d\ge3$ each increment of $d$ increases the slack.

Every hit under consideration has a reset inside the word by the upper bounds. On excess above $M$ after it remove $(p_*+2-d)B$ in time. The coefficient becomes
$$
                      g-d+1-(p_*+2-d)=g-p_*-1<c_0 .
$$
The reset starts below $M$, every crossing enters at $O_b(h)$, and ExactFloor bounds the excess by $O_b(h)$ through the end. No further hit is possible. This completes the induction, including the exclusion of a high input from $d=0$ on.

## 4. Only the last hit matters

For every word $d\ge0$ having a hit, we now show attainment of $M$ **after** its reset. By time $(k-d+2)B$ the reset has occurred. If $M$ is not already attained after the reset, the height is still at least $M-0.8B-o_b(M)$ at that clock. Remove $(b-2)B$ in position and $(k-d+2)B$ in time. The coefficient is
$$
                       g-d+b-2-(k-d+2)=g .
$$
The remaining target $2B$ is attained by local clock $3B/b$ by the passage test. The entry was above $B$, and the two prefixes add exactly on all inputs up to this attainment. This leaves at least one full $B$-cell before the end.

After attainment any deficit below $M$ is at most $Dh+o_b(h)$ by complementation at $M$ in both position and clock, starting from $Dh+O_b(1)$ on a fall and using AnyStride. Section 3 bounds the positive excess by $O_b(h)$. Thus on the last $h^2$ inputs, with $z=w-M$ and $t=i-(b-1)B$, the rule is exactly (5) at $A=g-d+1-D$. Indeed $s(M+z)=1+\sigma_h(z)$. Removing $(b-1)B$ clocks preserves the orbit. Section 2 bounds the number of possible endpoints of this word independently of $h$.

There is at least one such word, since $d=0$ has a hit. Choose the **last** one. All subsequent words use only the first line of (2), which contains no $L$. Thus for each fixed pair of last hit index and terminal index only boundedly many final values are possible, uniformly in $h$. There are only boundedly many such pairs. The hit word ends at $M+O_b(h)$, so (4) follows from retention and (7). This proves the theorem. $\square$

The [arithmetic checks](../rivers/verify_last_reset.py) include the signed translations and the constants. See [VariableHeights](../rivers/VariableHeights.md) for the use of this bounded set.
