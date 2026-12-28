# Two ranges of heights for the fast comparison

**Status.** Fixed-base hand proof under the assumptions below. It adapts the large-base argument of [PositiveWraps](PositiveWraps.md) and [ThreeCrossings](ThreeCrossings.md). The outer estimate counts different choices of a digit at a **fixed final phase**. The inner estimate is simultaneous in the phase. The two distinct quantifiers are important in [FixedFastTransfer](FixedFastTransfer.md).

Write $D=b-1$, $s=s_b$, $F(x)=x+s(x)$, and $\sigma$ for doubling. On one minimal orbit $\mathcal P$ of size $u$ on a nonzero stable cycle use the exact finite-peak threshold $c$ and first coefficient $g$ for speed $b$. In this note suppose
$$
    b\ge1024,\qquad g-c\le0.60b,\qquad
          \exists f\in\sigma^{-1}\mathcal P:\quad
                           g+1\le f<(D+g-1)/2 .                    \tag{1}
$$
Require also at least one hit on the stabilized list at $g$. Thus [NextFastTable](../comparison/NextFastTable.md) applies and the number of records on the orbit at $g$ equals $u\le D/2$.

## 1. The words and the two conclusions

At height $h$ put $M=b^h$, $Q=M/b$, $H=Dh$. Choose an integer $d\ge3$, put $k=b-d$, $Y=kM$, and use a positive integer $L\equiv2k\bmod D$. In each word use $M$ clocks $0\le i<M$ and the rule
$$
 w'=\begin{cases}
        F(w)+g+q-s(i)&0\le w<Y,\\
        F(w-Y)+g+q+L-s(i)&w\ge Y .
     \end{cases}                                                    \tag{2}
$$
Word indices $q$ decrease by one. The output is the next initial height. Attainment of $Y$ is called a hit, including an initial value there or above, and the update from a hit is called a reset. All updates advance the clock. The phase $w-i+g+q-1$ doubles within words since $Y\equiv k$ and $L\equiv2k\bmod D$, and it agrees at a boundary with the phase for the next index. Start anywhere in $[L/2,Y+2H]$ with phase in $\mathcal P$. The consecutive word origins preserve the orbit since the rotation by $M$ clocks does.

**Inner words.** Use $q=7,6,\ldots,1$, with
$$
        3\le d\le\lfloor0.18 b\rfloor,\qquad
       0.003M\le L\le \min(0.29,0.35-d/b) M.                       \tag{3}
$$
There is a set of heights of positive lower natural density at which, for each fixed choice in (3), all paths of the same initial phase agree before the end. These heights work simultaneously for every choice in (3) and every phase.

**Outer words.** Use $q=d+6,\ldots,d$, with
$$
       3\le d\le\lfloor0.11 b\rfloor,\qquad
                          Q-Q/(4b)\le L\le Q.                       \tag{4}
$$
Fix a final phase $\pi\in\mathcal P$. Outside a set of heights of upper natural density less than $0.035$, **some** $d$ in (4) works for every $L$ in (4) and every path with this final phase. Working means that the last word has a hit with output clock $T_*$ satisfying
$$
                  (k-0.032 b)Q\le T_*\le (b-1)Q+1                   \tag{5}
$$
and its reset occurs in the same word with no later hit. It is not necessary that different paths agree in advance of this hit.

## 2. Three ranges of initial height

All estimates from here on hold at sufficiently large $h$ for fixed $b$. At a hit the height is at most $Y+2H$ by the digit bound, including a hit on a last output. Every reset yields $L+O_b(h)$, and the paths remain positive. In fact between resets a drop by a fixed fraction of $M$ is impossible. Use complementation below $bM$ in position and $M$ in time with [AnyStride, (2)](../comparison/AnyStride.md). The complementary comparison has a fixed coefficient at this base. This argument applies up to the next hit, so the bounds are uniform over any fixed number of words. The same argument applies after a hit of an intermediate level and before a later hit of $Y$.

A first hit occurs by output clock $kQ+1$, using the lower test of NextFastTable, Section 1. If a word starts at a hit, the initial reset still gives the next hit by $kQ+1$, now from clock one. In all these statements the positive starting heights, unless already hits, are bounded below by a fixed positive multiple of $M$.

We give the timing estimates explicitly. Use [FastDelay, (5)–(6)](../comparison/FastDelay.md) with $r=e^{-\lambda}$ at parameter $0.95 b^2$. Thus $\lambda\le\log b/(0.95 b^2)$. Divide positions by $bM$ and clocks by $M$, so a portion has output mass increase at most $r^{-q}$ times its clock mass in the limit. From height at most $\alpha bM+o_h(M)$ the time taken to reach $Y$ in units $M$ is at least
$$
             k/b-\alpha-0.011                                     \tag{6}
$$
for $0\le\alpha\le0.30$. Indeed in units of the mass of the first digit zero, the required mass is at least $(k-\lceil\alpha b\rceil)r^{k-1}$ and a duration $\nu$ supplies at most $r^{-q}(b\nu+2)$. Use $k+q\le b+7$, $\lambda(b+7)<0.0073$ and $3/b\le3/1024$. All constants have strict slack before passing back from the limit. In particular a hit following a reset is late, meaning that its output clock is at least $(k-0.032 b)Q$. The same holds for a first hit from a height at most $0.02 bM$. No word can have three hits since the two intervening durations would sum to more than $M$.

A late hit whose reset fits gives an output at most $\lceil L/Q\rceil Q+O_b(h)$ and excludes a further hit. Remove $\lfloor k-0.032b\rfloor Q$ in time and $\lceil L/Q\rceil Q$ in position after the reset on any nonnegative excess. The coefficient is bounded by
$$
           g+q+\lceil L/Q\rceil-\lfloor k-0.032b\rfloor<c.
$$
For (3) use $q\le7$, $g-c\le0.60 b$, $L/Q\le0.35b-d$. For (4) use $q\le0.11 b+6$ and $L/Q\le1$. Before an excess of $Q$ the prefixes add exactly, so the linear bound of [ExactFloor](../comparison/ExactFloor.md) applies from every fresh entry of size $O_b(h)$. In particular every output here is below $0.30M$ and still above a fixed positive fraction of $M$. This is the **small** range, which is preserved at each further word because the first hit is by $kQ+1$.

An input at most $0.30 bM$ gives an output at most $0.02 bM$. Indeed the first hit has output clock at least $0.509M$ by (6). Use $z=\exp(-6.55/b)$ after its reset with the same mass bound. This is an allowed weight because
$$
            L_z=\sum_{j=0}^D z^j\ge b(1-e^{-6.55})/6.55
                                          >e^{6.55\cdot0.60}.
$$
On any portion from the reset until another hit or the end, the limiting position mass is bounded by
$$
      1/L_z+e^{-6.55(0.509-1/b-0.12)}/(1-e^{-6.55})
             <0.09 < 1-e^{-6.55(0.02-1/b)}\le V_z(0.02).
$$
Here $q/b<0.12$ and $V_z$ is the cumulative digit mass of FastDelay. This proves the assertion and excludes a second hit. Consequently a moderate input, in this wider range, gives a small output after at most two words.

Finally call an input **high** at $q\ge2$ if it is at least $(k-q+1)M$. From it there is a hit strictly before clock $(q-1)Q$. For an input below $Y$ remove $(k-q+1)M$ in position. The coefficient up to that hit is $g+k+1$, between $3D/4+4$ and $1.6b$, since $6\le g\le\lceil b/2\rceil+8$. Use the strictly early estimate from NextFastTable, Section 1, for the target $(q-1)M$. These prefixes add on all inputs before that target, and the lower estimate prevents loss of sign in the translated comparison.

In fact **any** first hit before $(q-1)Q$ has the following consequence. Its reset occurs by that clock. Unless another hit has already occurred, remove $(q-1)Q$ in time there. The remaining coefficient is $g+1$ with a large positive entry. If $q\le d$, another hit is forced by $(q-1+k)Q+1\le(b-1)Q+1$, by NextFastTable. It is late and gives a small output. If $q>d$ and there is no second hit, apply the lower estimate to $(b-q+1)M\le Y$. The endpoint is at least $(b-q+1)M-o_h(M)$, by retention after attainment or the bounded miss. This is high for $q-1$, since $d\ge3$. Any second hit, at whatever $q$, is late. A second hit on the final output gives a hit on entry to the next word and therefore a small output there. Thus a high input propagates down to a small one or forces a late reset in word $d$. In (3) it gives a small input at word one, since the high case must resolve by $q=2$ at the latest.

## 3. Two forced first hits

Consider one path. For (3) assume its input at word one is not small. For (4) assume it fails (5) with the required reset. In both cases take $q$ to be the **first** word index, either $7$ or $d+6$. The first hits in both $q$ and $q-1$, writing $s_0$ for the word index being considered, must have output clocks in
$$
                         [(s_0-1)Q,s_0 Q).                         \tag{7}
$$
Indeed an earlier hit was treated in Section 2. A second hit would also suffice for the required result, so there are no second hits here. If the hit occurs at or after $s_0 Q$, subtract that time prefix after its reset. The rule is now at $g$ from at most $0.30M$ at some clock, up to time $(b-s_0)Q$. By [WideFast, (1)](../comparison/WideFast.md) the output is at most $(3+0.30 b)M$ or is $(b-s_0)M+O_b(h)$. In the latter case it is high for $s_0-1$. In the former case the argument of (6) and the stronger weight still work with initial fraction $0.30+3/b$ in place of $0.30$. Specifically replace $0.509$ by $0.505$ in the strict mass test in Section 2. Thus the next two words give a small output. Both cases contradict the chosen failure.

Put $\epsilon=0.13\log b$. The input in each of the two words must now belong to
$$
                   ((k-s_0-\epsilon)M,(k-s_0+1)M).                \tag{8}
$$
The upper endpoint was excluded by the high input argument. From the lower endpoint the weak mass bound through $s_0 Q$ cannot cover the distance to $Y$. Indeed above this starting position the last $s_0+\epsilon$ units of length $M$ below $Y$ contain $s_0$ full intervals and an additional $\lfloor b\epsilon\rfloor$ subintervals of length $M/b$. In first-digit units a full interval contributes at least $r^k$, and a subinterval contributes at least $r^{k+D}/b$. The sufficient inequality is
$$
                     r^{k+s_0}\big(s_0+r^D(\epsilon-1/b)\big)>s_0 .
$$
It holds since $e^{\lambda(b+7)}-1<1.07\log b/b$, $r^D>0.99$ and $s_0<0.116b$. The upper mass through this deadline in the same units is at most $r^{-s_0}s_0$. This proves (8).

## 4. How many terminal records are needed

Remove $(q-1)Q$ in time on the portion after the reset in the first word. It starts at most at $0.30M$ at some clock and evolves at $g+1$ to duration $d'Q$, where $d'=b-q+1$. Its endpoint $w_*$ is the input in the second word. By (8),
$$
                  d'-d-\epsilon<w_*/M<d'-d+1\le d'-2.              \tag{9}
$$
It could not have attained $d'M$ earlier by retention. Use [FastChains](../comparison/FastChains.md) with $B=M$, $S=Q$, order $h-1$. Its high lists start from polynomial entries, but its argument for a long word still holds from **$0.30M$**. The only change is the first cell cap for $g+1$, established in NextFastTable, Section 3. All high cuts from index two project to the same list, and the signed partial function on this list remains valid. It is independent of $d,q,L$.

Let $Z_{h-1}(K)$ be the list size minus the size of the $K$th image of this function. Its upper mean is at most $u$. Take
$$
             K=\lfloor0.505 b\rfloor\quad\text{for (3)},\qquad
             K=\lfloor0.46 b\rfloor\quad\text{for (4)} .
$$
These choices fit the length bound of FastChains. In (3) we have $d'-d\ge0.82b-6$, and in (4) we have $d'-d\ge0.78b-5$. Thus $d'-d-\epsilon>K+4+0.30b$ in both, from $b=1024$ onwards. A path giving (9) requires a terminating component costing at least $K$ in $Z_{h-1}(K)$, by (1)–(3) of FastChains.

For (3), $K>u$. At a positive lower density of heights the loss is smaller than $K$. At all such large heights every path enters word one in the small range. Its coefficient there is $g+1$, so agreement follows by NextFastTable before the target $kM$ can be attained. This proves the inner assertion.

For (4), suppose that for the phase $\pi$ every $d$ has a failing choice of $L$ and input. Use one witness for each $d$. In its terminating chain let $l$ be the last high index before the first low cut and write $t=d'-l$. For all witnesses
$$
                       1\le t\le0.415b .                            \tag{10}
$$
For $t\ge5$, apply the low bound at $l+1$ in FastChains. Its continuing alternative would give $(d'-1)M+O_b(h)$, excluded by (9), so $w_*\le(l+3+0.30 b)M$. Thus $t<d+\epsilon+3+0.30b\le0.415 b$. Smaller $t$ already satisfies (10).

For the same terminal record and the same $t$, the endpoint $w_*-(l-1)M$ is **identical**, even though both $q$ and $l$ may differ. Indeed starting at cut $l$, the position above $(l-1)M$ is fixed by the record. A hit uses the bounded signed continuation to that cut. Through the remaining duration $tQ$ the position stays above $(l-1)M$ by retention. Removing this position prefix and $lQ$ on the translated time gives the same trajectory at $g$, since $w<d'M$ on this portion. In units of $M$ this endpoint belongs to
$$
                         (t-d+1-\epsilon,t-d+2).
$$
Hence there are at most $1+\lceil\epsilon\rceil$ possible integers $d$ for a fixed $t$ there.

The terminal tag, measured from the **final** phase of all seven words, is
$$
               \sigma^{-7M+(q-1+l)Q}\pi=\sigma^{-6M-tQ}\pi.
$$
This uses the advancement of the clock even at resets. Thus equal records require $t$ equal modulo $u$. By (10) there are at most $\lceil0.415 b/u\rceil$ such choices. Each terminating component has only one terminal record, so at this height
$$
 Z_{h-1}(K)\ \ge\
      \frac{K(\lfloor0.11 b\rfloor-2)}
       {(1+\lceil\epsilon\rceil)\lceil0.415b/u\rceil} .
$$
Now $u\lceil0.415b/u\rceil\le0.83b$, by separating the case $u>0.415 b$. Taking the upper mean shows that the exceptional upper density is at most
$$
      \frac{0.83b(1+\lceil0.13\log b\rceil)}
                    {(0.46b-1)(0.11b-3)}<0.035 .                   \tag{11}
$$
For $1024\le b<2048$ the numerator factor in parentheses is two. Above that range use $2+0.13\log b$ and monotonicity of $(2+0.13\log b)/b$. This proves the outer assertion. $\square$

The [checks](verify_wrap_windows.py) include the constants, the exact phase formula even across different first coefficients, the terminal charging bound and the two positive reset charts.
