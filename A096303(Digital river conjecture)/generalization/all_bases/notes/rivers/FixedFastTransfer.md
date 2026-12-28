# Reversing a fast failure at a fixed base

**Status.** Hand proof conditional on two comparison coefficients and an interval of residues. This version of [ReverseFastTransfer](ReverseFastTransfer.md) has an explicit base range. It needs neither an asymptotic distribution of the label nor any graph of the leads in the physical terminal table. [FixedBaseWindows](FixedBaseWindows.md) extends the results below from 1024 down to 128 and [FourUnitSurvival](../comparison/FourUnitSurvival.md) permits $g-c\ge4$ in place of the first inequality of (1).

Let $b\ge1024$, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$. On a nonzero stable cycle with doubling $\sigma$ take a minimal rotation orbit $\mathcal P$ of size $u$. Use the first speed-$b$ coefficient $g$ of [FastLines](../comparison/FastLines.md) and the exact finite-peak threshold $c$ of [ExactFloor](../comparison/ExactFloor.md). Assume
$$
   g\ge\lceil b/3\rceil,\qquad g-c\le0.60b,\qquad
       \exists f\in\sigma^{-1}\mathcal P:\quad
                            g+1\le f<(D+g-1)/2 .                    \tag{1}
$$

**Theorem.** For the ordinary rule
$$
                 x(t+1)=F(x(t))+g-s(t),\qquad
                    x(t)-t+g-1\equiv 2^t p\bmod D,
                    \quad p\in\mathcal P ,                         \tag{2}
$$
every sufficiently large input at clock zero or one is successful. That is, the trajectory remains nonnegative and $x(t)/t\to b$.

If the list at $g$ has no hit, [FastDelay, Section 5](../comparison/FastDelay.md) suffices at every tag. Assume henceforth that it has a hit. We will use [NextFastTable](../comparison/NextFastTable.md) and [WrapWindows](WrapWindows.md). The first inequality in (1) supplies positivity from clocks zero through two by [ThirdPassage](../comparison/ThirdPassage.md), taking targets arbitrarily large. It is enough instead to know positivity of all sufficiently large clock-one launches at this coefficient. Other positive portions used below are protected by retention from a positive fraction of the current spatial power.

## 1. Choosing two orders

Here and below quantities denoted by $O_b$ may depend on the fixed comparison data. Fix a tag $\pi\in\mathcal P$. For every sufficiently large real $V$ there is a height $h$ with
$$
            h=o(V),\qquad \log_b V=o(h),\qquad M=b^h,\quad Q=M/b,
                                                                    \tag{3}
$$
and the following two properties.

* The outer assertion (4)–(5) of WrapWindows holds at $h$ for a fixed choice of $d$ and the phase $\pi$.
* Put $r=h-1$. For the signed rule of order $r$ over a clock of length $Q/b$, at coefficient $A=g+d+1-2D$, all trajectories of the same normalized parameter in $\mathcal P$ agree at the deadline if on the last $r^2$ inputs they satisfy
$$
                 -Dr-o_b(r)\le z\le O_b(r).                        \tag{4}
$$
Here $o_b(r)/r\to0$ at the fixed base, uniformly in the family being considered. The digit of a negative input is $Dr-1-s(-1-z)$, and nonnegative inputs use $s(z)$.

Indeed take an inner good height $h'$ from WrapWindows in
$$
            \sqrt{\log_b V}\le h'\le\tfrac12\log_b V .
$$
Such a choice exists by positive lower density, since the lower endpoint is negligible compared to the upper one. Put $M'=b^{h'}$, $k'=b-d'$. For each $3\le d'\le\lfloor0.18 b\rfloor$ take all integers $h$ for which
$$
          L'=Dh'+k'+k'M'-D(h-1),\quad
          0.003M'\le L'\le\min(0.29,0.35-d'/b)M'.                  \tag{5}
$$
These disjoint intervals lie in $[0.80M',M']$ for all large $h'$. They provide more than $0.04M'$ integers. In fact the integral of $\min(0.29,0.35-x)-0.003$ from zero to $0.18$ is $0.04446$, and the lower Riemann sum after omitting the first two terms loses at most $4\cdot0.29/b$. Each width in (5) is multiplied by $M'/D$ on passing to the height variable, with rounding cost $O_b(1)$. Fewer than $0.035 M'$ heights in $[1,M']$ are outer exceptions for $\pi$ at large $h'$. Thus one can meet both requirements and (3). This comparison uses one common denominator $M'$ for the two counts. It is not an independence argument.

To prove the signed assertion for every height in (5), set $Y'=k'M'$ and choose a fixed integer $v$ with
$$
                s(v)=g+7+k'-A-D=6+k'-d+D,\qquad v\bmod b=6 .
$$
For instance use ones in higher digits in addition to the units digit. On the seven words with clock prefixes $U=b^{r-1-h'}-1-v+j$, $0\le j\le6$, of length $M'$, the quantity
$$
                      Dr-Dh'-k'+A-s(U)=g+7-j
$$
by complementation and the units digit. These words lie in the last $r^2$ inputs. With $w=Y'+z$ we get precisely (2) of WrapWindows with parameters $k',L'$ and word index $7-j$. On $w<Y'$ this follows from $s(Y'-1-w)=k'-1+Dh'-s(w)$ when $w\ge0$. On $w\ge Y'$ use the ordinary digit of $w-Y'$. The new phase expression equals the old one, and the clock prefix preserves $\mathcal P$.

For the initial height in the first of these words, (4) gives $w\ge L'-Dh'-k'-o_b(r)>L'/2$. Also $z\le2Dh'$ there. To check the latter bound use the preceding $r$ inputs. Their clock costs are $Dr-O_b(h')$ since their distances from the deadline are $O_b(M')$. A nonnegative input of size $O_b(r)$ loses at least $Dr-O_b(h')$ in one step, so an initial nonnegative string ends in bounded time. A crossing from below has size $O_b(h')$ and falls again in one step. On the last fixed number of inputs before the indicated word the cost is $Dr-O_b(1)$ by complementation at its aligned boundary. Thus a fresh nonnegative value at the boundary is even $O_b(1)$. This verifies the full initial range. Agreement from the inner assertion now persists through the end of the signed rule.

## 2. The outer program

With $h,d$ fixed as in Section 1 set
$$
 \begin{gathered}
    H=Dh,\qquad k=b-d,\qquad
    0\le X\le Q/(4b),\qquad X\equiv1-2k\bmod D,\\
    L=Q-X,\qquad n=(H+k+kM-L)/D,\qquad
                         P=b^n,\quad T=P/b .
 \end{gathered}                                                      \tag{6}
$$
Thus $n$ is integral and $n\asymp_b M$. Take the parameter $p=\sigma^{-T}\pi$ and consider **every** launch $y$ at this parameter at $g$ in the interval
$$
                         3T\le y(t_0)\le4T,\qquad t_0=1,2.          \tag{7}
$$
We claim that all such launches satisfy
$$
            y(T+1)=P+X+C_\pi,\qquad |C_\pi|=O_b(h),                 \tag{8}
$$
where the integer $C_\pi$ is independent of $X$ in (6).

The first attainment of $P$ is later than $0.95 T$. At the weak weight $r_0$ in WrapWindows the available mass is at most $(0.95b+1)/L_{r_0}$ and the required mass at least $1-4/L_{r_0}$, strictly larger. It occurs by $(b-1)T/b+1$ by removing $T$ in position and using NextFastTable, Section 1, at $g+1$ for the target $(b-1)T$. The nonnegative excess before this hit is protected by retention. For clarity, use complementation below $P$ with the clock reversed below $T$ at fixed coefficient $-D-g$ as in [AnyStride](../comparison/AnyStride.md). Its increase is $o_b(P)$, less than the available $2T$ at large $n$.

From the hit to time $T$ write $z=y-P$. Every positive portion has peak $O_b(n)$ by removing $P$ in position and $\lfloor0.95b\rfloor T/b$ in time, giving a coefficient at most $g+1-\lfloor0.95b\rfloor<c$. Use the last fresh crossing and ExactFloor until any proposed attainment of $2P$. Negative magnitudes are at most $Dn+o_b(n)$ by the same reverse bound from any fresh fall. In particular this chart is ordinary in $y$ and lasts through the last $n^2$ clocks.

On the last seven words of length $M$ put $w=kM+z$. With local clock $i$ and time prefix $U=b^{n-1-h}-1-j$ in the word with $j$ further words to come,
$$
               Dn-H-k+g+1-s(U)=g+d+j .
$$
Thus $w$ obeys (2) of WrapWindows with parameter $L$ and index $d+j$. This follows by the same two digit identities as in Section 1. The initial value lies in $[L/2,kM+2H]$, using $L\asymp_b M$ and the preceding $n$ clocks exactly as in the verification of (4). The final tag is $\pi$. Apply the outer assertion there, for all values of $X$ simultaneously.

## 3. The position after the last reset

After the late hit in (5) of WrapWindows the state is $Q-X+O_b(h)$. Every positive excess over $Q$ through the end of this word is $O_b(h)$ by the late bound there, now with pivot exactly $Q$. We show that $Q$ is attained after this reset before the last $Q/b$ clocks.

Use the later of clock $(b-1)Q$ and the state just after the reset. The latter clock is at most $(b-1)Q+2$. If the target has not yet been reached, the state is at least $Q-Q/(4b)-o_b(Q)$ by retention from the reset. Remove $Q-Q/b$ in space and $(b-1)Q$ in time. The coefficient is $g+d$ since the two removed prefixes both cost $D$. The target $Q/b$ is reached by local clock $Q/b^2+1$ by NextFastTable, Section 1. The entry is from clock zero, one or two. It remains positive until this hit by retention. Any later deficit below $Q$ starts at $Dh+O_b(1)$ or less and stays at most $Dh+o_b(h)$ by complementing below $Q$ in position and $M$ in time, with reverse coefficient $D-g-d$.

In the final $Q/b$ clocks remove $Q$ in space and $M-Q/b$ in time. The coefficient is $g+d+1-2D$, and the position has signed order $h-1$. The preceding bounds verify (4). With final tag $\pi$ the normalized parameter here is fixed, since these clock translations all preserve the orbit. Hence by Section 1 the value
$$
                    W=w(M)=Q+O_b(h)
$$
is **identical** throughout (6) and (7). It lies strictly between zero and $kM$. At clock $T$, $y=P-kM+W$, with $s(kM-1-W)=k-1+H-s(W)$. Consequently
$$
          y(T+1)-P=F(W)-L+g=X+C_\pi,\qquad
                           C_\pi=F(W)-Q+g .
$$
This proves (8), including the bound on $C_\pi$ since $s(W)=O_b(h)$. The phase relation is
$$
                          X+C_\pi+g-2\equiv2\pi\bmod D.             \tag{9}
$$

## 4. From one failure to a whole interval

Suppose an arbitrarily large clock-one input $v$ at phase parameter $\pi$ is unsuccessful. Take $V=v$ in (3). Compute $C_\pi$ using any permitted $X$ in (6), then set $X=v-C_\pi$. This belongs to the permitted progression by (9) and to the required interval by $h=o(v)$ and $v=o(Q)$. Let $x$ denote the unsuccessful launch. It is nonnegative throughout and has no stabilized record at $T,P$, for such a record would imply success by [SupportedRecords](../comparison/SupportedRecords.md). The starting height is below $(n-1)^{12}$. Thus $x(i)<P$ through $T$ and $x(T)<P-1-(n-1)^5$.

Every trajectory in (7) at the selected parameter is now unsuccessful. In fact (8) gives
$$
                      y(T+i)=P+x(i),\qquad 1\le i\le T .
$$
Both prefixes add on all required inputs. There was no earlier hit of $2P$. At $2T$ there is a gap larger than $(n-1)^5$ below $2P$, so any first nonnegative excess above that level through $bT$ is delayed by $\gg_b n^4$, with entry $O_b(n)$. The same is true on fresh portions. Removing $2P,2T$ gives coefficient $g$, so the delayed estimate of FastDelay prevents a hit of $bP$ and leaves position at most $2P+0.30 bP$ at $bT$ if present. This contradicts the uniform high estimate for a successful launch there.

Finally use the rotations of [ReverseFastTransfer, Section 4](ReverseFastTransfer.md) with (7) in place of its earlier interval. We spell out the endpoints. One unsuccessful input gives an entire failing interval of the form (7) at arbitrarily large orders $m$ for some parameter $p_0$. Apply the same construction with $V=b^m$ and $\pi=p_0$. Every admissible $X$ between $3.25 b^{m-1}$ and $3.75 b^{m-1}$ has $X+C_\pi$ inside the previous failing interval with the correct clock-one phase. All these $X$ fit (6) and give consecutive new orders $n$ in an interval of length tending to infinity. At each new order the failing parameter is $\sigma^{-b^{n-1}}p_0$.

Choose $n$ with $b^{n-1}\equiv1\bmod u$ when $u>1$. These choices recur on a fixed progression, and all large $b^{n-1}$ are divisible by the part of the period supported on primes of $b$. Thus we can iterate a single rotation of order $u$ and test every tag. For $u=1$ no rotation control is needed.

There is a tag with a miss or a positive lead by NextFastTable. A miss guarantees every sufficiently large clock-one input is successful. For a positive lead use the explicit construction of ReverseFastTransfer, Section 1. In its notation choose $X'=DN$ near $3.5 b^{m-1}$, prescribing a sufficiently long fixed string of maximal low digits on the first deficit. This costs $O_b(1)$ in $X'$ and gives the ordinary input $X'+O_b(\log X')$ at clock two. The signed permutation at order $N$ supplies its next record. It is ordinary through this record by positivity, or by the protection through $K_b N$ clocks and the late exclusion of FastDelay thereafter as in [FastTransfer, Section 1](FastTransfer.md). Hence this input is successful and belongs to (7) at order $m$. This contradicts the failing intervals, proving the clock-one assertion. Large clock-zero inputs feed large clock-one inputs of the same parameter. $\square$

## 5. A consequence for the physical label

Use [BothSpeeds](BothSpeeds.md) with all its numerical and common early hypotheses. Suppose $C-\min_i c_i\le1$. On every orbit $i$ with $C>c_i$, require (1) on the **preceding** orbit $i-1$, or any other proof that no sufficiently large fast launch there fails. Then the entire physical label coalesces at every drift. Indeed there is no earlier residual event, and the second row of (6) there is impossible already in column zero. This conclusion has **no condition on the spacing or order of the leads**.

In particular use the coefficient range (7) of [DenseEntry](DenseEntry.md), the common early condition at $C=c+1$, and (1) here on the preceding orbits that are needed. Its available rectangle parameters meet the hypotheses of BothSpeeds. This is a sufficient criterion. Neither the required common early condition nor the coefficient and phase tests have been established here for all labels.

The [checks](verify_wrap_windows.py) include the width calculation, the two signed charts, the integer congruences and the final clock-one translation.
