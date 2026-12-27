# The exponential width of recoverable negative inputs

Let $D=b-1$, $s=s_b$, $F(x)=x+s(x)$ and $L=\log b$. Use a nonzero stable doubling cycle modulo $D$. Write $\Xi$ for its [speed threshold](SpeedFront.md), normalized by $b$, and take an integer $A$ with
$$
                   \alpha=A/b-\Xi,\qquad \sigma\le\alpha\le1-\sigma    \tag{1}
$$
for some fixed $\sigma>0$. For $B=b^N$, $R=B/b$ use the signed comparison
$$
 y'=y+S_N(y)+A-s(t),\qquad S_N(y)=s(y\bmod B)+\lfloor y/B\rfloor ,
     \qquad 0\le t<R .                                               \tag{2}
$$
Start at clock zero with $y(0)+A-1$ on the specified cycle. Stop on reaching $B$ or at clock $R$. Only inputs in $[-B,B)$ will be needed. Record the lead and overshoot at a hit, or the deficit $B-1-y(R)$ at a miss. The deadline tag is the initial phase doubled $R$ times.

Let $\Delta_b$ be the supremum of the fractions $0<\delta\le1/2$ such that for all sufficiently large $N$ the inputs $|y(0)|\le\delta B$ stay in the chart up to stopping and have bounded records, with bounds independent of $N$. The coefficient and cycle can vary with the base. Then
$$
           \boxed{\qquad \frac{1}{b}\log\Delta_b=\log\alpha+o(1).
                    \qquad}                                         \tag{3}
$$
The same conclusion holds using only $-\delta B\le y(0)\le0$. This is an assertion about a comparison, with height going to infinity **first** at each base.

Here are the two more precise statements. Put
$$
     N=n+m,\qquad E=b^n,\qquad Q=E/b,\qquad \theta=mL/b.
$$
Here $m$ is a digit count, independent of $n$. Take $\theta$ in a fixed compact subinterval of $(0,\infty)$ and $\eta>0$ fixed. Use sufficiently large $b$, then sufficiently large $n$ at the given base.

* **Persistence.** Suppose $e^{-\theta}\ge\alpha+\eta$. From $y(0)=-E+o(E)$ there is no hit by $R$, and
$$
                 \sup_{1\le j\le b^m}
       \left|\frac{y(jQ)}{E}-(j-1)\right|=o(1).                      \tag{4}
$$
  More generally $y(0)=-uE$ with $0<u\le 3/2$ and $\alpha+\eta\le u e^{-\theta}\le1-\eta$ works as well. In (4) vanishing errors mean that the limsup in $n$ tends to zero with $b$.
* **Recovery.** Suppose $e^{-\theta}\le\alpha-\eta$. Every start with $|y(0)|\le E/b^6$ has bounded records and the same conclusions by coefficient range as [SignedFront](SignedFront.md). In the setting $A=b+c$ of [ShorterShifts](ShorterShifts.md), the record is an early hit with a unique pair per deadline tag.

Taking $m$ immediately below $(-\log\alpha-\xi)b/L$ or immediately above $(-\log\alpha+\xi)b/L$ proves (3) for arbitrarily small fixed $\xi>0$. Indeed the margins can be chosen in terms of $\sigma,\xi$. In (4) one can take $-E+O(b)$ in any prescribed phase. Thus the upper constraint on $\Delta_b$ is $(1+o_n(1))b^{-m}$, while recovery gives a lower bound $b^{-m-6}$ with the other choice of $m$.

## 1. Passage through an integer multiple of a power

We give the version of [HigherSpeed](HigherSpeed.md) used here. Write $V=b^p$, $H=V/b$, take $1\le k\le b^3$ and start at clock $i_0\in\{0,1,2\}$ with $0\le x_*< kV$. Suppose $aL/b^2\to c$ with $0<c<\infty$. For
$$
                         x'=F(x)+a-s(i)
$$
the first time $T$ of reaching $kV$ satisfies
$$
                   T=(k-x_*/V)e^{-c}H+o(kH).                       \tag{5}
$$
There is no preceding negative output. The upper estimate on time holds for the lower rule. The lower estimate on time holds for a nonnegative upper portion, also if the start is delayed to any clock. In that case one can bound the *duration* below by the same expression up to the error if the clocks are at most $2kH$. These estimates are uniform for $c$ in compact positive intervals by subsequences.

For the lower rule use [SpeedB, part 1](SpeedB.md) with target $b^4V$ to ensure nonnegativity up to the required hit on this time range. Divide time into intervals of length $H/b$ starting at $i_0$. At the beginning of an interval let $x$ be the position and $q=\lfloor x/H\rfloor$. Take a fixed integer $M>2e^c+4$. Until the first hit of $(q+M)H$ or $kV$, the excess above $qH$ follows the lower rule of HigherSpeed, (5), at spatial scale $H$ with coefficient at least $a-M-6b$. Indeed throughout this part
$$
                s(x)\ge s(x\bmod H)\ge S_{p-1}(x-qH)-M
$$
for the varying input $x$, and the digit sum of the initial clock is at most $6b$ by $k\le b^3$. Thus a complete interval with no such hit gives net gain at least $(e^c-o(1))H$ by that weight bound, letting its auxiliary tolerance tend to zero. For this use the weight density tends to one on any fixed bounded interval, and the coefficient change costs $o(1)$ in the exponent.

If the temporary target $Y=(q+M)H<kV$ is attained it is retained within $o_p(H)$ until the interval ends or the original target is hit. At any fall below $Y$ the deficit $r=Y-1-x$ enters at most at $D(p+4)+O_b(1)$. While $0\le r<H$,
$$
                    r'\le F(r)+5D-a-s(b^4V-1-i).
$$
This follows by complementing below $Y$ in the last $p-1$ digits. The [reverse bound](AnyStride.md) gives $r=O_b(p)$ and validates the formula. This alternative therefore gives the required gain as well. Adding complete intervals proves the upper estimate in (5), allowing one interval for rounding.

For the upper rule use intervals of the same length starting at multiples of $H/b$, including partial ends. In each take the next spatial pivot $Y$, a multiple of $H/b$, at or above its initial position. This costs at most $H/b$. Above the pivot the excess has upper coefficient $a+6b$ by subadditivity since $s(Y)\le6b$ and the clock prefix can be removed. Use the last nonnegative portion up to the peak. Its entry is zero or $O_b(p)$. Thus [UpperBoost, (2)](UpperBoost.md) at spatial scale $V$ with time depth two gives total increase at most $(e^c+o(1))H$ on each interval. The number of intervals is bounded at fixed base. The two partial ends cost $O(H/b)$ in time. This proves (5).

## 2. Persistence from one clock interval to the next

It suffices to prove the second version with $\alpha+\eta\le u e^{-\theta}\le1-\eta$, since we may decrease the margin for the first. All assertions can be proved along subsequences on which $\theta$ converges, using (5) with $c=\lim\theta$.

First consider $0\le t\le Q$. Until reaching zero, add $2E$ to the position. This gives the ordinary rule at coefficient $A+Dm-2$ since
$$
                    s(2E-1-w)=1+Dn-s(w),\qquad 0\le w<2E.
$$
By (5) the first nonnegative time is
$$
                            (ue^{-\theta}+o(1))Q .                  \tag{6}
$$
Thus the crossing occurs within the interval and after $(\alpha+\eta/2)Q$.

We record the effect of any such late crossing of $jE$ in $[jQ,(j+1)Q]$, $0\le j<b^m$. Write $i=t-jQ$. On a nonnegative excess $w=y-jE<E$ the exact coefficient is $A$ with clock $i$. Remove $JQ/b$ from this clock where $J=\lfloor(\alpha+\eta/2)b\rfloor$. This costs exactly $J$ in the coefficient because the remaining leading digit adds without carry up to $Q-1$. The phase is preserved since $Q/b\equiv1\bmod D$. Thus
$$
                    (A-J)/b\le\Xi-\eta/3 .
$$
Each new excess starts at $O_b(N)$, including that from the first crossing. By [SpeedFront, end of Section 5](SpeedFront.md) applied to any fixed positive fraction of $E$, **every** such excess remains $o(E)$ to the deadline. This justifies the restriction $w<E$ by first crossing. After any fall the deficit $r=jE-1-y$ enters at most at $D(n-1)+O_b(1)$. On continued deficits below $E$,
$$
     r'=F(r)+1-A-D(1+v_j)-s(Q-1-i),\qquad
         v_j=\begin{cases}\nu_b(j),&j>0,\\ m,&j=0.\end{cases}        \tag{7}
$$
Here $\nu_b(j)$ is the number of trailing zeros in base $b$. The [reverse estimate](AnyStride.md) bounds the deficit by $Dn+o_n(n)$, with the base fixed. This establishes both signs of the estimate at $Q$, and the same conclusion at every later cut whenever there is such a crossing.

Suppose next that $1\le j<b^m$. At clock $jQ$, let $w=y-(j-1)E$ and assume
$$
                         -2Dn\le w\le\xi E                           \tag{8}
$$
where $\xi>0$ is sufficiently small in terms of $\eta$. Until the first hit of $jE$ the local rule on $[-E,E)$ is
$$
 \begin{split}
        w'&=w+S_n(w)+a_j-s(i)+D v_{j-1}\mathbf{1}_{w<0},\\
                    a_j&=A-1+D\nu_b(j),\qquad i=t-jQ .
 \end{split}                                                        \tag{9}
$$
The coefficient change uses $s(j-1)-s(j)=-1+D\nu_b(j)$. At coefficient $A-1$ the phase of $w-i+(A-1)-1$ agrees with the original phase. Hence [SignedFront, Section 2](SignedFront.md) gives the aligned lower estimate with all extra multiples of $D$ in (9) retained as nonnegative boosts. In particular the path cannot exit below $-E$ and, if it misses $jE$, the deficit is bounded at the given base. Only the lower proof there is used, which allows arbitrary nonnegative boosts preserving the phase.

For a hit in (9) the last nonnegative portion of $w$ starts at most at $\xi E+O_b(N)$ and has coefficient at most $A+Dm$. The lower bound on time in (5), with target $E$, puts this hit no earlier than
$$
                ((1-\xi)e^{-\theta}-o(1))Q\ge(\alpha+\eta/2)Q
$$
in local clocks. Therefore the late crossing estimate applies. Both alternatives give (8) for the next interval, with the upper fraction replaced by an error tending to zero independently of the input in (8). In particular there is no sum of errors over $b^m$ intervals. At fixed base the finitely many choices of $j$ cause no uniformity problem in $n$. This proves (4), and the bound on post-crossing excesses excludes an earlier hit of $B$.

## 3. A list of shifts with a controlled ratio and digit cost

Assume now $e^{-\theta}\le\alpha-\eta$. Choose $\alpha_0$ halfway between $e^{-\theta}$ and $\alpha$ and put $K=\lfloor b\alpha_0\rfloor$. We will use decreasing positive shifts $U=kV$ where $V=b^p$, $1\le k\le b^2$, $s(k)\le K$. Start at
$$
                          U_0=E/b^6=R/b^{m+5}.
$$
For every power $W=U_0,U_0/b,\ldots$ take the shifts
$$
                 U=(t+z/b)W,\qquad
             1\le t\le K,\quad 0\le z\le K-t,\qquad V=W/b .          \tag{10}
$$
Use integer $t,z$, in decreasing order of $U$, omitting all terms larger than $U_0$. End at the last shift in the group for which $V$ is the least power at least $C_b N$, with $C_b$ sufficiently large at fixed base. This gives a last shift $O_b(N)$. Consecutive terms satisfy
$$
               U'\ge (K/b)U\ge(e^{-\theta}+\eta/3)U .               \tag{11}
$$
Within one digit $t$ the ratio is at least $1-1/b$. From $t$ to $t-1+(K-t+1)/b$ for $t\ge2$ the inequality amounts to $(t-1)(b-1-K)\ge0$. Between groups the ratio is $K/b$.

Index the shifts starting at zero. At each shift other than the last put
$$
                       I_j=b^m\sum_{i=0}^j V_i .
$$
At $I=I_j$ with $V=V_j=b^p$ we have $l=\nu_b(I)-p\ge m$ and the spacing to the next change, when present, exceeds $U'+2$. There are at most $b^2$ terms per group, so all changes and their waits finish before $R/2$ by $2b^{m+2}U_0=2R/b^3$ and $U'\le U_0$.

## 4. Recovery at a change of shift

At shifted clock $t-U$ the lower comparison has coefficient $A-s(U)$ by subadditivity, and the same phase since $U\equiv s(U)\bmod D$. By (1) and (10) its normalized margin above $\Xi$ is at least $\eta/2$. Use the aligned lower comparison of SignedFront, Section 2, beginning at a matched pivot $bI_*$ and shifted clock $I_*+i$, $0\le i\le2$, with nonnegative excess. Here $I_*$ is zero or the preceding change time. Until the next change or the hit, we obtain
$$
                           y(t)\ge b(t-U)-C'_b N .                 \tag{12}
$$
All pivot divisibilities needed in that argument hold since the least $V$ tends to infinity at fixed base. The finitely many shifted coefficients admit one common constant $C'_b$. The proof also excludes leaving the signed chart. We use (12) through $R$ if there is no further change.

To begin with $I_*=0$, add $U_0$ on the initial negative interval, giving ordinary coefficient $A+D(N-\log_b U_0)-1$. By SpeedB a nonnegative position is reached by $U_0/b+1$. A fresh fall below zero before $U_0$ has deficit at most $D\log_b U_0+O_b(1)$, and the reversed comparison with clock $U_0-1-t$ has coefficient $1-A-D(N-\log_b U_0)$. Thus AnyStride keeps the deficit below $D\log_b U_0+o_N(N)$ and at clock $U_0$ or within two steps the state is nonnegative. This also works from an initially nonnegative input.

At $I$ assume a final hit is still pending. Use
$$
                        Y=bI-(bk+1)V .
$$
By (12), $y(I)\ge Y$ for $C_b>C'_b$. To reach $bI$ the required distance from $Y$ is now only $(bk+1)V$. The extra $V$ buys the error in (12) at relative cost at most $1/b$. For $0\le w<(bk+1)V$ and $0\le i<U'$,
$$
            s(Y+w)\ge s(I)+D(l-2)-1+s(w)-3D,\qquad
            s(I+i)=s(I)+s(i).                                      \tag{13}
$$
Indeed $bk+1\le b^3$ by (10). The common prefix at spacing $b^3V$ is the one immediately below $bI$, of weight $s(I)-1+D(l-2)$. The last $p$ digits of $w$ are unchanged, and the other three cost at most $3D$. Thus until $bI$ the excess above $Y$ obeys the ordinary lower comparison with coefficient at least
$$
                              A+D(m-5)-1 .
$$
In units of $b^2/L$ this is $\theta+o(1)$. Apply (5) on the local clock beginning at $I$, stopping at $bI$. Unless already there, attainment takes at most
$$
                  (e^{-\theta}+o(1))(k+1/b)V \le U'
$$
clocks by (11), with no preceding negative excess. Uniformity over the changes uses $\min p\to\infty$ at fixed base.

Wait through $I+U'$. A fresh fall below $bI$ by this time comes from an excess of size $O_b(N)$, so its digits add to those of $bI$ without a carry. Its deficit $r=bI-1-y$ enters at most at $D(p+2)+O_b(1)$ since $i=t-I<U'\le b^2V$. On the negative side use
$$
 \begin{split}
                r'&=F(r)+1-A-D(\nu_b(I)+1)+s(i)\\
                  &=F(r)+1-A-D(l-1)-s(b^2V-1-i).
 \end{split}                                                       \tag{14}
$$
The second line permits **both** digits of the new shift in (10). The coefficient is bounded above at fixed base, so AnyStride gives $r\le Dp+o_p(p)$ and justifies the complementary formula below the pivot. At $i=U',U'+1$ the first line reduces any remaining deficit by at least $D(\nu_b(I)+1)-O_b(1+\log p)$ per step. Thus we can restart (12) with the new shift at $I+U'+i$ for some $0\le i\le2$. An earlier hit of the final target always ends the argument.

## 5. Last clocks

The last shift is $O_b(N)$, so (12) gives $y(t)\ge bt-O_b(N)$ on the last half until a hit. The upper allowance in SignedFront, Section 1, holds since $b^{-m-6}$ is less than its fixed multiple of $b^{-3}$. From this point the end of Section 3 there applies verbatim. At the penultimate interior cut $I=(b-2)R/b$ a deficit below $bI$ recovers in bounded time. A final **fixed** shift then gives a bounded deficit at $I'=(b-1)R/b$ if $bI'$ was never reached, and recovery by local clock six otherwise. The unshifted lower comparison on the last cell gives bounded misses. The upper calculation bounds every lead and overshoot. The same last-cell arguments give the three conclusions of SignedFront in their respective coefficient ranges. At $A=b+c$ in the range of ShorterShifts, apply instead the last paragraph of [FiniteClasses, Section 1](../rivers/FiniteClasses.md) to get the unique early record. This proves recovery and (3). $\square$

## 6. What happens at the end of the displaced interval?

Take the setting of FiniteClasses, (2), at $A=b+c$, $a_0\le c\le C-2$. Write $z=y-B$ initially, and use the original signed rule for $z$ of order $N+1$ with coefficient $c+2$. Suppose the normalized cycle measure has $\int\|x\|\,d\mu_b(x)$ bounded away from zero, where $\|x\|$ is distance to an integer. Then
$$
                \alpha=1-\beta+o(1),\qquad \beta=\Xi+\Lambda
$$
by [PassageExponent](PassageExponent.md) and [RaisedCoefficient](../rivers/RaisedCoefficient.md). Thus (1) holds with a fixed $\sigma$, since $\beta$ is bounded away from zero and at most $2/3$.

In the persistence range of Section 2 the first hit of zero by $z$ occurs at
$$
                         R+(e^{-\theta}+o(1))Q ,                    \tag{15}
$$
and $|z(R+Q)|=O_b(N)$. Indeed through $R$ the translation to $y$ is exact, and $z(R)=-E+o(E)$. Starting at $R$, translate by $2E$ on the still negative portion, removing the clock prefix $R$. This gives the same coefficient $c+1+D(m+1)-2=A+Dm-2$ as at (6), so (5) proves (15). In particular the first hit is separated from both ends of this clock interval by a fixed fraction of $Q$.

On every subsequent nonnegative portion through $R+Q$ remove $R+JQ/b$ from time with $J=\lfloor be^{-\theta}/2\rfloor$. The ordinary coefficient $c+1-J$ is below $a_0$ by $C-a_0=o(b)$. The ordered subcritical upper bound used in [FirstUnitCoefficient, Section 1](FirstUnitCoefficient.md) gives a peak of $O_b(N)$ from each fresh crossing of height $O_b(N)$. For a fall to the negative side, complement the clock below $Q$ after removing $R$. The deficit enters at $Dn+O_b(1)$ or less and has reversed coefficient $1-(c+1)-D(m+2)$. AnyStride gives $O_b(N)$ as well.

There are two consequences for counting.

* For fixed $m$ and a given phase, all the indicated starts have **the same** trajectory by $5Q$. In fact (7) and its upper counterpart give $-5Dn/4\le y(Q)\le\omega E/16$ since $\omega$ is bounded below by [SpeedEnvelope, Section 2](SpeedEnvelope.md). Apply [OneGapSynchronization](OneGapSynchronization.md).
* At fixed large $N$ and fixed phase one can obtain at least
$$
                  \big(-\log(1-\beta)-o(1)\big)\,\frac bL
$$
  distinct values of $z(R)$ from $z(0)=-B-E+O(b)$ as $m$ varies. Indeed use any fixed inner interval $\xi\le mL/b\le-\log(1-\beta)-\xi$ and then let $\xi\downarrow0$. The bands $z(R)=-E+o(E)$ are disjoint for different $m$. Thus a uniform count using only this cut and arbitrary displaced inputs cannot drop the order $b/L$ per phase.

The last statement is not a lower bound for the number of physical classes or for the number of displaced inputs actually arising from a preceding transfer. At $R+Q$ removal of the clock prefix costs two, leaving the first coefficient $c$ in the critical case. Later trajectories can still merge.

The [integer checks](verify_lag_threshold.py) include the translated negative inputs, the local phases, both signs of the persistence rule and the two-digit changes of shift. They do not supply the asymptotic cutoffs.
