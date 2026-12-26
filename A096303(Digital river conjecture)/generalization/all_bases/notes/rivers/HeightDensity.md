# Density of usable heights from the phases at the last high cuts

Fix a nonzero physical label and use the notation of [RecordRuns](RecordRuns.md) and [RankIntervals](RankIntervals.md). Its length is $\ell=gu$, where $g$ is supported on the prime factors of $b$ and $(u,b)=1$. Write $a_0$ for the full stable upper threshold and $C$ for the raised coefficient. Use the minimal rotation orbits $\mathcal P_r$ and their first exact unit speeds $c_r$ from [FirstUnitCoefficient](../comparison/FirstUnitCoefficient.md). Write $v_r=C-c_r$ and $\Delta=C-a_0$.

We use one extra hypothesis on these coefficients:
$$
                                  0\le v_r\le1\quad\text{for every }r. \tag{1}
$$
Put $L=\log b$ and $R=\lfloor(L/\log L)^{1/3}\rfloor$.

**Theorem.** Suppose $b$ is sufficiently large and (1) holds. Under any of the following conditions the upper natural density of heights that are not good in the sense of RankIntervals is $O(1/R)$, with an absolute constant.
$$
 \ell\le b/R,\qquad
 g\ge R,\qquad
 u>1\ \text{ and }\ \operatorname{ord}_u(b)\ge u^{3/5}. \tag{2}
$$
In particular there is positive lower density of good heights. The spacing test of RankIntervals then suffices for coalescence at every drift. No spacing assumption is needed for the density estimate itself.

For all long cycles $\ell\ge b^{3/4}$ there is a more general estimate in Section 4 that uses just a finite congruence test on powers of $b$. The estimate concerns the limit in the height for a fixed base. Neither (1) nor the third alternative in (2) is assumed to hold universally.

## 1. First repetitions restrict the next starting depth

Put $n=h-1$, $P=b^h$, $Q=b^n$. If the height is not good, there is a witness in the definition of RankIntervals. Its cut is $Y=b^k$ at some positive drift $a$ with $a+Dk=P+Dh-C$, where $D=b-1$. The final blocks of width $P^2$ have precisely the drifts of RecordRuns and the original starts are below $2P$. All entries are stable after the initial $\alpha$ actual steps. Thus this witness fails the two entrance ranges at every preceding block under consideration there. Indeed any acceptable entrance would give one of the required early points before $Y$. This argument for the points does not use the choice of drift after $Y$.

In particular, in every block $j=3,\ldots,R+3$ the witness has just one repetition at
$$
                                jQ<i_j<(j+1)Q , \tag{3}
$$
by RecordRuns, (7), and (1). The orbit used there has $v_r=1$. A larger fixed power of $L$ in place of $R$ is also allowed in this paragraph, since the number of blocks $J_b-\Delta-3$ dominates every such power.

Take $\ell\ge b^{3/4}$. For $4\le j\le R+3$ let $w_j$ be the depth at clock $P$ in block $j$. It is also the initial depth in block $j-1$, since the first offset there is $P-1-w_j$. We claim that for
$$
                  \beta=1/2-C/b,\qquad \varepsilon=100\log L/L
$$
one has
$$
                        |w_j/P-\beta|\le2\varepsilon . \tag{4}
$$
Here $3/10\le\beta\le7/10$ eventually. To see the upper bound use the exclusion of the left entrance in RecordRuns, (5), with $M=b+C+2-\lceil b/2\rceil-8$. It gives $w_j<P-MQ\le(\beta+8/b)P$.

For the lower bound use the actual path in the **following** block. Its first repetition is before $jQ$, at coefficient $a'=C+j-1$. The comparison is nonnegative up to that repetition: a fresh entry after a change of sign would have height $O_b(h)$, making the early repetition impossible by PhaseBridgeSubdivisions as used in RecordRuns. If $w_j/P\le\beta-2\varepsilon$, apply [SpeedEnvelope, (9)](../comparison/SpeedEnvelope.md) with $\theta=\beta-2\varepsilon$. In fact $U=1/2+O(b^{-1/5})$ by GroupSpeed, so
$$
               D_* =1-U-a'/b-\theta\ge\varepsilon .
$$
The multiplier excluded in that theorem is larger than $R+3$, since $\lambda_0\ge L/2$ eventually. This contradicts (3), proving (4).

## 2. A long chain for every low-cut phase

Subtract $jQ$ from time in block $j$, after its repetition, and use the final nonnegative portion. Its coefficient is $C=c_r+1$. These are the paths of [IntermediateCounts](../comparison/IntermediateCounts.md) with $B=Q$ and horizon $dQ=(b-j)Q$. Formula (4) puts the endpoint strictly in its intermediate interval. An earlier hit of $dQ$ is impossible by the decreasing-clock bound from complementation below $P$, since this would require a subsequent loss of order $P$.

Let $a_j$ be the first low cut from index two in this comparison. The proof of IntermediateCounts, (7), works for this $d$, since $d\ge b-R-3>2J_b$. By the small alternative of (4) there,
$$
        w_j/Q\le a_j+1+3\Delta+o_h(1).
$$
The shifted alternative is too high. In the other direction the high cut at $a_j-1$ gives a state at least $(a_j-2)Q$, and the subsequent decrease is $o_h(Q)$ at fixed $b$. Hence, with $W=400b\log L/L$,
$$
              |a_j-\beta b|\le W,\qquad a_j>b/4 . \tag{5}
$$
We used $\Delta\le2b\eta_b+1=o(b\log L/L)$ from RaisedCoefficient. All estimates are uniform in the finitely many blocks at this base.

On each orbit with $v_r=1$ consider the partial function $G_{n,r}$ of [LargeDeficits](../comparison/LargeDeficits.md). The high cuts from index two through $a_j-1$ are a chain in this function ending at a record with no high successor. Its last record has a definite tag $\zeta_j$ in $\mathcal P_r$. Two different such tags belong to disjoint components of the partial functions. Indeed, following the unique forward images reaches a fixed final record in any component that terminates. In particular two terminating chains with distinct terminal tags cannot share any vertex.

Put
$$
  D_{n,r}(i)=|\operatorname{im}G_{n,r}^i|,\qquad
  Z_n=\sum_{r:v_r=1}\big(D_{n,r}(1)-D_{n,r}(b-2)\big).
$$
In any such component take a longest chain to its missing image. Its length is at least $a_j-2$. By LargeDeficits, Section 4, this component contributes at least $b/5$ to $Z_n$ for all sufficiently large $b$. The calculation localizes to a component because backward chains from a vertex stay in that component. On the other hand (1) of that note telescopes to give
$$
           \limsup_{H\to\infty}\frac1H\sum_{n=1}^H Z_n\le 3\ell . \tag{6}
$$
This counts the number of different final tags, independently of the size of a record list at the initial scale.

## 3. Congruence for equal final tags

Let $p_j$ be the normalized phase in block $j$ after its repetition, **before** translating time by $jQ$. With $\sigma$ denoting doubling on the whole stable cycle, we have
$$
              p_{j-1}=\sigma^{P+1}p_j,\qquad
              \zeta_j=\sigma^{(j+a_j-1)Q}p_j . \tag{7}
$$
The first formula is RecordRuns, (6). The second uses the tag at the deadline of the last high cut, whether the cut itself gives a hit or a miss.

If $j>j'$ give the same $\zeta$, write $t=j-j'$. Then
$$
                  (a_j-a_{j'})Q\equiv t(1+DQ)\pmod\ell .
$$
Since $g\mid Q$ and $(u,Q)=1$, necessarily
$$
                g\mid t,\qquad
                a_j-a_{j'}\equiv t(D+b^{-n})\pmod u .
                \tag{8}
$$
The second condition is empty if $u=1$. Thus a repetition of a terminal tag requires a residue with representative of absolute value at most $2W$.

## 4. Density estimate

For $\ell\ge b^{3/4}$ let $\mathcal E$ be the periodic set of $n$ for which there is some $1\le t<R$, $g\mid t$, with
$$
                        \|t(D+b^{-n})\|_u\le2W ,
$$
where $\|x\|_u$ is distance to the nearest multiple of $u$ and the condition modulo one is always true. Outside this set all $R$ terminal tags of a failed height are distinct by (5) and (8). Thus (6) gives the following alternatives for the upper density $\bar d$ of failed heights:
$$
                  \bar d\le
               \min\left(\frac{15\ell}{b},\
                      \operatorname{dens}(\mathcal E)+\frac{15\ell}{Rb}\right). \tag{9}
$$
The first bound uses only one block. The second applies also when no $t$ is available, in which case the periodic set is empty. The shift $h=n+1$ does not affect densities.

The first two alternatives of (2) now follow for long cycles. For shorter cycles use the first estimate of IntermediateCounts, (3), at $d=b-3$. Only the orbits of gap one need to be counted by RecordRuns. Summing gives $\bar d\ll\ell(\log b)^4/b=o(1/R)$ for $\ell<b^{3/4}$.

For the last case it remains to consider $g<R$, $\ell>b/R$, so $u>b/R^2$. The residues $b^{-n}$ over a period run through the subgroup generated by $b$ modulo $u$, of size $o=\operatorname{ord}_u(b)$. For any nonzero Fourier index $1\le z<u$ the absolute exponential sum on multiplying this subgroup by $t$ is at most $\sqrt{u\gcd(u,tz)}$. Indeed average the sum over multiplication by each subgroup element and use Cauchy–Schwarz, enlarging the outer squared sum to all residues modulo $u$. Orthogonality gives at most $o\gcd(u,tz)$ surviving ordered pairs. This is the complete-sum argument of [RotationMargins, Section 2](../comparison/RotationMargins.md), with multiplier $b$ in place of 2.

A residue interval modulo $u$ has normalized Fourier coefficients of size $O(1/\min(z,u-z))$ away from zero. Since $\gcd(u,tz)\le t\gcd(u,z)$, the divisor estimate there gives, for each allowed $t$, a proportion at most
$$
              (4W+1)/u+O(\sqrt t\,u^{1/2+1/20}/o)
$$
of the period satisfying the distance condition. If $o\ge u^{3/5}$ the union over at most $R/g$ values of $t$ gives
$$
             \operatorname{dens}(\mathcal E)
                  \ll RW/\ell + R^{3/2}u^{-1/20}+R/\ell
                  \ll 1/R .
$$
This proves (2). $\square$

A direct test of the finite period in (9) can replace the order hypothesis. The result gives a density of usable heights. It does not bound the pairwise differences of the leads at coefficient $C$, and it does not imply that a specific thin sequence of programmed heights is usable.

The [finite checks](verify_height_density.py) test the terminal tag relation, periodic count and the componentwise loss in the partial functions. They do not measure a limiting density from sampled heights.
