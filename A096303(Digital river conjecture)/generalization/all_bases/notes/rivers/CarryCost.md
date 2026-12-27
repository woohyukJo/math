# A longer interval from one carry count

Fix the data of [ThickBridges](ThickBridges.md), in particular $b\ge4$. We prove the following strengthening of (1) there. For every fixed $\xi>0$ there are intervals $[H,H+T)$ with $H\to\infty$ on which the same finite list merges at every height and
$$
   \boxed{\qquad T\ \ge\
                  \exp\!\big((\log\log H)^{1/2-\xi}\big) .\qquad}    \tag{1}
$$
In fact we obtain $\log T\gg_b\sqrt{\log\log H}/(\log\log\log H)^{45}$, allowing dependence on the fixed list and external drift. The local loss argument in Section 3 of ThickBridges is unchanged with these larger $T$.

As before let $D=b-1$, $m$ its odd part, $s=s_b$, $F(x)=x+s(x)$. In a decreasing recursion of length $N=b^p$ we use the freely specified translations of [RepeatedTranslations](RepeatedTranslations.md) only on a short final part. One additional digit construction reduces all initial inputs of size $O_b(N)$ to a small enough range to enter that part. During the reduction the residual may be negative. Both the positive and negative updates are realized by **the same** physical carry.

## 1. A cost paid by many successive indices

Let $3\le J<N$, write $q_j=\lfloor j/J\rfloor$ and define
$$
                   g(j)=s(q_j)+s(j-1-q_j)-s(j-1),
                             \qquad 1\le j\le N .                   \tag{2}
$$
It is a nonnegative multiple of $D$ and vanishes for $j<J$. It is at most $2Dp$. We will use
$$
       \sum_{j=J}^{J+Y-1}g(j)
            \ \ge\ c_bY\big(1+\log_b(1+Y/J)\big)-O_b(1)             \tag{3}
$$
for all $1\le Y\le N-J+1$ and all sufficiently large $J$, with $c_b>0$ fixed.

For $Y\le J$ we have $q_j=1$ throughout, and $g(j)=D\nu_b(j-1)$ where $\nu_b$ counts the trailing zeros in radix $b$. This gives the required lower bound. For $Y\ge J$ the first $J$ terms suffice if $Y/J$ is bounded. For larger $Y/J$, put $r=\lfloor Y/J\rfloor$. The terms $s(q_j)$ contribute at least $J\sum_{i=1}^r s(i)\gg_b Y\log_b(1+Y/J)$ by taking the entire largest power interval inside $[0,r]$. The indices $j-1-q_j$ take every integer between their endpoints. Thus the other two sums lose at most
$$
                    O_b\big((1+Y/J)\log_b(J+Y)\big)
$$
by discarding the missing terms at the upper end. This is negligible uniformly for $Y/J\ge2$ as $J\to\infty$, proving (3).

Here is a single multiplier for (2). Set $l=3p+8$, $B=b^l$ and let $a$ be the least integer greater than $B/J$ with $a\equiv1\bmod b^{p+2}$. Then
$$
                        g(j)=s(ja(B-1))-Dl .                        \tag{4}
$$
Indeed $ja/B$ exceeds $j/J$ by at most $Nb^{p+2}/B<1/J$, so its integer part is $q_j$ and its fractional part is nonzero. For $ja=q_jB+w$, $0<w<B$, we have
$$
 s(ja(B-1))-Dl=s(ja-1-q_j)+s(q_j)-s(ja-1).
$$
This follows from $(ja-1-q_j)B+(B-w)$ by complementation. The last $p+2$ digits of $ja-1$ represent $j-1$, so the subtraction of $q_j$ stays inside that field, giving (4). In particular $g(bj)=g(j)$ wherever both terms occur. This extends the threshold calculation of [SingleDrift, Section 4](SingleDrift.md) to the entire range of indices.

## 2. A short list with a controlled extension

Keep the final drift, last segment and notation of RepeatedTranslations fixed. Take $p$ large and put
$$
 \begin{split}
 a_*&=\lceil\log_b(p+2)\rceil,\qquad
 u=\lceil\log_b(p\,a_*^{48})\rceil,\qquad M=b^u,\\
                      A_*&=u^{44},\qquad L=40pA_* .
 \end{split}                                                       \tag{5}
$$
In particular $u\asymp_b\log p$, $M\asymp_b p(\log p)^{48}$ and $L=o(M)$. Use the translations $T_i$ through $M$ of that note. For $i\le M$ with $b\nmid i$ write $c_i$ for the integer column coefficient of its Section 4. We have
$$
                \sum |c_i|\ll_b M u^{41},\qquad
                \sum |c_i|/i\ll_b u^{42}.                            \tag{6}
$$
Indeed the first estimate was proved there, and in the second the sum of $|T_i|/i$ costs $O_b(u^{41})$ as there, followed by the harmonic sum over the quotients in the inversion formula.

For $j^\circ=j/b^{\nu_b(j)}$ define the nonnegative function
$$
          f(j)=D\sum_{\substack{i\le M,\ b\nmid i\\
                         j^\circ=iw,\ (w,b)=1}}|c_i| .
$$
An index in this sum divides $j$, so $\sum_{j\le x} f(j)\ll_b x u^{42}$ for all $x\ge1$. There is a $j_0$ with
$$
          M/2\le j_0\le3M/4,\qquad j_0\equiv2\bmod b,\qquad
          \sum_{j=j_0+1}^{j_0+Y} f(j)\le u^{43}Y
                                   \quad (1\le Y\le N-j_0).        \tag{7}
$$
For $Y\ge M$ this follows for every such $j_0$ from the prefix bound. For shorter intervals, list the left endpoints violating the estimate in increasing order. Choose the first witnessing interval of inputs, discard the left endpoints whose first input lies in that interval, and repeat. The chosen intervals are disjoint, and their total length bounds the number of discarded candidates. This costs $O_b(M/u)$ by the sum through $2M$. It leaves a candidate in the indicated progression.

Put $J=j_0+1$ in (2). We retain all $T_i$ below $j_0$ and replace $T_{j_0}$ by the multiple of $D$ nearest to
$$
                           B_u+\delta M/8 ,                         \tag{8}
$$
where $B_u=b^{u+40t_u+40p_0}$ and $\delta=10^{-7}$ are from RepeatedTranslations. This is a free index, and the index $j_0-1$ begins a group of its middle list. Indeed neither neighbor of $j_0$ is a multiple of $b$. For the new columns, retain the old coefficients for $i<j_0$, add the change of translation divided by $D$ to $c_{j_0}$, and drop all later columns. Write $E_j$ for the resulting translation at every $1\le j\le N$, given by the same sum as $f(j)$ with the new **signed** coefficients. The change at $j_0$ is $O_b(Mu^{40})$, and it reappears only at multiples of $j_0$. Consequently (7) gives
$$
                      \sum_{j=J}^{J+Y-1}|E_j|\le2u^{43}Y            \tag{9}
$$
for all $Y$ in range once $p$ is large. This estimate concerns suffixes in the decreasing order of the computation. It is not a uniform pointwise estimate.

## 3. The signed recursion

Set
$$
                            T'_j=E_j-A_*g(j).
$$
For $N\ge j\ge J$ use
$$
 r_{j-1}=
 \begin{cases}
       F(r_j)+T'_j,&r_j\ge0,\\
       r_j-1-s(-1-r_j)+D(L+\nu_b(j))+T'_j,&r_j<0 .
 \end{cases}                                                       \tag{10}
$$
Allow fixed bounded nonnegative additions on a fixed number of first steps. From $0\le r_N\le C_b N$ for any fixed $C_b$, we claim
$$
                            |r_{j_0}|=O_b(pA_*)=o(M).               \tag{11}
$$

Initially work up to a first failure of $|r_j|\le Np^2 A_*$. All digit costs in (10) are then at most $2Dp$. The sum of absolute changes through any part is $O_b(NpA_*)$ by (9), using the bound on the entire interval. This excludes failure and justifies that digit bound.

If $r_{j_0}<0$, take the last crossing below zero and the remaining negative inputs. On the crossing the loss is at most $2DpA_*+|E_j|$. Each negative input then gains at least $DL/2-|E_j|$ by (5) and (10). Summing (9) on this suffix gives the lower bound in (11).

For a nonnegative endpoint take the suffix from the last negative input, including that input, or the entire list if every input was nonnegative. Denote its length by $Y$. On a suffix beginning with a negative input the first output is at most $O_b(pA_*)+|E_j|$. The subsequent positive heights are at most
$$
                 O_b(pA_*+Y(p+u^{43}))
$$
by (9), ignoring the subtracted costs. Thus their digit sums are $O_b(\log_b(p+2)+\log_b(Y+2))$. This also bounds every digit sum in the all-nonnegative case since then $Y=N-J+1$. Using (3) and (9), and including the cost of the first input in the suffix, gives
$$
 \begin{split}
 r_{j_0}\le {}& O_b(pA_*)+ C_bN\,\mathbf1_{\rm all\ nonnegative}\\
    &+Y\left[2u^{43}+O_b(\log_b(p+2)+\log_b(Y+2))
                    -c_b A_*\big(1+\log_b(1+Y/J)\big)\right].
 \end{split}                                                       \tag{12}
$$
The bracket is at most $-c_b A_*/2$ for large $p$. Indeed $\log_b J=O_b(u)$ and $\log_b(Y+2)\le O_b(u)+\log_b(1+Y/J)$. This also pays the term proportional to $N$ in the second case. We have proved (11).

Use (10) once more at $j_0$, where $g=0$, with the translation in (8). Either sign gives
$$
                    r_{j_0-1}=B_u+\delta M/8+o(M) .
$$
From here on use the ordinary positive rule of RepeatedTranslations. The proof of Sections 2–3 there works from this interior start. In fact the middle list remaining before the last adjustment still has length at least $M/4-O(1)$ because $b\ge4$. The estimate (14) there applies on this whole suffix or after the last group starting below $B_u$. It absorbs the initial displacement at most $\delta M/4$ and gives the required entry to stage $u-1$. In particular all later inputs are nonnegative. At index zero the output and its phase assignment are exactly (4) of that note. The signed step in (10) also sends $r_j$ to $2r_j$ modulo $D$, before any bounded addition, since $D\mid T'_j$.

## 4. The digit length and the actual orbit

For every retained column in (6) use [MultipleSums, (1)](MultipleSums.md) with cutoff **$N$**, including the change at $j_0$. Implement signed differences by complementary slots as in RepeatedTranslations. The number of pairs needed is $O_b(Mu^{41})$, each costing $O_b(p)$ digits. Add $A_*$ complementary slots for (4). Explicitly for $V=a(b^l-1)$ take $b^c> N V b^{p+1}+N$, $c=O_b(p)$, and use
$$
          \widehat V=b^c-1-Vb^{p+1},\qquad
          s(j\widehat V)=Dc-s(jV)=D(c-l)-g(j).
$$
The digit sum identity follows by separating the high part $j-1$ and complementing $jVb^{p+1}+j-1$ below $b^c$. Padding for all products through $N$ still costs $O_b(p)$ per slot. Use such a slot at the units end, so the resulting multiplier $Z$ is prime to $b$. We obtain
$$
        T'_j=s(jZ)-v,\qquad D\mid Z,v,\qquad
        \log_b Z+v=O_b(p M u^{41})
                        =O_b(p^2(\log p)^{89}).                    \tag{13}
$$
Indeed each baseline is divisible by $D$, and the congruence for $Z$ follows from $j=1$.

Now use [ThickBridges, Sections 1–2](ThickBridges.md) with $W=b^L Z$, $\Lambda=(W+v-d+1)/D$, $X=U b^\Lambda$ and the same fixed drifts. Increase $p_0$ once at the outset if necessary for those drifts. The inner coordinate is $X-1-y=jW+r_j$. Throughout, $|r_j|<b^L$ by Section 3 and the polynomial bound on the remaining inputs at scale $M$. For $r_j<0$ we have
$$
            s(jW+r_j)=s(jZ)-1+D\nu_b(j)+DL-s(-1-r_j)
$$
because $Z$ is prime to $b$. This gives precisely (10) after substituting in the physical update. Since $1\le j\le N$ the inner coordinate is still in $[0,b^\Lambda)$ at every input. The last crossing and the corrected residues are unchanged.

Choose $R$ within $D$ of $3DN$ with $R\equiv1-d_0\bmod D$. Take
$$
                   H=(X-NW-R)/D,\qquad T=N .
$$
For $h=H+i$, $0\le i<T$, the initial residual $R-Di+A+F(w)+s(\tau)$ is nonnegative and at most $4DN$ for all sufficiently large $p$. The first bounded additions are exactly those in ThickBridges. Thus the required list merges at every height of this interval, and $H\to\infty$. By (13),
$$
                       \log_b\log_b H\ll_b p^2(\log p)^{89}.
$$
This gives the asserted lower bound on $\log T$ by inversion, proving (1). $\square$

In particular, on any label satisfying (5) of ThickBridges a counterexample would require
$$
                B_1(n)+B_2(n)\ \ge\
                 \exp\!\big((\log\log n)^{1/2-\xi}\big)
$$
at arbitrarily large $n$, for every fixed $0<\xi<1/2$. Use (6) there with the present interval length, decreasing $\xi$ first to absorb constants. The theorem establishes the presence of the necessary merging placements. It does not prove an upper bound on those two counts at the required orders.

The [integer checks](verify_carry_cost.py) include all signs, the selected suffixes, the extension of the column coefficients and the exact digit realization of the cost.
