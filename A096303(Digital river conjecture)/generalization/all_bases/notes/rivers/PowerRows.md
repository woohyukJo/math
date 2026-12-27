# A power saving in the uncovered fraction of a row

Let $D=b-1=2^\alpha m$ with $m$ odd. Fix
$$
                   0<\gamma<\min(\delta,1/4)
$$
and take a sufficiently large base. Use any nonzero doubling cycle $\mathcal R$ modulo $m$ of length $\ell\ge b^{1/2+\delta}$. Put
$$
 L=\log b,\quad u=b^{-\gamma},\quad
 P=b^h,\quad Q=P/b,\quad R=Q/b,\quad H=Dh .
$$
The height will be sufficiently large at the given base. Use $s=s_b$ and the single ordinary drift $T_d(x)=x+s(x)+d$.

**Theorem.** Let $A$ be any integer with
$$
        u\le c=A/b-1/2\le\sqrt u/L,\qquad d=P-H-A .
$$
Set $n=\lfloor(c-u/4)b\rfloor$ and $N=(n+3)(Q+1)$. For some $\epsilon_b>0$ consider all pairs $(i,x)$ of nonnegative integers with
$$
           i\le\epsilon_b P,\qquad
           -(1-u)P\le x-iP\le\epsilon_b P,\qquad
                                  x+d\bmod m\in\mathcal R .           \tag{1}
$$
For every two such pairs, simultaneously,
$$
 \boxed{\quad T_d^{\,N-i}(x)=T_d^{\,N-i'}(x')
        \quad\Longleftrightarrow\quad
               2^{-i}(x+d)\equiv2^{-i'}(x'+d)\pmod m .\quad}         \tag{2}
$$
In particular for $\ell\ge b^{3/4}$ one may leave a fraction $b^{-1/4+\eta}$ uncovered for any fixed $0<\eta<1/4$. The admissible coefficients include $\asymp b^{7/8+\eta/2}/L$ distinct drift residues. The constant $\epsilon_b$ can be taken simultaneously for this finite collection of cycles and coefficients. It can be much smaller than $u$.

[SuccessiveRows](SuccessiveRows.md) allows more residues with a different width. Here the new case is an entrance very close to the left boundary of a row, possibly much closer than $cP$. By [PulseProfile](PulseProfile.md) an entrance on that side can retain much of its initial offset over many consecutive clock periods. We continue until the coefficient has decreased enough for the remaining depth to contract. Throughout, every period uses exactly one additional ordinary step.

## 1. An upper estimate for a slightly reduced coefficient

Use the stable lift of the negative label modulo $D$. For its normalized measure let $U$ be the supremum of the mean of a translated fractional part, as in [GroupSpeed](../comparison/GroupSpeed.md). We have
$$
                     U=1/2+o(u) .                                 \tag{3}
$$
Indeed fix $0<\xi<\min(\delta-\gamma,1/4-\gamma)$. The full-period estimate of [RotationMargins, Section 2](../comparison/RotationMargins.md) gives error $O_\xi(b^{1/2+\xi}/\ell)$ from the complete residue grid, whose denominator is at least $\ell$. This also holds for interval indicators. On strings of $\lfloor b/2\rfloor$ consecutive phases the error in the count relative to the cycle mean is $O_\xi(b^{1/2+\xi})$. Hence every coefficient
$$
                       1/2+u/5\le a/b\le1/2+c                      \tag{4}
$$
satisfies (3) of [LinearRows](LinearRows.md). For the frequency requirement use the interval $[1/2,1/2+u/10)$.

Here are two upper estimates. On an ordered nonnegative portion with the stated stable cycle at coefficient $a'$, the phase of the height $v$ on the local clock $t$ is $v-t+a'-1\bmod D$. Let $S$ be a sufficiently high power of $b$, $B=\lceil\sqrt b\rceil$ and $|a'|\le 2b$.

* On $[0,BS]$ from a polynomial in $\log_b S$ at any clock, the peak in units of $bS$ is at most
$$
              B\left(e^{U+a'/b-1}+o(u)\right) .                    \tag{5}
$$
* If $U+a'/b\le2-c$, then on $[0,S]$ from height at most $\theta bS$ at any clock, with $\theta=c/10$, the peak is at most $(1+\theta)bS$.

For (5) sum the weight bound of GroupSpeed, Sections 1–4, over at most $B$ periods. A complete spatial interval of length $bS$ at index $j\le20B$ has weight at least $e^{-j/b}(1-O(b^{-1/4}))$ times that of a full clock period, by the erased-row calculation of [SpeedBRecords, Section 1](../comparison/SpeedBRecords.md). The cost of the incomplete interval divided by $B$ is $O(1/B)$ and the group error is $O_\xi(b^{-1/4+\xi})$. Both are $o(u)$, as is $B/b$. This also excludes reaching the end of the first $20B$ intervals. Throughout this note in estimates in $b$ the vanishing errors as $h\to\infty$ are absorbed at each fixed base.

For the second estimate use the cap proof of SpeedBRecords with a finer initial estimate. By [TightSpeed, (1)](../comparison/TightSpeed.md) with $k=3$, on first hitting $bS$ the normalized clock is at least $1-\theta-O(L/b)$. The argument below includes later returns to this level. Starting at the first hit, divide the remaining clock into groups of $B$ intervals of length $S/b$, beginning at the last such grid point before the hit, allowing a partial last group. Stop at any proposed first violation. On an increase of the running maximum use the next multiple of $S$ as spatial pivot and subtract the time prefix at the group start in units of $S/b$. The spatial prefix has digit sum at most $2+b\theta$ since the maximum is already at least $bS$. The time prefix is at least $b(1-\theta)-O(L)$. Therefore the new coefficient $a''$ satisfies
$$
                 U+a''/b\le1-c+2\theta+O(L/b)\le1-c/2 .
$$
In all uses here $|a''|\le2b$ or a lower coefficient has the invariant bound of [SpeedB, Section 1](../comparison/SpeedB.md). The time prefix adds exactly and spatial subadditivity gives the upper inequality. This keeps the ordered phase because digit sums are congruent to their arguments modulo $D$. Apply (5) on the last nonnegative portion above the pivot reaching the new maximum, with $S/b$ in place of $S$. A fresh crossing is $O_b(\log_b S)$. Thus a group adds at most $(1+B(1-c/3))S$, including the cost of reaching the pivot. In units of $bS$ the total above one is at most
$$
                \theta(1-c/3)+O(L/b+B/b+1/B)<\theta ,
$$
since $c^2\ge u^2\gg b^{-1/2}$. The initial overshoot is negligible. This proves the cap. The small difference between a full group and a partial one at the start or end is included in $O(B/b)$.

## 2. One hold and a bound after it

Use the physical position $(pQ+t+1)P-1-v$, $0\le t<Q$. On this block of clocks the coefficient is $a=A-p$. The tentative depth updates are
$$
  v'=\begin{cases}
       v+s(v)+a-s(t),&0\le v<P,\\
       v+H+a-s(t+1)-s(-1-v),&-P\le v<0 .
      \end{cases}                                                   \tag{6}
$$
If $v'\ge P$, hold the clock and set the new depth to $v'-P$. Otherwise advance the clock by one. This is exactly one application of $T_d$. We have $p+1<b$ throughout, so (6) holds on the last input too. The phase $v-t+a-1$ is the negative of the shifted physical phase modulo $D$. It doubles at each step, including a hold.

Start as in [WideLinearRows, Section 1](WideLinearRows.md), at $t=i-1$ if $i\ge1$, and take the separate first step there when $i=0$. Allow $\alpha$ initial steps for stabilization. Choose $\epsilon_b$ small enough for the lower hit assertion of that section, simultaneously for (4), and below $u/10$. Its proof permits the whole upper range $v<P$, as it uses only the small allowance on the negative side and on the initial clock for this direction. No hold occurs during the initial steps for large $h$, since $v\le(1-u)P+O_b(h)$. The first hold is guaranteed within this cell and the same assertion applies on every later cell entered at clock zero with negative part $O_b(h)$ and positive part below $P$. A fresh negative portion has magnitude $O_b(h)$ by the reverse bound of WideLinearRows, Section 2. The reset after a hold is also $O_b(h)$.

For each cell put $\lambda=1-\max(v_{\rm in},0)/P$, where the first entry is read just after stabilization. Write $\lambda'$ for this parameter at the next cell. We will have $\lambda\ge u/2$. If the hold takes place on the input at clock $t_*$, (1) of TightSpeed at $k=4$ on the final nonnegative portion gives
$$
       t_*/Q\ \ge\ \lambda(1-C_0 L/b)-b^{-3}                       \tag{7}
$$
for an absolute $C_0$. The tentative hit is on the following clock. Its difference of one and any $O_b(h)$ fresh height are absorbed by $b^{-3}$.

We claim that there is no second hold and
$$
               \lambda'\ge\lambda(1-C_0 L/b)-6c/b .                 \tag{8}
$$
The point is to pay less than a full interval of length $R$ when rounding $t_*$. Put
$$
 T=Q/b^2,\quad W=P/b^2,\quad q=\lfloor t_*/R\rfloor,\quad
 w_0=\lfloor t_*/T\rfloor-bq,\quad
 w=\begin{cases}w_0&w_0\ge3cb,\\0&w_0<3cb,\end{cases}
 \qquad J=bq+w .
$$
In particular $q\ge1$ by (7). For $J\le j<b^2$, use time interval $[jT,(j+1)T]$ and pivot $(j-J)W$ after the hold. The new coefficient on a nonnegative excess is
$$
                  a'=a+s(j-J)-s(j).
$$
The change is $-q-w$ or $-q-w+D$, with the second possibility only if $w>0$. Indeed a subtraction in two digits can borrow at most once. Consequently $|a'|\le2b$ and, by (3), $U+a'/b\le2-c$ for large bases. In the case with a borrow we used $w\ge3cb$.

The cap of Section 1 at clock length $T$ propagates an excess allowance $\theta W$ from one pivot to the next, starting with the reset at $t_*$ or any later crossing. A portion entering after a return from below fits the allowance since $h=o_h(W)$. Up to any first proposed second hold this bounds the peak by
$$
                       (b^2-J+\theta)W<P .
$$
This proves the claim of one hold. Since $J\ge t_*/T-1-3cb$, the same bound at the endpoint gives (8).

## 3. Contraction after the coefficient has fallen

Write $c_p=c-p/b$. Suppose $\lambda\ge c_p+u/8$. Then
$$
                  \lambda'\ge \lambda+(1-\lambda)u/20-o(u) .       \tag{9}
$$
In particular $\lambda$ increases by at least $u/60$ when below $1/2$, and $\lambda'\ge1/2$ whenever $\lambda\ge1/2$. The error in (9) is uniform and is not summed over the cells.

Indeed (7) gives $q/b\ge\lambda-O(L/b)$. Divide $[qR,Q]$ into groups of $B$ intervals of length $R$, with the last group possibly shorter, and consider only the part after the hold. At the group starting at $(q+i_0)R$ we may assume the running maximum of the post-reset depth is at most $i_0 Q$ for $i_0>0$. At $i_0=0$ take the reset as initial bound, of size $O_b(h)$. On any growth beyond the next multiple $rQ$ of $Q$, $r\le i_0+1$, use the spatial pivot $rQ$ and remove this time prefix. The coefficient becomes at most $a+r-q-i_0$ and satisfies
$$
                    U+(a+r-q-i_0)/b\le1-u/9
$$
by (3). If the pivot equals $P$ there is no such growth by Section 2. Otherwise the digit identity is exact on the inputs before the next hold, and the phase is preserved. The bound (5) with $S=R$ gives group increase at most
$$
              (1+B(1-u/12))Q\le B(1-u/20)Q .
$$
All new excesses start at $O_b(h)$. This proves the induction on complete groups, including the first since $Bu\to\infty$. Counting the last partial group in full gives terminal depth at most
$$
                   O_b(h)+(1-u/20)(b-q+B)Q .
$$
Now $B/b+L/b=o(u)$, proving (9). Its two consequences follow by using the increase at $\lambda=1/2$ and the monotonicity of the affine lower bound.

## 4. Reaching the common table

For $0\le p<n$ the hypothesis (4) holds. Before the first cell satisfying the hypothesis of (9) we have $\lambda\le c+u/8\le2c$. The loss in (8) is at most $O(cL/b)$ per cell. Thus the total loss over at most $n$ such cells is
$$
                           O(c^2 L)=o(u).
$$
Since the initial $\lambda$ is at least $u-o_h(1)$ this verifies $\lambda\ge u/2$ by induction. The process reaches the hypothesis of (9) no later than $p=n-\lceil100/u\rceil$. In fact at that point $c_p\le u/4+O(1/(bu))=u/4+o(u)$, and $n\gg 1/u$. Once attained, the hypothesis persists by (9) and the decrease in $c_p$. Thus the depth at clock $nQ$ lies between $-O_b(h)$ and $P/2$.

Finally translate by $nQP$. The local drift becomes $d+n=P-H-(A-n)$, and the position is $P-1-v$ in row one. This and all $O_b(h)$ deviations fit the window of WideLinearRows, since (3) holds and its excluded fraction at this coefficient tends to zero. The coefficients $A-n,A-n-1,A-n-2$ satisfy (4) for large bases. The remaining iterates stay in $[0,4QP)$ in local coordinates by the step bound $P+O_b(h)$, so the prefix $n$ adds exactly throughout. The first $n$ cells have used $n(Q+1)+1-i$ steps, including the convention for row zero. WideLinearRows takes $3(Q+1)-1$ more. At the translation the local phase equals the physical phase, since $QP\equiv1\bmod D$. The same final row-one correction applies to every path. This proves (2) in both directions. $\square$

The [finite checks](verify_power_rows.py) test the two-digit subtraction, the phase of each shifted comparison, the physical hold rule, and the count at the final translation. These examples do not check the asymptotic margins. Condition (2) identifies one group per corrected phase in the covered intervals. It does not force one group per label or cover every possible entrance.
