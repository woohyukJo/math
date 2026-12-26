# A second cell resolves the two speed-$b$ states

Use the nonzero cycle, $l,r,M$ of [TwoStates](../comparison/TwoStates.md) on the **negative stable lift** of a physical doubling label modulo the odd part $m$ of $D=b-1$. Write $s=s_b$, $F(x)=x+s(x)$, $T_d(x)=F(x)+d$. Put
$$
       P=b^{n+1},\qquad Q=P/b,\qquad R=Q/b,\qquad H=D(n+1),
                       \qquad d=P-H-A .
$$
Take $b$ sufficiently large and then $n$ sufficiently large at this base.

**Theorem.** If
$$
                           l+M+1\le A\le r-M , \tag{1}
$$
there is $\epsilon_b>0$ such that on the specified label, for $x\ge0$,
$$
  0\le j\le\epsilon_b P,\qquad |x-jP|\le\epsilon_b P ,
$$
we have simultaneously, with $N=2(Q+1)$,
$$
 \boxed{\quad
 T_d^{\,N-j}(x)=T_d^{\,N-j'}(x')
   \quad\Longleftrightarrow\quad
           2^{-j}(x+d)\equiv2^{-j'}(x'+d)\pmod m .
 \quad} \tag{2}
$$
There is no restriction on the period or the residue of $n$. In particular the two paths in [TwoStates, Section 5](../comparison/TwoStates.md) that have separation $D$ throughout the first cell meet by the end of the second cell when (1) holds. The coefficient interval can be empty.

There is a wider version. Use the parameters of [SuccessiveRows](SuccessiveRows.md),
$$
   L=\log b,\qquad \eta=400\omega\log L/L,\qquad
        p_*=\lceil L\rceil+7,\qquad \omega=1-U-a_0/b .
$$
If $l+M+p_*\le A\le r-M$, then (2) holds with $N=p_*(Q+1)$ on
$$
     0\le j\le\epsilon_b P,\qquad
                 -(2-U-A/b-\eta)P\le x-jP\le\epsilon_b P . \tag{3}
$$
The width is positive and less than $P$. Indeed $A/b\le3/4$, $U\le1$, and $U\ge1-l/D$ by approaching the translate $1-l/D$ from below. At that translate the mass strictly above $l/D$ is the mean phase fraction by doubling invariance, so it cancels that mean in the fractional-part average. Finally $A/b>l/D$.

## 1. A signed launch

As in [LinearRows, Sections 2–3](LinearRows.md) use the position $(i+1)P-1-y$ at clock $i$. Assign $i=j-1$ when $j\ge1$, and for row zero take a separate first step to clock zero. In a cell of time length $Q$ beginning at clock $pQ$, put $t=i-pQ$ and $a=A-p$. Then on the inputs before clock $Q$ locally the tentative output is
$$
 Y=\begin{cases}
    F(y)+a-s(t),&0\le y<P,\\
    y+H+a-s(t+1)-s(-1-y),&-P\le y<0 .
    \end{cases} \tag{4}
$$
The second identity includes $t=Q-1$ since $s(pQ+Q)=p+1$ for $p+1<b$. On $Y\ge P$ repeat the clock and use $Y-P$ as depth. On other outputs advance the clock. The phase $y-i+A-1$ is the negative of the physical phase modulo $D$, and advances with every actual step. In local coordinates use $y-t+a-1$ instead.

We record the entry bounds for all $l+M\le a\le r-M$. For a sufficiently small $\gamma_b>0$, start with
$$
                0\le t_0\le\gamma_b Q,\qquad
                     -\gamma_b P\le y(t_0)<P .
$$
Assume the phase is stable and stop at a tentative hit of $P$. If there is no hit by clock $Q$, the depth is at least $P-O_b(1)$ there. With the added condition $y(t_0)\le\gamma_b P$, the terminal data are exactly among (4) of TwoStates for the deadline tag.

Here are the changes to the signed launch proof of LinearRows. Keep the initial shift $U_0$ and the smaller power $V$ of Section 2 there, decreasing $\gamma_b$ as necessary. The negative-side estimate and recovery from $-V$ are unchanged because the coefficient there is $a+D(n+1-\log_b V)-1$, which exceeds $b/2+10$. This gives the launch at $U_0$ or one of the next two clocks. For each shift $W$ of [BoostedShift, (4)](../comparison/BoostedShift.md) the nonnegative lower comparison at local time $t-W$ has coefficient $a-1$ with an extra nonnegative multiple of $D$ by subadditivity. Its normalized phase lies in the same cycle since $W\equiv1\bmod D$. Apply the barrier of TwoStates, Section 2, to $a-1$. A start up to two clocks behind the shifted line satisfies its count bound. As there, the bound during a recovery has error at most $O_b(n)$ until the target is attained. The changes of shift use the same large fixed boost order as in BoostedShift and leave a start at clock zero through two relative to the new shift at the attained pivot. We obtain $y(t)\ge bt-O_b(n)$ on the last half before the first hit, with nonnegative inputs.

At $I=(b-2)R$ the deficit below $bI$ is therefore at most $O_b(n)$. At $I+u$ for bounded $u$ it decreases by $Dn-O_b(1+\log n)$ until the first nonnegative excess. Use a fixed power shift larger than this bounded recovery time as in [FiniteClasses, Section 1](FiniteClasses.md). Any fresh fall at a bounded local time has bounded deficit, so there is a nonnegative excess at this shift or within two more clocks. The shifted barrier through $I'=(b-1)R$ gives a bounded deficit at $I'$ if $bI'$ has not been reached. In a repair the watched level is strictly below $bI'$ within bounded distance of it, and so has bounded order. If the level was reached and lost, complementation through $I'$ gives the $3Dn$ bound in TwoStates. For an earlier attainment more than one cell before $I'$, use $s(i)+s(I'-1-i)=s(I'-1)$ through that interval and the fact that any fall starts within $O_b(n)$ of the level. Thus by local clock six there is a nonnegative excess over $bI'$, unless $P$ has already been hit. In this last cell the unshifted barrier of TwoStates gives the claimed near arrival even for a large starting excess.

When also $y(t_0)\le\gamma_b P$, the upper projection of [FiniteSpeedB, Section 2](../comparison/FiniteSpeedB.md) as used in TwoStates applies to all nonnegative portions. A fresh crossing has height $O_b(n)$ and the initial fraction fits its allowance. The final target cannot have been hit before the last coarse cell, and the excess at $I'$ or at the recovery within six steps is $O_b(n)$. The unboosted ordinary comparison on this last cell therefore gives exactly the stated terminal alternatives by TwoStates. The translations preserve the deadline tag. This proves both launch assertions.

## 2. Counting the steps at a deadline

In the small-entry case a first hit has lead zero or one and bounded overshoot. Complete the updates until the physical clock has advanced to the end of the cell. If the lead is one or zero, the one repetition leaves depth $O_b(n)$ through this end. If there is a miss, at clock $Q$ the depth is $P-u$ with $u>0$ bounded. The ordinary step there has tentative depth
$$
                P-u+D(n+1)-s(u-1)+a-1 ,
$$
which exceeds $P$ for large $n$. Take this repetition at the boundary, with reset $O_b(n)$, and assign it to the cell just completed. Thus precisely **one extra ordinary step** is used per cell in all cases. The next cell begins at its clock zero with depth of magnitude $O_b(n)$.

For two starts with the same corrected phase in (2), the deadline tags of the first cell agree: they project to $-2^{Q+1-j}(x+d)$ modulo $m$. If needed take at most $\alpha$ preliminary steps for the phase to stabilize. The initial bounds, after reducing $\epsilon_b$, ensure that no repetition or skip occurs in these steps. Any common record from TwoStates gives a common position on completion of the cell by the preceding paragraph. The times to this completion are $Q+2-j$.

Suppose the two terminal choices were different. Then the first cell had the all-$01$ alternative. For the bits $\epsilon_i$ of that comparison **every** pair at a multiple of $b$ is $01$. At the next cell the new phase sequence starts at index $Q+1$ of the old one, since the physical clock advanced by $Q$ and there was one repetition. At any multiple $j b$ in that new sequence its preceding bit is the old bit at $Q+j b$, which is **one**. The all-$01$ alternative is now impossible. The small-entry assertion at $a=A-1$ gives just one record for the common tag.

For the final cell compare at its tentative deadline, so the clock there does not include a charge for a repetition in this last cell. A common hit gives equality at its recorded position and one continues for its lead many ordinary steps. A common miss already gives equality. The total comparison time is $2(Q+1)-j$, as in (2). Necessity follows from doubling modulo $m$. This proves (2).

## 3. The wider intervals

Use Sections 1–3 of SuccessiveRows with the present $A$ until reaching a small entry for the final two cells. We check both changes needed in that proof.

* For the upper timing estimate there, after subtracting a spatial pivot $j'Q$, the adjusted coefficient $a+j'$ can now be below $b/2$. Only the upper result is used. The proof with allowance $L^{-4}$ there applies unchanged down to $b/4$, as in TwoStates, Section 3. The upper margin at $2-U-\eta/2$ and the bound after the final two maximal digits are unchanged.
* At entry of arbitrary positive depth below the running allowance, the first hit need now occur only by local clock $Q+1$. If it is by $Q$, the estimates (5)–(6) of SuccessiveRows depend only on its earliest possible time and the small reset. This includes a tentative hit at $Q$ itself. If the comparison misses at $Q$, the deficit is bounded by Section 1 here, and the repetition at the boundary in Section 2 supplies the same $O_b(n)$ reset. In particular that case satisfies both upper allowances of (6). The negative estimates through each ordinary cell use no lower bound of $b/2$ on its coefficient.

The contraction from $j'=\lceil(2-U-A/b-\eta)b\rceil$ to $\lceil j'/\lceil L^{16}\rceil\rceil$ and then to $L^{-6}Q$ works on the same schedule. At the last small-fraction step the late upper estimate gives an $O_b(n)$ reset at the next boundary, also in the missed case. Every preceding cell has used exactly one repetition in the counting convention of Section 2. There are at least two remaining cells by the choice of $p_*$. Apply Section 2 to the last two of these. The phase is compared with the same row correction since each previous cell used $Q+1$ steps. This proves (3). $\square$

## 4. A shorter alternative on a progression

For a single cell at coefficient $A$ in the interval of TwoStates, an immediate arithmetic choice also identifies the two records if present. In the all-$01$ case write $d_Q$ for the terminal comparison phase representative. It satisfies $D/2<d_Q<D$. The overshoots are $w=d_Q+1-A$ and $w+D$, with $1\le w<b$. Their $F$ values differ by $D$, since $s(w+D)=s(w)$. One step after the hit at clock $Q$ the two positions have the form
$$
           (Q+1)P+z,\quad (Q+1)P+z+D,\qquad
                       z=Dn-1-A-D-2w
$$
by TwoStates, (8). Choose the progression of $n$ satisfying
$$
           Dn-1-A-D-2(D-A)\equiv b^2-D\pmod{b^3}.
$$
It exists since $(D,b)=1$. For every possible $d_Q$, the residue of $z$ lies in $[b^2-D,b^2-1]$ since it increases from the prescribed residue by $2(D-1-d_Q)<D$. Adding $D$ now has exactly two carries. Thus $F(z+D)=F(z)$ and the positions coincide on the next step for all sufficiently large $n$ on that progression. This gives the common time $Q+3-j$ at those exponents even if the coefficient one lower is outside (2) of TwoStates.

The [checks](../comparison/verify_two_states.py) include the carry choice and the convention of charging a missed cell at its right boundary.
