# A finite range for the harmonic passage bounds

Write $D=b-1$, $s=s_b$, $F(x)=x+s(x)$, $L=\log b$. Use the notation of [UniformHarmonic](UniformHarmonic.md) on a nonzero stable cycle, in particular
$$
 \beta=\Xi+\Lambda,\quad K=\beta b/L,\qquad
        b/L^3\ll K\le 2b/(3L).
$$
Use $C$ from [RaisedCoefficient](../rivers/RaisedCoefficient.md) and put
$$
 c_-=1-\lceil b(\Lambda+\eta_b)\rceil,\qquad a_-=c_-+1 ,
$$
where $\eta_b$ is from [FasterMargin](FasterMargin.md). Thus $c_-<a_0\le C$, $C-c_-=o(K)$ and $|c_-|,|C|\le b/5$. Here $a_0$ is the ordered upper threshold. Define $\Phi$ by $\Phi(x)=1$ for $0\le x\le1$, and
$$
       \Phi(x)=(1+H_k-x)/k\quad(H_k\le x\le H_{k+1}),
                 \qquad H_k=\sum_{j=1}^k1/j .
$$

**Theorem.** Put $P=b^h$, $Q=P/b$ with
$$
                              h\ge b^{b^6}.                          \tag{1}
$$
Use the ordered upper comparison
$$
              x'\le F(x)+a-s(t),\qquad
                 x-t+a-1\bmod D\quad\text{doubling on the cycle}.
$$
Consider nonnegative portions from any clock with entry at most $\theta P+h^{12}$, $\theta\ge0$. Suppose $a\ge a_-$ and $u=(a-a_-+b\theta)/K$ is bounded. Uniformly in $h$ in (1), the first attainment of $P$ satisfies
$$
               T/Q\ge K(\Phi(u)-o(1)),\qquad
        T/Q>b-2-\lfloor b\theta\rfloor\quad(u\le1-\epsilon) .        \tag{2}
$$
Here and throughout this note take any fixed $\epsilon>0$ and then sufficiently large $b$. Little-oh errors in (2) tend to zero with $b$, including on any sequence of such finite orders. At the stated floor one can increase $h^{12}$ by a fixed polynomial factor without affecting the first bound. For the second, one may take any fixed polynomial in $b,h$ instead of $h^{12}$.

For $a\ge C$ on the exact rule from clock zero at a nonnegative input below $P$ of size at least $3b$, take $\theta=x(0)/P$. The matching formula
$$
                 T/Q=K(\Phi(u)+o(1))\qquad (u\ge1+\epsilon)         \tag{3}
$$
holds under the same boundedness condition. The signed restarts of UniformHarmonic are allowed. In particular the bounds can be used in a comparison of two different coefficients at a **finite** order chosen before the eventual thresholds for the ranks are known.

## 1. A finite initial exclusion

Fix $0<\eta<1/100$. Use
$$
        K_-=(1-\eta)K,\quad B_0=\lfloor(1-\eta/2)\beta b\rfloor,
                      \quad B_1=\lfloor(1-\eta/4)\beta b\rfloor .
$$
At any order $i\ge b^3$, at each $a_-+j$ with $0\le j\le B_1$, a nonnegative upper portion from height $\le b^{i/3}$ cannot reach $b^i$ through clock $b^\zeta b^{i-1}$ for some fixed $\zeta>0$ depending only on $\eta$.

Here are the finite-height details of this use of [RelativeSpeedB](RelativeSpeedB.md) and [FiniteMesh](FiniteMesh.md). Use weight one and
$$
                   U'=1-\Xi+\eta\beta/32,\qquad
                   \omega'=1-U'-c_-/b\asymp\beta .
$$
In the first weighted bound on intervals of length $T_b b^k$, $T_b=\lceil b/\lceil L^{60}\rceil\rceil$, the following bound on the normalized peak, with entry at most $b^4 k^{12}$, is valid uniformly for $k\ge b^2$:
$$
                     g_k(U'+a/b)\le\exp(U'+a/b-1),\quad |a|\le2b .
$$
Use the proof of RelativeSpeedB, (1), with half the indicated margin. In the case of positive limiting moment in its Section 1, the precision requested in [SpeedFront, Sections 3–5](SpeedFront.md) is fixed on a convergent subsequence, so the block depth and group length there are fixed before $b$ grows. In the zero-moment case the depth is $p=1+\lceil(\log L)^3\rceil$ and the group length $b^{1/4+o(1)}$. In both cases put $L_1=\sum_{d=0}^D e^{-d/b}$. The initial contribution after division by $L_1^{k+1-p}$ is at most $(1+b^4 k^{12})/L_1^{k+1-p}=o(L^{-4})$, uniformly for $k\ge b^2$. The end groups contribute $O(M b^{o(1)}(T_b L_1^{k-p}+1))$ before division by $T_b L_1^{k+1-p}$ with $M$ the group length. The erased fractions are summed by the convergent geometric bound there and the incomplete last spatial interval costs $1/T_b$. These are the only terms of the summation using the height. The saved margin absorbs the errors since $\beta\gg L^{-2}$. The compactness argument here selects cycles as the base grows and does not select arbitrarily large orders at a fixed base.

Now apply the descent (1)–(2) of FiniteMesh with this new origin, $\xi_-=U'+c_-/b$ and $\lambda_0=(L-150\log L)/\omega'$. The lower cutoff $\xi_-$ still has the polynomial floor bound of FasterMargin. The maximizing-coefficient argument allows the new origin by RelativeSpeedB, Section 4. The two-prefix estimate uses the actual preceding height, with crossing size at most $O(b(k+3))$ below the available polynomial floor. Thus for $k\ge 2b^2$,
$$
      g_k(\xi)\le 2\exp(\xi-1-\lambda_0(1-\xi)-(1-\xi)^2)
                              \qquad(\xi_-\le\xi\le1).
$$
Indeed a ratio above two gives the same gain $1+\gamma L^{-24}$ at every preceding level down to $b^2$, contradicting the $O(b)$ initial ratio. The exclusion in [SpeedEnvelope, Section 6](SpeedEnvelope.md) now works with these finite bounds at height $i-2$. Use starting fraction $b^{-2i/3}$, so $D_*=1-U'-(a_-+j)/b-b^{-2i/3}\ge\eta\beta/8$. Only crossings into the next pivot call on the polynomial floor. The length of the excluded interval, in units $b^{i-1}$, is at least $\lfloor D_* e^{\lambda_0 D_*/2}/100\rfloor$, which exceeds $2b^\zeta$ for sufficiently small fixed $\zeta>0$. The same exclusion of four periods holds with any starting fraction at most $\beta/100$ and coefficients from $a_-$ through $C+3$.

## 2. First cells with a substantial excess

This replaces the last passage times of limiting curves in [HarmonicBound](HarmonicBound.md). We give the details because a separate unspecified cutoff at each base would not suffice.

Use an order $i$ with $S=b^i$, $V=S/b$, $W=V/b$, and a floor $b^r$, $r\ge b+\lceil\log_b((h+4)^2)\rceil$. In the applications $i\le h$ and $r$ is small enough that all the following floors are at most $b^{i/3}$. On the $b^2$ successive clock cells of length $W$ use increasing bounds
$$
                  M_c=b^{4^c r}\qquad(0\le c\le b^2).
$$
The input clocks of cell $c$ are $cW,\ldots,(c+1)W-1$. For a spatial level $lV$, use the first cell $c_l$ in which **an output** is above $lV+M_{c_l+1}$. If the level is above the original entry bound, no such excess occurs at the initial input. When testing an attainment of $S$ by $S$ this cell exists for all interior levels above that bound, since the last gap is at least $V$. These indices are nondecreasing.

Write $c_l=bu_l+z_l$, $0\le z_l<b$, and use coefficient $a_-+j$. Throughout the testing cell, before its last input is taken, the time prefix contributes $u_l+z_l$. The excess above $lV$ in a nonnegative portion has upper coefficient
$$
                         a_-+d_l,\qquad d_l=j+l-u_l-z_l .
$$
This follows by subadditivity in space and exact subtraction in time, preserving the ordered phases. At the start of that cell the excess is at most $M_{c_l}$ if present, by first choice of the cell. Every fresh crossing before the proposed hit of $S$ has size at most $D i+2b<M_0$ in the ranges used. An initial entry within the cell below the level causes no problem. If $d_l<0$, FasterMargin with floor $M_{c_l}$ gives peak below $M_{c_l}^3$, since $4^{c_l}r$ exceeds its initial exponent. This is impossible. Thus $d_l\ge0$.

Let $m_{i,r}(p)$ be the minimum of $b$ and all $\lfloor(T-1)/V\rfloor$ for the first hit of $S$ by clock $S$ at increments $0\le j\le p$ and entries at most $b^r$ at any clock. Put $r'=4^{b^2}r$. On a transition $u_{l+1}=u_l$ with $d_l\le B_1$,
$$
                 z_{l+1}-z_l\ge m_{i-1,r'}(d_l).                   \tag{4}
$$
Indeed use the last nonnegative portion of the excess over $lV$ after clock $c_l W$ through attainment of the excess $V$ in this range. All inputs up to the output in cell $c_{l+1}$ allow subtraction of the prefix $c_l W$. The difference of cells includes the cell of the hitting **input**, which is the reason for $T-1$. If the excess already reached $V$ before $c_l W$, the earlier cell would have qualified. The entry bound is at most $M_{b^2}$. This proves (4).

## 3. A strictly decreasing finite choice

Use levels $i=h,h-1,\ldots,h-b^2-3$ with initial $r=b^2+\lceil 20\log_b(h+4)\rceil$, increasing $r$ by the factor $4^{b^2}$ at each descent. A larger fixed polynomial floor may be covered by increasing 20 and $b^2$ by a fixed factor. The largest exponent needed obeys
$$
        4^{b^2(b^2+5)} O(b^2+1+\log_b h)<(h-b^2-4)/3
$$
by (1). Section 1 therefore gives $m_{i,r}(p)\ge b^\zeta$ for all $0\le p\le B_1$ and all these choices.

For $H>0$ let $r_H(x)=H\Phi(x/H)$. Claim that at the top orders $h,h-1$,
$$
                  m_{i,r}(p)-1\ge r_{K_-}(p)\quad(0\le p\le B_1).   \tag{5}
$$
In a violating row of the array let $H<K_-$ be the first positive parameter at which $m_{i,r}(p)-1=r_H(p)$ for some $p$. It exists by continuity and strict increase of $r_H(p)$ with $H$. At this row we have $m_{i,r}(j')-1\ge r_H(j')$ for every $j'$. We show that the **next** row must violate one of these latter inequalities at this same $H$.

Suppose all hold at the next row. The equality occurs at some $p<B_0$ since $r_{K_-}(B_0)=o(1)$. The attaining witness uses an increment $j\le p$. Begin at $l=p-j+1$, writing $D_l=j+l-u_l$. The unchanged transitions in (4) give
$$
                         d_{l+1}\le d_l-r_H(d_l).
$$
Use the group argument of HarmonicBound, Section 2. A group at fixed $u_l$ starting with $D_l<H$ has no unchanged transition. At $H H_k\le D_l<H H_{k+1}$ there are at most $k$, by iterating $x\mapsto x-r_H(x)$ and using $d_l\ge0$. A change costs at least one in $u_l$, so $r_H(D_l)$ drops by at most one per group by the slopes of $\Phi$. Through any endpoint in the tested range we obtain
$$
          u_{\rm end}-u_{\rm start}\ge
                    r_H(D_{\rm start})-r_H(D_{\rm end})-1 .
$$
At $j+l=B_0$ use $D_{\rm start}\le p+1$ and $D_{\rm end}\ge B_0-1-K_-$ to get $u_{\rm end}\ge r_H(p)-2-o(1)$. There are at least eight further changes through $j+l=B_1$ since each group has at most $1+b^{1-\zeta}$ members by (4) and $B_1-B_0\gg_\eta b/L^2$. This contradicts $u_l\le m_{i,r}(p)=1+r_H(p)$. All these levels are interior since $B_1<b-1$.

Thus the first parameter for equality is strictly smaller on the next row. There are at most $b^2$ possible such parameters, one for each pair consisting of $p$ and an integer value $m_{i,r}(p)$, since $B_1+1\le b$ and the minimum lies in $[1,b]$. There cannot be this many strict decreases. This proves (5).

For the original input of size $\theta P+h^{12}$ begin the cell argument at $l=\lfloor b\theta\rfloor+1$. To avoid a rounding issue when $b\theta$ is extremely close to the next integer, allow the original input also to exceed this first pivot by at most $h^{12}\le M_0$. It can still furnish no qualified cell without the required gain. The proof of (4) is unchanged. For the first inequality of (2) we need only $T/Q\le2K$. Apply the group bound with $H=K_-$ through $j+l=B_0$, where $D_{\rm end}\ge B_0-2K$ and $r_{K_-}(D_{\rm end})=o(1)$. At the start $D_l\le Ku+1$. Thus $T/Q\ge r_{K_-}(Ku+1)-1$. Let $\eta$ decrease to obtain the first bound. For the second inequality of (2), choose $\eta<\epsilon/2$. At the start $D_l<K_-$, so there is no unchanged transition. At a change $D_l$ cannot increase, so this continues through $l=b-1$. The last qualifying input is at or beyond $(b-2-\lfloor b\theta\rfloor)Q$. This proves (2).

## 4. The upper time bound and a reverse estimate

The faster direction of UniformHarmonic, Section 2, already uses finite heights. Its base order is $\lceil400+4\lceil(\log L)^3\rceil+20\log L\rceil+20$, with the ascent for all larger orders. With any fixed slack in $u>1$ its schedule gives (3) by taking $\eta$ small. The spatial removal and bounded signed recovery are those of [HarmonicPassage, Sections 2–3](HarmonicPassage.md). The extra $b^{\lceil(\log L)^3\rceil+2}$ clocks of RelativeSpeedB are already allowed by that schedule. The only errors on normalizing the initial heights and clocks arise from rounding the indicated prefixes and the fixed first clocks. Thus the same estimates are uniform on (1).

We record an auxiliary height bound for later use. For the decreasing-clock upper envelope $R_d(H)$ of [AnyStride](AnyStride.md) with stride one and any fixed $A>0$,
$$
       |d|\le Ab,\quad H\ge b^{b^2}
                 \quad\Longrightarrow\quad R_d(H)\le(1+2/b)H .       \tag{6}
$$
First repeat (5) of [OneGapTest](OneGapTest.md) to get
$$
                      R_d(H)\le b^{O_A(b)}(H+1)
$$
for all $H\ge1$. Indeed the invariant floor estimate starts at $-\lceil D/2\rceil-3$. In the induction from exponent $m$ use the elementary bound over a descending list of depth at most $m+\lceil A\rceil+4$, increasing $m$ by $\lceil A\rceil+8$ per coefficient. That bound is $O_A(H+b^{m+\lceil A\rceil+5})$ by [ExactLiftOneMore, (9)](ExactLiftOneMore.md), whose weight argument allows $O_A(b)$ coefficients. For greater depths the complementary coefficient on a nonfinal child is at least $D(\lceil A\rceil+4)-Ab$, sufficient for the same forced return by [SpeedB](SpeedB.md). This preserves the induction on the last child as there. There are $O_A(b)$ increases of the coefficient. The same bound follows for any smaller coefficient by monotonicity of the unrestricted envelope.

Now round $H$ up to a multiple $Y$ of $b^{\lfloor\log_b H\rfloor-1}$. Then $Y\le(1+1/b)H$ and $s(Y)\le2D$. A positive excursion above this pivot has upper coefficient $\le d+s(Y)$ and entry $O_A(b(1+\log_b H))$. Use the preceding bound with $A+2$. Its peak is below $H/b$ uniformly for $H\ge b^{b^2}$ and $b$ sufficiently large. This proves (6). $\square$

The [integer checks](verify_finite_harmonic.py) test the first qualifying cell, retained prefix and the integer group inequality. The threshold (1) is deliberately coarse. We make no claim that it is feasible for computation.
