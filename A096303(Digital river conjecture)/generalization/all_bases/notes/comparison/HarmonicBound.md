# A harmonic lower bound on passage times near the first speed transition

Use a sequence of sufficiently large bases $b$, with a nonzero stable doubling cycle modulo $D=b-1$ at each base. The uniform measures $\mu_b$ of the representatives divided by $D$ satisfy $\liminf\int\|x\|\,d\mu_b(x)>0$, where $\|\cdot\|$ is distance to an integer. Use the full cycle with its prescribed order, starting at any rotation. Take the ordered upper threshold $a_0$ of [RaisedCoefficient](../rivers/RaisedCoefficient.md) and put
$$
  s=s_b,\quad L=\log b,\quad
  \beta=\Xi(\mu_b)+\Lambda(\mu_b),\quad K=\beta b/L .
$$
Then $\beta$ is bounded away from zero and at most $2/3$, and $a_0/b=-\Lambda+o(1/L)$ by [PassageExponent](PassageExponent.md) and [FasterMargin](FasterMargin.md).

Let $H_k=\sum_{l=1}^k1/l$ for $k\ge1$. Define a continuous decreasing function on $[1,\infty)$ by
$$
             \Phi(x)=\frac{1+H_k-x}{k}
                          \qquad(H_k\le x\le H_{k+1}).               \tag{1}
$$
Thus $\Phi(H_k)=1/k$. Extend it to $[0,1]$ by the constant one. It is nonincreasing, $1$-Lipschitz and $O(e^{-x})$ as $x\to\infty$, by integral comparison of $H_k$ with $\log k$.

Take $P=b^h$, $Q=P/b$ and a nonnegative portion of
$$
 y(t+1)\le y(t)+s(y(t))+a-s(t),\qquad
                     y(t)-t+a-1\equiv 2^t p\bmod D,                 \tag{2}
$$
from any clock at height at most $\theta P+o_h(P)$, $\theta\ge0$. Here $p$ is on the specified cycle. Suppose $a\ge a_0$ and
$$
                         x=\frac{a-a_0+b\theta}{K}=O(1).
$$
If a level $P-o_h(P)$ is attained at clock $T$, then
$$
 \begin{split}
                    T/Q&\ge K(\Phi(x)-o(1)),\\
              T/P&\ge 1-o(1)\qquad\text{if }x\le1-\delta           \tag{3}
 \end{split}
$$
for every fixed $\delta>0$. As usual let $h\to\infty$ first at fixed base. A fresh nonnegative portion of either signed rule of [SignedFront](SignedFront.md) starts at $O_b(h)$ and is therefore covered as well.

The first bound above $x=1$ is matched in [HarmonicPassage](HarmonicPassage.md). The second bound shows that a simple exponential law for all $x$ on this scale cannot hold. At $x=1$ we give only the stated lower bound.

## 1. Keeping the first clock digit

Fix $0<\eta<\inf\beta/4$ along a tail, and write
$$
       K_-=(\beta-\eta)b/L,\qquad B_0=\lfloor(\beta-\eta/2)b\rfloor,
                         \qquad B_1=\lfloor(\beta-\eta/4)b\rfloor .
$$
Use the last passage times $g$ of [CriticalSpeed](CriticalSpeed.md) for record limits of (2), with space and time both divided by $P$. For $0\le p'\le B_1$ let $m(p')$ be the minimum of $b$ and all $\lfloor b g(1)\rfloor$ at coefficients $a_0+j$, $0\le j\le p'$, with initial record zero and terminal record strictly above one. These are the quantities of [ExponentialGrid](../rivers/ExponentialGrid.md) on a longer interval of coefficients. For some $\zeta>0$ depending on $\eta$,
$$
                               m(p')\ge b^\zeta .                    \tag{4}
$$
Indeed up to $B_1$ the separation of the normalized coefficient from $\Xi$ is at least $\eta/5$. Use [PassageExponent, Section 1](PassageExponent.md) with zero initial fraction and test distance less than $\eta/20$. Its time exclusion is uniform and holds on upper portions since only upper estimates are used there. In passing to a limiting record the same exclusion applies to a fixed positive test distance, well below one.

For consecutive interior levels $i/b$, $i\ge1$, take
$$
 \begin{gathered}
          n_i=\lfloor b^2g(i/b)\rfloor=bu_i+z_i,\quad 0\le z_i<b,\\
       p_i=j+i,\qquad D_i=p_i-u_i,\qquad d_i=D_i-z_i .
 \end{gathered}
$$
Here $u_i$ is a clock index, unrelated to the digit sum base $D$. We consider $u_i<b$ throughout. Then $s(n_i)=u_i+z_i$, so the last passage theorem gives $d_i\ge0$. For $0\le d_i\le B_1$, on any transition with $u_{i+1}=u_i$,
$$
           z_{i+1}-z_i\ge m(d_i),\qquad
                       d_{i+1}\le d_i+1-m(d_i).                     \tag{5}
$$
Indeed remove $iQ$ in position and $n_iQ/b$ in time. The clock digits add without carry until a time just beyond $g((i+1)/b)$ within its grid cell. On the last nonnegative portion above $iQ$ this gives upper coefficient exactly $a_0+j+i-u_i-z_i$ by spatial subadditivity and preserves the ordered phase. It starts at $o_h(Q)$ or at a fresh crossing, and reaches strictly above one in $Q$ units. This is [PhaseBridgeSubdivisions, Section 2](../rivers/PhaseBridgeSubdivisions.md) with the full weight $u_i+z_i$ retained. That proof needs only $d_i$ in the specified range, even if $p_i>B_1$.

## 2. The comparison with harmonic numbers

For real $C>0$ put $r_C(d)=C\Phi(d/C)$, $d\ge0$. We claim
$$
                       m(d)-1\ge r_{K_-}(d)
                          \qquad(0\le d\le B_1,\ d\text{ integral}). \tag{6}
$$
Suppose otherwise and choose $0<C<K_-$ giving the first equality with $m(d)-1$ as $C$ increases from zero. Such a $C$ exists by continuity, (4) and finiteness. Write $r=r_C$. We have $r(B_0)\le O(K_- e^{-B_0/K_-})=o(1)$, so equality occurs at some $a'<B_0$.

Take an attaining record for $m(a')$ at increment $j\le a'$. Such a record exists since $m(a')=1+r(a')\le1+C<b$. Begin at $i=a'-j+1$. All the $u_i$ through $p_i=B_1$ are at most $m(a')$ and the interior levels used lie below one. Hence $D_i\ge0$ and $D_i\le p_i$. We have $D_{\rm start}\le a'+1$. We use that $r$ is convex on $[C,\infty)$ with slopes $-1/k$ on its successive pieces, and constant below $C$.

Group consecutive levels with the same $u_i$. If such a group begins at $D_i<C$, it has no unchanged transition by (5). If
$$
                             CH_k\le D_i<CH_{k+1} ,
$$
there are at most $k$ consecutive unchanged transitions. Indeed $d_i\le D_i$ and each unchanged step replaces $d_i$ by at most $d_i-r(d_i)$. This increasing map sends $CH_{l+1}$ to $CH_l$ and $C$ to zero. Strict inequality at the upper end of the piece thus allows at most $k$ steps before a further one would give negative $d$.

At a change of $u$ after $l$ unchanged steps the new group begins at a value of $D_i$ no larger than the previous starting value plus $l$, since the change costs at least one. Thus the total drop of $r(D_i)$ from group start to group start is at most $l/k\le1$, with zero as an upper bound for a group beginning below $C$. The same bound holds for the last partial group. Consequently through any last index in this range,
$$
             u_{\rm end}-u_{\rm start}
                     \ge r(D_{\rm start})-r(D_{\rm end})-1 .        \tag{7}
$$

At $p_i=B_0$, $D_i\ge B_0-1-C$, giving $r(D_i)=o(1)$ by the exponential bound. Thus by this point $u_i\ge r(a')-2-o(1)$, by the Lipschitz bound. On the remaining stretch to $B_1$ we have at least eight further changes, by (4)–(5) since each group has at most $1+b^{1-\zeta}$ members and $B_1-B_0\gg_\eta b$. This contradicts $u_i\le1+r(a')$ and proves (6).

## 3. Initial heights and the slow side

Pass to record limits at fixed base, stopping at the proposed level, and put $j=a-a_0$. We may take the last clock at most $P$, since otherwise (3) already holds. Start the grid argument at $i=\lfloor b\theta\rfloor+1$ and use levels strictly below one. For the first estimate it suffices to consider $T/Q\le 2K$, so $u_i\le 2K$. At the start $D_i\le Kx+1$. Use (7) with $C=K_-$ through $p_i=B_0$. There $D_i\ge B_0-2K$ and again $r_C(D_i)=o(1)$. We have proved
$$
                     T/Q\ge r_{K_-}(Kx+1)-1-o(1)
$$
in the height limit. Letting $\eta$ decrease proves the first estimate.

If $x\le1-\delta$, choose $\eta$ so small that $D_i<K_-$ initially. Then (5) and (6) exclude even a single unchanged step. At every change $D_{i+1}\le D_i$. Thus one can continue through $i=b-1$, even though $p_i$ may exceed $B_1$. If a clock reaches or exceeds $P$ the conclusion already holds. Otherwise the total increase of $u_i$ is at least $b-1-\lfloor b\theta\rfloor-1=b-o(b)$, as required. This proves (3). $\square$

The [checks](verify_harmonic_passage.py) include the two clock digits, the maximum number of steps with one leading digit and the inequality (7).
