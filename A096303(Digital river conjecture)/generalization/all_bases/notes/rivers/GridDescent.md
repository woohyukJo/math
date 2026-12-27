# Removing one digit from a range of negative inputs

Keep the full nonzero negative stable cycle $\mathcal P$ of length $\ell$, its moment hypothesis and the notation $C,a_0,K$ of [HarmonicSteps](HarmonicSteps.md). Write $D=b-1$, $s=s_b$,
$$
 B=b^n,\qquad V=B/b,\qquad W=V/b,\qquad
 S_n(x)=\lfloor x/B\rfloor+s(x\bmod B).
$$
For a fixed integer $L$ use the following exact computation with **no holds**:
$$
   y(0)=z,\quad y(t+1)=y(t)+S_n(y(t))+C+L-s(t),\qquad
   U_{n,L}(z)=y(B),\qquad z+C+L-1\bmod D\in\mathcal P.             \tag{1}
$$
The phase $y(t)-t+C+L-1\bmod D$ doubles at each step. At $Z=LB+z$, the map $G$ of HarmonicSteps is exactly
$$
                         G(Z)=(L-1)B+U_{n,L}(z).
$$
All input sets below include the phase condition of (1).

Fix $0<\eta<1/4$ and $M>1$. Use integers $m,L$ satisfying
$$
        6\le m\le MK,\qquad \eta K\le d=L-m\le(1-\eta)K .          \tag{2}
$$
For $z\in[-mV,-(m-1)V]$, let $r_n(L,m)$ be the number of distinct outputs in (1). For sufficiently large $b$, then all sufficiently large $n$ at that base,
$$
 \boxed{\qquad r_n(L,m)\le r_{n-1}(L,m),\qquad
       r_n(L,m)\le 2\ell+O(\ell/\log b).\qquad}                    \tag{3}
$$
There is a more precise assertion for a union over consecutive $m$ with the same $L$. For $a\le m\le c$ in (2) the number of outputs at every sufficiently large order is at most
$$
                          (c-a+2)\ell+O(\ell/\log b).              \tag{4}
$$
The implied constants may depend on the moment bound and the fixed margins. In fact all except $O(\ell/\log b)$ outputs in (4) are obtained already from the grid $-jV$ for $a-1\le j\le c$, allowing an adjustment by at most $D$ inside the interval for each prescribed phase. The estimate is over the whole interval, with one error term.

The mean estimate in [RepeatedCells](RepeatedCells.md) will be used only on smaller powers. The decrease in (3) is what gives a bound at **every** large order. No stabilization cutoff is claimed.

## 1. Agreement near a grid point

Consider $z=-jV+e$, $a-1\le j\le c$ and any fixed $C_b'>0$. For
$$
                      -C_b'n\le e\le \theta V
$$
with a sufficiently small fixed $\theta>0$, all inputs of one phase give the **same output** at this $j$. This includes comparing inputs on opposite sides of the grid point.

While $y<0$ and $-V<x=y+jV<jV$, translating by $jV$ gives
$$
                x'=x+S_{n-1}(x)+A-s(t),\qquad A=C+L+D-j.          \tag{5}
$$
Indeed $S_n(-jV+x)=D-j+S_{n-1}(x)$ in this range. The phases in (1) and (5) agree. Since $j,L=O(K)$, the distance $A/b-\Xi$ equals $1-(\Xi+\Lambda)+o(1)$, bounded away from both zero and one. Also $A/b\ge5/6-o(1)$, so it exceeds the smallest high representative divided by $b$ by a fixed margin, by [TwoStates](../comparison/TwoStates.md). Apply case 3 of [SignedFront](../comparison/SignedFront.md) up to the first hit of $V$ for each input of magnitude $O_b(n)$. The bounded lead and overshoot are the same at each tag.

For positive $e\le\theta V$ the following details give agreement using four cells of length $W$. Take $\theta$ at most $\epsilon/100$ with $\epsilon$ a fixed sufficiently small margin in SignedFront. On each cell $i=0,1,2,3$ remove $iW$ from time and $iV$ from position. The coefficient is still $A$ until a first attainment of the next target, and on nonnegative excesses within these cells it is an upper coefficient by subadditivity. From the first nonnegative clock zero, one or two in each cell, [SpeedB, part 2](../comparison/SpeedB.md) gives attainment of that target by its deadline. If below the pivot at a later cell start, the incoming deficit is at most $D(n-2)+o_n(n)$ by the reversed estimate after the preceding hit, as in [SpeedBRecords, (4)](../comparison/SpeedBRecords.md). The signed order at an interior pivot is $n-1$, so recovery is by clock two with height $O_b(n)$.

We detail the successive upper bounds to allow the larger positive $e$. At a cell with entry at most $\theta V$, a hit of $V$ in local coordinates cannot precede $(1-2\theta)W$ by [SpeedBCeiling, (7)](../comparison/SpeedBCeiling.md). On excesses after a hit remove $V$ and the leading time digit $\lfloor(1-2\theta)b\rfloor$. The coefficient divided by $b$ is then at most $\Xi-\epsilon/2$, for a small enough choice of $\theta$. Here we need a power saving in the first cell. The argument of [OneGapSynchronization, Sections 1–2](../comparison/OneGapSynchronization.md) gives the successive upper bounds on the **excess** at the first three deadlines
$$
                   b^{-1/4}V,\qquad \omega W/16,\qquad O_b(n),      \tag{6}
$$
with $\omega=1-U-a_0/b$ as in that note, taking $\theta\le\omega/16$. To check the range of that argument, $\omega$ is bounded below by the moment hypothesis, and $A/b=1+a_0/b+o(1)$. Its first estimate after removing the digit uses $1-U-(A+1-\lfloor(1-2\theta)b\rfloor)/b\ge 3\omega/4$, valid on decreasing $\theta$. In the second cell the first hit is no earlier than $(1-b^{-1/13})W$ and the corresponding parameter is $(1-o(1))\omega$. These are the two margins used with SpeedEnvelope there. In the third cell its smaller matched cuts use the same first cap, and the last two clock digits reduce the coefficient below $-\lceil D/2\rceil-3$. Thus (6) works also here, where $A-b$ can exceed $C$. Each upper estimate applies to every fresh entry on a nonnegative portion.

The fourth cell now starts with a signed input of size $O_b(n)$. Case 3 of SignedFront gives one early record for reaching $4V$ per phase. The smaller inputs treated first also satisfy these bounds, since at their first deadline a possible positive excess is $O_b(n)$ by SignedFront, Section 1. As $j\ge5$, no input has reached $jV$ before this common record, and the estimates keep (5) within its chart. Agreement through the record implies agreement in (1) by determinism.

## 2. A cut at time $V$

Use the full closed interval $[-mV,-(m-1)V]$. Let $T$ be the first clock at which $y$ is nonnegative. Then
$$
                        (m-1)W-O_b(1)\le T\le mW .                \tag{7}
$$
For the upper bound translate by $mV$ and use SpeedB, part 2, at the single-digit target $mV$. There is no preceding fall below the translated zero. For the lower bound translate by $(m-1)V$ on the last nonnegative portion of $y+(m-1)V$. The entry is zero or $O_b(n)$, and the target is $(m-1)V$. The early-hit bound at the interior cut $I_{m-1}$ of SignedFront, Section 1, with spatial scale $B$, applies to (5) there since $S_{n-1}(x)=s(x)$ up to that target on nonnegative inputs. The coefficient uses $j=m-1$ in (5).

Until $2V$ the depth cannot reach $B$ after this first release. Indeed any new nonnegative portion starts at $O_b(n)$, and [HarmonicBound](../comparison/HarmonicBound.md) requires at least a fixed positive multiple of $KV$ clocks since $L=O(K)$. A fresh fall below zero leaves deficit at most $Dn+o_n(n)$ by the negative formula of HarmonicSteps. At $(m-1)W$, if the release has occurred, the position is at most $O_b(n)$ by (7). On subsequent nonnegative portions remove $(m-1)W$ from time, obtaining coefficient $C+d+1$. This prefix adds exactly through the input before $V$. By the speed-one estimate used for (4) of HarmonicSteps at scale $V$, the peak through clock $(m+i)W$ is at most
$$
                              (i+1)W+O_b(n),\qquad 0\le i\le b-m.
$$
At $mW$ a deficit if present recovers by local clock two. Removing $mW$ in time gives coefficient $C+d$ on the nonnegative side. The simple target $W$ is reached by clock $(m+1)W$, using the signed initialization of [RaisedCoefficient, Section 2](RaisedCoefficient.md). If a fall follows attainment, the deficit from $W$ at this clock is at most $D(n-2)+o_n(n)$ by the two complements on the final $W$ clocks and [AnyStride](../comparison/AnyStride.md). This proves
$$
          -3D(n-2)/2\le w_1\le W+O_b(n),\qquad
                  w_i=y((m+i)W)-iW .
$$
Until $V$ all the subsequent $y$ stay positive. Loss of a fixed fraction of $W$ is impossible at fixed base by the reverse estimate on $B-1-y$ with clock $B-1-t$ and coefficient $-C-L$. Both upper and lower bounds are justified by first crossing.

Write $G_d$ for (2) of RepeatedCells at order $n-2$ with spatial scale $W$. Exactly
$$
                 w_{i+1}=G_d(w_i)\quad(1\le i<b-m),\qquad
                 y(V)-V=-mW+w_{b-m}.                              \tag{8}
$$
In fact for the inputs in question $0<y<V$, by $m\ge6$ and the preceding upper bound. With local variable $x=y-iW$ we have $s(y)=i+S_{n-2}(x)$ since the leading digit in units of $W$ is below $b$. The time prefix has weight $m+i$. The phase parameter is rotated by a multiple of $W$ and stays in the required cycle.

For the next interval let $z'=y(V)-V$. On $[V,2V)$ the position $y$ is in $[0,B)$, by the same first-release exclusion and by the reverse estimate from $W-o_n(W)$. Remove $V$ in both coordinates, giving
$$
                 y(2V)=V+U_{n-1,L}(z'),\qquad
                 z'=-mW+w_{b-m}.                                  \tag{9}
$$
Indeed $s(y)=1+S_{n-1}(y-V)$ throughout, even when $y<V$. This time the coefficient is unchanged and the phase at the smaller origin is multiplied by $2^V$.

## 3. Monotonicity and the number of outputs

By RepeatedCells, Section 1, the last state of (8) belongs to $[-O_b(n),W+O_b(n)]$. Hence $z'$ lies in the corresponding closed interval at order $n-1$ or within $O_b(n)$ of an endpoint. In the latter case replace it by an input inside the closed interval, within $D$ of that endpoint, with the same residue modulo $D$. Section 1 at order $n-1$ shows this does not change (9). Consequently the output set at order $n$ is an image of a subset of the output set at $n-1$, by the remaining deterministic steps from clock $2V$. This proves the first assertion of (3), and the same conclusion for the whole union in (4).

For the quantitative bound consider the two grid points of each interval in this union. For each point and each initial phase choose an input within $D$ inside the union. By Section 1 all such choices give the same output. Moreover each choice at order $n$ gives, in (9), the corresponding grid output at order $n-1$ with phase rotated by $2^V$. To see this repeat (7) for an input $-jV+O(D)$. The first release is at $jW+O_b(1)$ by the same upper estimate and SpeedB, with recovery by clock two if the translated initial input is negative. Removing $jW$ from time gives the speed-one upper estimate through $V$, now from height $O_b(n)$ or a fresh entry. The simple-target argument gives attainment of $(b-j)W$ by $V$. A subsequent fall costs $O_b(n)$ by complementation. Thus $z'=-jW+O_b(n)$, as required. The argument uses $L-j=d$ or $d+1$ with the same fixed slack.

In particular the grid outputs at order $n$ are the image of **all** the grid outputs at $n-1$, because the phase rotation is a permutation. If $E_n(L;a,c)$ counts outputs missing from the grid image, then
$$
                         E_n(L;a,c)\le E_{n-1}(L;a,c).              \tag{10}
$$
This also shows that equalities among the grid outputs eventually stabilize if the input phases are numbered by $2^{(B-1)/D}p$. Indeed $(B-1)/D=V+(V-1)/D$, and equalities can then only accumulate on a fixed finite set.

Finally in (8) there are $b-m-1\ge b/3$ iterations. If $w_{b-m}$ is below the lower cutoff $M'K W/b$ of RepeatedCells or within $O_b(n)$ of $W$, then (9) uses a grid output by Section 1 since $M'K/b=o(1)$. Otherwise the pair $(d,w_{b-m})$ is in $\mathcal E_{n-2}$ of that note, taking its fixed upper cutoff. Each such pair determines $m=L-d$, hence $z'$ and the output. It follows that
$$
                         E_n(L;a,c)\le|\mathcal E_{n-2}|.
$$
The upper mean on the right is $O(\ell/\log b)$. By (10) this bounds the eventual value for **each** union, and there are finitely many choices at the fixed base. This proves (3) and (4). For $\ell=o(\log b)$ the grid represents every output for all large orders. On an individual minimal rotation orbit of size $u$, the same argument gives $u$ in place of $\ell$.

The [checks](verify_grid_descent.py) compare both smaller clocks with the original rule and test the grid phase convention. A use of this estimate for the remaining separating inputs is in [SeparatingStates](SeparatingStates.md).
