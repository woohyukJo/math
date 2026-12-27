# Short intervals visited by every orbit from an initial segment

Let $D=b-1=2^\alpha m$, $m$ odd, $s=s_b$ the digit sum, and fix an integer $e\ge0$. Use $T_e(x)=x+s(x)+e$ on $x\ge0$, $x+e>0$. Visits may occur at different iteration counts. For each label $\mathcal R$ of $x+e\bmod m$ allow $r_{\mathcal R}$ points as in [AllLinearDrifts](AllLinearDrifts.md). For an integer $X$ define $W_e(X)$ to be the least integer $W$ such that we can mark at most $r_{\mathcal R}$ integers per label in
$$
                              (X,X+W]
$$
and every permitted start $x\le X$ visits a marked point of its label. In particular the total number of marked points is at most $m+o(m/\log b)$. The zero label needs a single point. This is a bound for actual visits before the end of an interval, with no appeal to eventual meetings beyond it.

**Theorem.** Fix a sufficiently large $b$ and write $N=\lfloor\log_b X\rfloor+1$. For sufficiently large $X$,
$$
                W_e(X)\ll_{b,e} X^{1-1/b}(\log X)^{1+1/b}.          \tag{1}
$$
The upper bound has the following two refinements.

* For all but $O_b(b^N/N^2)$ of the $N$-digit integers,
$$
 \log_b W_e(X)\le
    \frac{2}{D}\min_{h\ge0}|b^h-e-DN/2|+O_{b,e}(\sqrt{N\log N})
                 \le\frac{b-1}{b+1}N+O_{b,e}(\sqrt{N\log N}).        \tag{2}
$$
* For infinitely many $N$, at least $c_{b,e} b^N/\sqrt N$ different $N$-digit integers satisfy, with constants independent of $N$,
$$
                  \boxed{\qquad W_e(X)\asymp_{b,e}(\log X)^2 .\qquad} \tag{3}
$$
  The lower bound already holds for each individual label, even if we increase its allowance to any other fixed finite number. The selected intervals and the implied lower constant can depend on that number.

The proof of the lower bound is valid in every base. It also gives a quadratic time-scale obstruction in terms of the local drift for the natural first-exit problem. We do not have a quadratic upper bound in $\log X$ for arbitrary $X$.

## 1. The next block

For $1\le k\le N$ put
$$
  q=\lfloor X/b^k\rfloor+1,\qquad Y=q b^k,\qquad d=e+s(q).
$$
All jumps below $Y$ have length at most $e+DN$, since $Y\le b^N$. Suppose $e+DN<b^{k-1}$ and the conclusion on $B_{d,k}$ of AllLinearDrifts applies. At the first visit at or above $Y$, every earlier orbit enters the block of length $b^k$ at an offset below $b^{k-1}$. The local map is $T_d$ and the label agrees since $Y\equiv s(q)\bmod m$. Mark all first visits at or above $Y+b^k$ from these offsets. They overshoot by less than $d+Dk$. Thus
$$
                         W_e(X)\le 2b^k+d+Dk.                      \tag{4}
$$
For (1) choose
$$
               k=\left\lceil
              \frac{DN+e+1+(b+1)\log_b N+6b}{b}\right\rceil .
$$
Then $k\le N$ eventually, $d\le e+D(N-k)+1$, and $d\le k-(b+1)\log_b k-6b$. This proves (1) by (2) of AllLinearDrifts. In fact the estimate with the additional factor $b^{e/b}$ holds uniformly when $0\le e\le(1-\epsilon)N$ for any fixed $\epsilon>0$.

## 2. Digit sums close to their mean

Let $E=e+DN/2$ and choose $P=b^h$ nearest to $E$, taking either choice in a tie. Then
$$
      P\asymp_b N,\qquad |P-E|\le\frac{b-1}{b+1}E .
$$
Indeed the largest relative error between two successive powers occurs at their midpoint. Put
$$
              k=\left\lceil 2|P-E|/D+6\sqrt{N\log N}\right\rceil .
$$
Both $k$ and $N-k$ tend to infinity. Except for $O_b(b^N/N^2)$ integers $X$ of this size we have
$$
        |s(q)-D(N-k)/2|\le 2D\sqrt{N\log N}.                       \tag{5}
$$
To see this, sum over all $0\le q<b^{N-k}$, each occurring for at most $b^k$ possible $X$. The extra endpoint $q=b^{N-k}$ costs at most $b^k$ as well. In the full range the digits are independent uniform choices. For a centered digit $Z$, symmetry and $|Z|\le D/2$ give $\mathbb E e^{tZ}\le\cosh(tD/2)\le e^{t^2D^2/8}$. Multiplying and applying the exponential Markov inequality in both directions gives a tail at threshold $u$ of at most $2\exp(-2u^2/(D^2(N-k)))$. This proves (5).

Under (5), $d$ lies within $2D\sqrt{N\log N}$ of $E-Dk/2$. Thus
$$
             d+1\le P-Dh-b-2,\quad
             P+Dh+3D\le d+1+D(k-1)< b^{2h+2}.
$$
In the first two bounds the spare margin has order at least $\sqrt{N\log N}$, while $h=O_b(\log N)$. The last upper bound follows from $P\asymp_b N$. Formula (3) of AllLinearDrifts applies at $(d+1,k-1)$, so (4) proves (2).

## 3. Why a quadratic distance can be necessary

Here take **any** base $b\ge2$ and any fixed integer $a$. Put $P=b^h$, $d=P-Dh-a$ and consider a block at $Y=q b^k$, where
$$
                k=2h+O_b(1),\qquad q\ge1,\quad b\nmid q,
                          \qquad e+s(q)=d .
$$
Fix a label and an integer $r\ge1$. There are $r+1$ permitted starts below $Y$ none of whose orbits have any pairwise common point in $[Y,Y+cP^2]$, for some fixed $c>0$ and all large $h$. The constant may depend on $a,b,r$ and the bound on $|k-2h|$.

Choose $r+1$ distinct fractions in $[1/4,1/2]$. For each choose a start $Y-1-v$ with $v$ within $m$ of the fraction times $P$ and on the chosen label, by adjustment modulo $m$. Since $s(q-1)=s(q)-1$, its first step lands at
$$
           Y+d+Dk-2-F(v)=Y+P-1-w(0),\qquad
           w(0)=P-d-Dk+1+F(v),\qquad F(v)=v+s(v).
$$
In particular each initial depth differs from its chosen fraction times $P$ by $O_{a,b,r}(h)$. The subsequent position at step $t$ after this first step is
$$
            Y+(t+1)P-1-w(t),\qquad
                          w(t+1)=F(w(t))+a-s(t)                     \tag{6}
$$
as long as $0\le w(t)<P$ and the position stays in the block. This follows directly by taking the last $h$ digits in the complement of $w(t)$.

For $0<\delta<1/4$, through $\lfloor\delta P\rfloor$ steps the increase of $w$ above its initial value is at most
$$
                     O_{a,b}\big(\delta P(1+\log(2+1/\delta))\big)
$$
by [LinearComparison, (3)](../comparison/LinearComparison.md), for sufficiently large $P$. The same bound for a decrease follows by applying that estimate on the decreasing clock $P-1-t$ to $P-1-w$ with coefficient $-a$. Both bounds are valid up to a first exit, including the attempted step on the side that could exit. First make $\delta$ small enough for the required rows to fit in the block, then decrease it so these bounds preserve disjoint subintervals of $(0,P)$ about all the chosen depths. This proves the bounds by first crossing. Different $t$ in (6) give different rows, so unequal iteration counts cannot produce a collision either. The last row begins beyond $Y+cP^2$ for $c=\delta/2$ and large $h$.

The same argument for $T_d$ on its own, starting directly at the $r+1$ positions $P-1-w(0)\in[0,d)$, proves that no set of $r$ points within $[0,cP^2]$ covers all these starts. Equivalently their first crossings of any common level from $P$ to $cP^2/2$ are distinct, since the overshoots are $O_b(P)$ there. This strengthens the general obstruction in [ExitTimeScale](ExitTimeScale.md) on this particular sequence of drifts.

## 4. Many intervals with matching upper and lower bounds

Again take $b$ sufficiently large. In Section 3 put $a=b+5$, $k=2h+5$, and take $q$ with units digit one. At the next block $Y+b^k$ the local drift is $d+1$. We claim that the natural test there suffices. Indeed $d+1\le P-Dh-b-2$ and
$$
           d+1+Dk=P+Dh+5D-b-4\ \in [P+Dh+3D,b^{2h+2})
$$
for large $h$. Thus (3) of AllLinearDrifts bounds $R(d+1,k)$ simultaneously on all labels. For $Y\le X\le Y+cP^2/4$ every start below or at $X$ is before the next block. All prior jumps have length $O_b(P)$ for the prefixes chosen below, hence are smaller than $b^k$. The step entering the next block has length at most $d+Dk$ in the preceding one, so the entering offset is in the natural domain. The marked exits from the next block are within $2b^k+O_b(P)$ of $X$. Section 3 supplies the lower bound on this whole interval of $X$, taking a common $c$ over the finitely many labels and their allowances. Hence $W_e(X)\asymp_{b,e} P^2$.

It remains to count prefixes. Put
$$
       S=P-Dh-b-6-e,\qquad n=\lfloor2(S-1)/D\rfloor,\qquad
           j=S-\lfloor Dn/2\rfloor,\qquad N=n+2+k .
$$
Then $1\le j\le D$ for large bases. Take $q$ with leading digit $j$, units digit one, and its $n$ intervening digits of total weight $\lfloor Dn/2\rfloor$. This gives $e+s(q)=d$ and $N=2P/D+O_{b,e}(1)$. All the indicated $X$ have $N$ digits.

There are $\gg_b b^n/\sqrt n$ choices for the middle digits. Indeed the distribution of a sum of uniform digits is symmetric and unimodal by induction. At each convolution the difference between adjacent values is a positive multiple of the difference of the two values entering and leaving a sliding sum, and the one nearer the center is larger or equal. Thus a central value is maximal. The variance is $O_b(n)$, so a fixed positive mass lies on $O_b(\sqrt n)$ values about the mean. This proves the count. Distinct $q$ give disjoint intervals, each with $\gg_b P^2$ integers. Since $b^k=b^5P^2$, their total size is $\gg_{b,e} b^N/\sqrt N$. This proves (3). $\square$

The [checks](verify_quadratic_windows.py) test the placement and counting formulas and compare the disjoint rows and their updates with ordinary river steps. They do not estimate a large-base cutoff.
