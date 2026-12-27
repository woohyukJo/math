# A discrepancy of at most one between harmonic thresholds

Use [HarmonicRuns](HarmonicRuns.md) and [HarmonicHolds](HarmonicHolds.md). Put
$$
 D=b-1,\quad s=s_b,\quad P=b^h,\quad Q=P/b,\quad R=Q/b,\qquad
 K=(\Xi+\Lambda)b/\log b,\qquad H_k=\sum_{r=1}^k1/r .
$$
The mean distance to an integer on the full nonzero negative stable cycle stays bounded away from zero. In particular $K\asymp b/\log b$, $C-a_0=o(K)$, where $C$ is the raised coefficient of [RaisedCoefficient](RaisedCoefficient.md). Fix an integer $k\ge1$ and a compact interval $I\subset(H_k,H_{k+1})$. All conclusions apply for sufficiently large bases and then all sufficiently large heights at the given base. Normalized errors have the same order of limits.

Here are two integer consequences of the passage law. **Both allow the entire separating interval** of HarmonicHolds, with no restriction on the density of the heights.

* In a sequence of $N$ consecutive physical blocks of length $P^2$ with local drifts $P-Dh-C-j$, let $j$ decrease by one per block and keep $j/K\in I$. Start on the given label in the first block with a stable phase and any offset in $[0,P+Dh+O_b(1)]$. The number of steps through the first exit from the last block is
$$
                  N(P+k+1)-e,\qquad e\in\{0,1\}.                    \tag{1}
$$
  The error comes from at most one block. The first offset in the block following any such shorter crossing is $O(KQ)$.
* Within a **single** exceptional block $C+j$ of HarmonicRuns, take consecutive cuts $uQ,\ldots,(u+N)Q$ before the hold. Assume $(j-v)/K$ stays in a compact subinterval of $(1/(k+1),1/k)$ for $u\le v\le u+N$ in the range of (2) of that note. Write $y(t)$ for the actual depth there. Then
$$
 \boxed{\quad
 \left\lfloor\frac{y((u+N)Q)}Q\right\rfloor-
 \left\lfloor\frac{y(uQ)}Q\right\rfloor=(k+1)N-e,\qquad e\in\{0,1\}.
 \quad}                                                            \tag{2}
$$
  Again at most one increment is short. In particular (2) is valid for $N=1$ as well as for $N$ of order $K$. The coefficient $C+j$ is the same throughout (2). There is no subtraction of two asymptotic estimates with an error of order $o(K)$.

## 1. Two conventions at a crossing

Write $B=b^n$, $V=B/b$, $H=Dn$. Take an integer $J$ with $X=J/K\in I$. Start at $y(0)=x$ in $[0,B)$, or at a signed input $-H-O_b(1)\le x<0$, with $x+C+J-1$ in the prescribed stable cycle. Compare two ways of removing $B$ at a crossing. In each convention, let $r$ count the crossings so far.

1. In the physical block at scale $B$, use the rule in HarmonicHolds with $A=C+J$. A crossing holds the clock and increases $r$ by one. The coefficient stays at $A$.
2. In the comparison in which every step advances the clock, use
$$
     Y(0)=JB+x,\qquad
     Y(t+1)=Y(t)+S_n(Y(t))+C-s(t),\qquad
     S_n(Y)=s(Y\bmod B)+\lfloor Y/B\rfloor .                       \tag{3}
$$
   Take $y=Y-(J+r)B$. At the next first attainment of $y\ge B$ remove $B$ and increase $r$. A fall below $y=0$ never decreases $r$. In these coordinates the update before removal uses $S_n(y)+A+r-s(t)$ as the increment. This follows from $S_n(Y+lB)=S_n(Y)+l$ for every integer $l$.

In the first case stop at the first physical exit. In the second stop at clock $B$. The normalized phases double on each step, since $B\equiv1\bmod D$. In the second case the phase is $y-t+A+r-1$, including the change of coefficient on a crossing. Until the first crossing an initial negative input recovers by clock two with height $O_b(n)$, since the gain while still negative at these clocks is $H-O_b(1+\log n)$. Each new negative excursion after recovery has magnitude at most $H+o_n(n)$. For the second convention this follows by complementing the clock up to $B$ on $d=-1-y\ge0$,
$$
                    d'=d+s(d)+1-A-r-s(B-1-t).
$$
The entry deficit is at most $H+O_b(1)$ and the fixed-base estimate of [AnyStride](../comparison/AnyStride.md) applies. The first convention uses the negative rule of HarmonicHolds. Each new nonnegative portion starts at $O_b(n)$, except for a possibly larger original input. We only need $r\le k+2$, which will justify all these bounds by first crossing.

Use $t_r$ for the clock immediately after the $r$th removal. In the physical case this is the held input clock. In the other case it is one more than the input clock. Set $u=\max(0,x)/(KV)$ and
$$
             \rho=\Phi(X+u),\qquad X'=X-\rho ,
$$
where $\Phi$ is the function of [HarmonicBound](../comparison/HarmonicBound.md). The first crossing has $t_1/(KV)=\rho+o(1)$, also for $u\to\infty$, by [HarmonicPassage](../comparison/HarmonicPassage.md) and the large-entry argument of HarmonicHolds, Section 2.

We recall what is needed from the subsequent crossings. For $t_r=O(KV)$ put $m=\lfloor t_r/V\rfloor$ and $w=X-t_r/(KV)$. Removing the clock prefix $mV$ gives coefficient $A-m$ or $A+r-m$. Thus its normalized excess over $a_0$ is $w+o(1)$ in both cases. The following consequences hold.

* For $w$ separated above one the duration to the next crossing is $KV(\Phi(w)+o(1))$. The upper estimate on time starts at $(m+1)V$ with a signed recovery if necessary. The lower estimate removes $mV$ on a fresh nonnegative portion. This is (6) of HarmonicHolds. The bounded change by $r$ preserves the margins, the normalized phase condition and the use of the signed rule in HarmonicPassage.
* For $w$ in a compact subinterval of $(0,1)$ and $t_r\gg KV$, there is no further crossing and
$$
                  B-(m+1)V-O_b(n)\le y(B)\le B-mV+O_b(n).         \tag{4}
$$
  The lower bound uses only that the coefficient after removing $(m+1)V$ is at least $C$ and within the range of the simple-target argument. Thus the lower bound still holds when $w=1+o(1)$ **provided there is no further crossing**. The proof of (7) of HarmonicHolds uses the nonnegative rule up to the next target, the deficit estimate above, and the lower comparison on recovery. In (3) all three apply with coefficient $A+r$. For the upper bound in (4) use the speed-one criterion of HarmonicRuns and [LogarithmicError](../comparison/LogarithmicError.md) after removing $mV$. The shifted comparison through clock $B-mV$ cannot reach $B$, since $m\gg K$. A physical exit at clock $B-1$ instead of $B$ would require a negative depth there. One more formal signed step would still have magnitude $O_b(n)$, contrary to the lower bound.

## 2. The missing boundary case

We claim that the number of removals in either convention is $k$ or $k+1$. With exactly $k$, the final depth belongs to $[B-O(KV),B)$. With $k+1$ it is below $B-c_I KV$ for some $c_I>0$, and can be negative only by $O_b(n)$. In the latter case the bound refers to the stopping clock, including an earlier physical exit.

For a proof by subsequences let $X$ and $X'$ converge, using the same symbols for their limits in this paragraph. Put $\lambda=(k+1)(X-H_k)$. Then
$$
             H_{k-1}+\lambda/k\le X'\le H_k+\lambda/(k+1).
$$
Off $H_k$ use the identity
$$
    H_l+\frac{\theta}{l+1}-\Phi\left(H_l+\frac{\theta}{l+1}\right)
                  =H_{l-1}+\frac{\theta}{l}\qquad(0\le\theta\le1).
$$
If $X'=H_{k-1}+\theta/k$ with $0<\theta<1$, there are $k$ removals. If $X'=H_k+\theta/(k+1)$ with $0<\theta<1$, there are $k+1$. Both end with $w=\theta+o(1)$ at positive normalized time $X-\theta+o(1)\ge\min I-1+o(1)$. Apply (4). In particular, for $x\ge B/2$ we always have $u\to\infty$, $X'=X$ and **$k+1$ removals with final depth $B-O(KV)$**.

It remains to let $X'=H_k$. There are $k$ guaranteed removals, with
$$
                 t_k/(KV)=X-1+o(1),\qquad w=1+o(1).
$$
Indeed every earlier residual used to obtain the $k$th is separated above one. Without a further removal the lower half of (4) applies. If there is another one, the time lower bound of HarmonicBound from a fresh entry on the clock shifted by $\lfloor t_k/V\rfloor V$ gives
$$
                        t_{k+1}\ge (X-o(1))KV .                    \tag{5}
$$
The extension of $\Phi$ by one on $[0,1]$ is continuous at one. Thus no time **upper** bound at the change of speed is needed.

For this last alternative return to the actual $X=J/K$ and put $p=\lfloor (X-1/4)K\rfloor$. The last removal in (5) cannot precede $pV$. On any subsequent nonnegative portion starting at that reset or later, remove $pV$ from time. The new coefficient is $C+J-p$ or $C+J+k+1-p$, with normalized increment $1/4+o(1)$ over $a_0$. The speed-one upper argument of (4) gives peak at most
$$
                              B-pV+O_b(n).
$$
This precludes a $(k+2)$nd removal and proves the claimed margin. The estimates are uniform by the subsequence argument. In particular the bounds permit $k+1$ removals with a final depth far below $B$.

## 3. Crossing times of physical blocks

Take $B=P$. The physical coordinate is $(t+1)P-1-y$. It cannot exit by clock $P-2$ because $-y=O_b(h)$ when $y<0$. At clock $P-1$ it exits only with negative depth, at offset $O_b(h)$. In all other cases the exit is on the ordinary advance to $P$. Therefore with $k$ removals the step count is $P+k$ and the offset is $O(KQ)$, by Section 2. With $k+1$ removals the count is $P+k+1$ or, at the earlier exit, $P+k$. In the latter case the offset is again $O(KQ)$. A hold cannot itself make an exit from a nonnegative input at clock $P-1$, since the reset is nonnegative.

Every exit offset is at most $P+Dh+O_b(1)$ by the digit length of the last input. Whenever the count is $P+k$, the next block starts below $P/3$ for large bases. This small-offset range is invariant through the stretch, since its initial depth exceeds $P/2$ and Section 2 gives $k+1$ removals and an offset $O(KQ)$ on the normal advance to $P$. This proves (1). In particular, if two paths starting in the first block meet **at their respective first exits from the stretch**, their initial shifted residues modulo the odd part of $D$ can differ by at most one doubling in either direction.

## 4. Cell indices before the first hold

For (3) write $Z=JB+x$ with $0\le x<B$ and define $G(Z)=Y(B)-B$. With $r$ removals the output is
$$
                           G(Z)=(J+r-1)B+y(B).
$$
For $r=k$ its index $\lfloor G(Z)/B\rfloor$ is $J+k-1$ and its remainder exceeds $B/2$. For $r=k+1$ the index is $J+k$ or, for a negative final depth, $J+k-1$ with remainder again above $B/2$. For every input with $x\ge B/2$ the index is $J+k$ and the new remainder is again at least $B/2$. Thus for a string of iterations with input indices in $KI$ there is at most one increment $k-1$ and the others are exactly $k$.

To apply this at the smaller scale set $B=Q$ and define
$$
                         Z_v=y(vQ)+(j-v)Q .
$$
On the inputs of the segment from $vQ$ through $(v+1)Q-1$ of (2), the physical depth is in $[0,P)$. This is the positive part before the hold of HarmonicRuns. Hence $s(y)=S_{h-1}(y)$ and $s(vQ+t)=v+s(t)$ for $0\le t<Q$. Adding $(j-v)Q$ in space gives exactly (3) until the end of this segment, and changing $v$ then subtracts $Q$. We have
$$
            Z_{v+1}=G(Z_v),\qquad
            J_v=\lfloor Z_v/Q\rfloor=\lfloor y(vQ)/Q\rfloor+j-v .
$$
The normalized phase of $Z_v$ is the physical depth phase at this cut. With $z=(j-v)/K$, the coarse estimate of HarmonicRuns gives
$$
                        J_v/K=1+H_k-kz+o(1).
$$
This lies in a compact subinterval of $(H_k,H_{k+1})$, enlarging the image of the specified $z$ interval slightly. Applying the index rule and restoring the subtracted $Q$ per segment proves (2).

The [checks](verify_harmonic_steps.py) test the signed coordinates, the boundary calculation, the rare short increment in the abstract transition rule, and the smaller-scale translation. They give no numerical cutoff for the large-base estimates.
