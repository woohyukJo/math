# A uniform fast passage table by changing weights at the first hit

**Status.** Hand proof candidate, with an explicit base range. We use no information about the distribution of the phases along long cycles. Fix $b\ge128$, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$ and any full nonzero cycle of stable residues modulo $D$ in doubling order. Put
$$
    A_{\min}=\lfloor3D/4\rfloor+4,\qquad
    A_{\max}=\lfloor39b/50\rfloor+1,\qquad
    j=\lceil 2b/25\rceil,\qquad d=\lceil43b/50\rceil,\qquad
                  \theta=j/b .
$$
In particular $A_{\min}\le A_{\max}$. We use large powers $S=b^n$ at this fixed base and $P=bS$. Consider the exact comparison at integer coefficient $a$,
$$
        x'=F(x)+a-s(t),\qquad x-t+a-1\equiv d_t\bmod D ,
                \qquad d_{t+1}\equiv2d_t\bmod D .                   \tag{1}
$$
Here $d_t$ runs on the chosen cycle. A path stops on a negative output when it is being used as a nonnegative comparison.

## 1. Three conclusions

* For any fixed $a\le A_{\max}$, on $[0,S]$ from any nonnegative entry of height at most $\theta P$, **no hit of $P$ by $dS/b$** is possible. The peak through $S$ is at most $(1+\theta)P$.
* From any clock in $[0,S]$ with entry height at most $\theta P/b^3$ and the same coefficient range, every first hit of $P$ by $S$ has bounded lead and overshoot. The bounds are independent of $n$.
* If $A_{\min}\le a\le A_{\max}$, from every nonnegative height at most $n^{12}$ at clock zero, one or two the first hit of $P$ occurs **strictly before** $S$ without a previous loss. The hit is
$$
                  x(S-\tau)=P+w,\qquad \tau\ge1,\quad w\ge0 .
$$
  There is one pair $(\tau,w)$ for each deadline tag $d_S$, independent of the entry and of all sufficiently large $n$.

Compared with [FastLines](FastLines.md), these assertions use a common interval of coefficients well above some of the first line coefficients. Above a first line coefficient the scaled record upper bound need not be the line itself. The new estimate uses a weak tilt before a hit and a stronger one **only on the excess** after the hit.

## 2. Two uniform choices of weight

Use [BernoulliLines](BernoulliLines.md) and put $r=e^{-\lambda}$, $L=\sum_{i=0}^{D}r^i$, $p=\log L/\lambda$. Write $V_\lambda$ for the cumulative digit mass. For every record limit $f$ at any integer $a$ on the chosen cycle we have
$$
   V_\lambda(f(t_2)/b)-V_\lambda(f(t_1)/b)
     \le r^{2-a}\big(V_\lambda(t_2)-V_\lambda(t_1)\big)
        \qquad\big(1+A_-\le p\le0.9 b^2\big),\qquad
                      A_-=\lceil D/2\rceil+3 .                     \tag{2}
$$
Indeed a line $(c,v)$ at $v\le0$ has $c\ge1-A_-$ by [SpeedB, Section 1](SpeedB.md), so $c+(1-v)p\ge2$. At $v=1$ we have $c\ge2$ by the hand estimate of [UniformSpeedGap](UniformSpeedGap.md) since $b\ge128$. For $v=2$ the proof of [FastLines, (4)](FastLines.md) gives
$$
      c/b^2>1-1/(b-1)-2/(b-2)-3D/b^2>0.95 .
$$
Here the exceptional mass in (5) there is less than $2/b$. At $v\ge3$ its estimate $c>b^v/2$ suffices. Thus $c+(1-v)p\ge2$ in every case. Apply (4) of BernoulliLines on the full cycle. This argument does not require the first line coefficients to agree on different rotation orbits.

Take two weights $\lambda_0,\lambda_1$ given by
$$
          p(\lambda_0)=0.9 b^2,\qquad \lambda_1=5.5/b .
$$
Both are allowed in (2). In fact $\lambda_0\le(10/9)\log b/b^2$. At the second weight,
$$
      L\ge b(1-e^{-5.5})/5.5,\qquad
      p(\lambda_1)\ge b\log\big(b(1-e^{-5.5})/5.5\big)/5.5
                            > b/2+4 .
$$
For the last strict inequality use $b\ge128$, $(1-e^{-5.5})/5.5>0.18$ and $\log(128\cdot0.18)>3$. The upper bound follows from $L\le b$.

## 3. Before and after the hit

Use $r=e^{-\lambda_0}$ before the first attainment of $P$. With positions divided by $S$, a hit from $x\le\theta P$ by clock $dS/b$ on unbounded orders would give, by (2),
$$
                       r^j-r^b\ \le\ r^{2-a}(1-r^d) .               \tag{3}
$$
This uses $V_{\lambda_0}(q/b)=(1-r^q)/(1-r^b)$ and the constant extensions of record paths. In fact the opposite strict inequality holds. Since $d<b-j$, comparison of $\sinh z/z$ at two positive arguments gives
$$
        \frac{1-r^d}{r^j-r^b}
             \le \frac d{b-j}
                    \exp\big(\lambda_0(b+j-d)/2\big).
$$
For $a\le A_{\max}$,
$$
 \begin{split}
 \frac d{b-j}&\le\frac{0.86+1/128}{0.92-1/128}<0.952,\\
 \lambda_0(a-2+(b+j-d)/2)
       &<\frac{10}{9}\frac{\log b}{b}\,(0.78+0.114)<0.039 .
 \end{split}
$$
Here $\log b/b$ is decreasing and $\log128<4.86$. Since $0.952/(1-0.039)<1$, (3) is impossible.

On an excess above $P$, before reaching $\theta P$ in the excess, the ordinary coefficient is now $a+1$ on the original clock. This is exact because the new inputs have the form $P+z$, $0\le z<P$. The phases with this adjusted coefficient still satisfy (1). Every fresh entry has height $O_b(n)$ since all inputs before a proposed violation are below $2P$. By the first bound all such excursions start after $dS/b$. Use $r=e^{-5.5/b}$ now. An excess reaching $\theta P$ would give
$$
                    1-r^j\le r^{d+1-a}(1-r^{b-d})                 \tag{4}
$$
by (2) on a last nonnegative portion. But $d+1-a\ge0.08b$ and $b-d\le0.14b$, so (4) would imply
$$
                     1\le e^{-0.44}(2-e^{-0.77})<1 .
$$
For example $e^{-0.44}<0.645$ and $e^{-0.77}>0.462$ by the alternating series through degrees four and seven. This proves the first claim by contradiction using unbounded orders in each case.

For the second claim apply the argument of [SpeedBRecords, Section 2](SpeedBRecords.md) at the present constants. Here are details for the exact comparison. Use cells of length $M=S/b^3$ and position width $bM$. At clock $iM$ use position pivot $ibM$. On its nonnegative excess before the next pivot the coefficient stays $a$ after removing the matching prefixes. On a later excess above $(i+1)bM$, the new prefix has weight $s(i+1)\le s(i)+1$. Up to a proposed excess $\theta bM$ the digits add exactly and the actual coefficient is at most $a+1$. Removing the clock prefix rotates the phase and changing the coefficient preserves the phase equation. The proof of (4) applies at this smaller or equal coefficient. Thus for each successive cell the peak is at most $(i+1+\theta)bM$, using initial excess at most $\theta bM$ or a fresh crossing of size $O_b(n)$. This argument holds through all $b^3$ cells, with the exponents large after fixing the base.

At $I_q=qS/b$, $Y_q=qS$, $1\le q\le b$, the first attainment of $Y_q$ by its clock must lie in $[I_q-M,I_q]$. Indeed all earlier cells before this last one have peak strictly below $Y_q$. The time prefix on the final interval has sum $q-1+2D$. The spatial prefix at $Y_q$ has sum at most $q$. Hence on every excess above $Y_q$ the unrestricted upper coefficient after these translations is at most $a+1-2D\le-A_-$. The new entries are $O_b(n)$, so by SpeedB the excess at $I_q$ is $O_b(n)$ if present. On the last nonnegative portion over $Y_{b-1}$ through the first hit of $P$ one may remove $Y_{b-1},I_{b-1}$ with the same hit pair on the smaller target. Its entry of size $O_b(n)$ fits the allowance $\theta(P/b)/b^3$ for large $n$. Inclusion of the hit pairs at consecutive orders proves boundedness.

## 4. Getting a strictly positive lead

We prove the lower assertion for targets $Y=q b^k$ with $1\le q\le b$, $k$ sufficiently large, and clock $T=Y/b$. It holds from clocks zero, one or two with arbitrary nonnegative height below the target. The proof reduces the number of required final phase occurrences.

Put $\delta=b-a$ and use the integer count
$$
           x(t)=bt+\delta+d_t+D m_t,\qquad
                       k_t=\lfloor(\delta+d_t-m_t)/b\rfloor .
$$
At entry $m_t\ge-3$ by $a>3D/4+3$. When $x(t)<bt$ and $m_t\ge-3$, one has $k_t\le\lfloor2d_t/D\rfloor$, and $\lfloor x(t)/b\rfloor=t+m_t+k_t\le t$. Thus $m_{t+1}\ge m_t$ by [TwoStates, (5)](TwoStates.md). When $x(t)\ge bt$ and its quotient by $b$ equals $t$, the next output is at least $bt+a$, preserving $m_{t+1}\ge-3$.

We justify the other case, including arbitrarily high carries. Use the argument of [FastBarrier, Sections 1–2](FastBarrier.md) at the following bounds. Let $V$ be the next multiple of $b^l$ after $bt$ at the highest differing place $l$ of $x(t),bt$. Then $V\le x(t)<Y$, $\nu_b(V)=l$, and $t<V/b$. Also $Y-V\ge b^l$, since both $Y$ and $bt$ are below or at the given upper power and $Y$ is a multiple of $b^l$. A fall from $x(t)\ge V$ to below $V$ has deficit $z=V-1-x(t+1)$ at most
$$
                      D(l-1)-2-a .
$$
This needs $l\ge2$. Until $V/b$ or a return its upper recurrence is $z'\le F(z)-D-a-s(V/b-1-t')$ at input clock $t'$. Put $K=Dl$.

* For $l\le b/2$, $s(z)\le D+\lfloor b/2\rfloor<D+a$ on $0\le z\le K$. The deficit cannot increase and a remaining deficit at clock $V/b$ gives
$$
                  x(V/b+1)-V=K+a-2-F(z)\ge 2a-\lfloor b/2\rfloor>0.
$$
* For $l>b/2$ the peak from floor $K$ is at most $1.65K$. To see this take $j'=\lceil\log_b K\rceil$ and $W=b^{j'-1}$. If $K<2W$ round up to a multiple of $W/b$ and otherwise to a multiple of $W$, calling the result $Z$. In either case $K\le Z\le1.5K$ and $s(Z)\le D+1$. The excess over $Z$ has upper coefficient at most $1-a$ and crossing size at most $D(j'+1)$. For $j'\le6$ the ceiling $8b+\lfloor b/2\rfloor$ works. Below $8b$ use $F(z)\le8b-1+D+7$, and in the remaining part of the ceiling the digit sum is at most $8+b/2$. The ceiling is below $0.15K$ for $b\ge128$, $l>b/2$. For $j'\ge7$ the bound $3bD(j'+1)<0.15K$ follows from SpeedB and $K>b^{j'-1}$. This proves the peak estimate.

  The digit sum on this larger floor is at most $0.08K$, since $1.65Dl+1<b^{\lfloor0.08l\rfloor}$ for $l>b/2$, $b\ge128$. For example $\lfloor0.08l\rfloor\ge0.06l$ for $l\ge64$ and $2bl<b^{0.06l}$ there, by increasing $l$ and $b$ from $64,128$. Thus if $x(V/b+1)-V=K+a-2-F(z)$ is negative, the new deficit is at most $0.73K$. At the next step the output above $V$ is at least $K+a-3-0.81K>2b$.

These bounds are strictly inside the complementary chart below $V$ and preserve positivity. A return by $V/b$ restores the line. A nonnegative excess at $V/b+1$ restores $m\ge-3$, and the second recovery clock when needed restores the line. All recovery clocks precede $T$. The count bound suffices for positivity beyond the first few inputs, where positivity follows from $a>4$. A recovery cannot be in progress on the last $b-3$ inputs because $T-V/b\ge b^{l-1}$ for $l\ge2$.

Suppose the target has not been reached at or before $T-1$. On the last inputs $T-b+4\le t\le T-2$ both $t$ and $\lfloor x(t)/b\rfloor$ are in $[T-b,T)$ by $m_t\ge-3$. Their digit sums differ by $m_t+k_t$. Thus
$$
              m_{t+1}=m_t+\lfloor2d_t/D\rfloor-k_t .
$$
This is nondecreasing, and strictly increasing whenever $D/2\le d_t<3D/4$, since $\delta+3D/4+3<b$. Every string of $R=2\lceil\log_2 b\rceil+2$ consecutive phases contains one such value, by the binary word $10$ argument of [SpeedB, Section 3](SpeedB.md). There is room for four disjoint strings because $4R\le b-5$ for $b\ge128$. We obtain $m_{T-1}\ge1$ and
$$
                   x(T-1)\ge Y-a+d_{T-1}+D\ge Y ,
$$
a contradiction. This proves strict passage.

## 5. Stabilizing the table

Apply Section 4 at the coarse levels $Y_q$ of Section 3. At $I_q$, $1\le q<b$, if the path is now below $Y_q$, its deficit is at most $D(n-1)+o_b(n)$. Indeed a fresh fall has deficit at most $D(n-1)+O_b(1)$ there and the decreasing-clock upper coefficient before the cut is $-a-D$ by the last interval calculation in [SpeedBRecords, (4)](SpeedBRecords.md). Use [AnyStride, (2)](AnyStride.md). On the next two clocks below the pivot the deficit loses $Dn-O_b(\log n)$ per step while needed. Thus a nonnegative excess of size $O_b(n)$ starts at local clock zero, one or two. Its initial height fits $(n-1)^{12}$. By Section 4 it remains nonnegative to the next hit. The upper estimates in Section 3 exclude any earlier hit of that next target.

In particular both the terminal pair and its preceding pair at $Y_{b-1}$ project to the same type of list at order $n-1$, using the cuts $I_{b-1},I_{b-2}$. The lists of pairs stabilize by inclusion. The deterministic transfer [SupportedRecords, (8)](SupportedRecords.md) with $v=1$ acts by a permutation on the stabilized list, since all pairs have predecessors and the same deficit bounds justify its chart. Each deadline tag occurs by taking a bounded clock-zero start in the required residue. There is at most one pair per tag by the two positive-lead collisions in Section 5 of SupportedRecords, which use just the permutations. This completes the proof. $\square$

The [checks](verify_fast_band.py) test the real constants by rational bounds, the integer count, high-carry recovery and the last phase windows. The physical application is [BandRows](../rivers/BandRows.md).
