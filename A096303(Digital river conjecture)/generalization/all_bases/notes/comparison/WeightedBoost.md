# Forcing any fixed multiple of speed $b$ below order $b^2$

Let $b$ be a sufficiently large integer, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$. There is no restriction on the phase. Constants in this note are absolute except where dependence is indicated.

**Theorem.** For every fixed $M>1$ there is a constant $C_M$ such that, for sufficiently large $b$ depending on $M$, the ordinary lower comparison
$$
                       x(t+1)\ge F(x(t))+a-s(t),
                  \qquad a\ge C_M b^2/\log b                         \tag{1}
$$
from any nonnegative input at clock zero reaches $P=b^h$ by clock $P/(Mb)$ without a preceding negative output, for $h\ge2$. We allow integer steps and integer coefficients. Section 8 gives a version for a single digit times a power, including a bounded starting delay.

The gain compared with a direct use of speed $b^2$ is the logarithmic saving in the coefficient for this shorter task. The application is to the large carry in [QuantitativeImages](QuantitativeImages.md). The argument uses weighted displacement over one whole period. The weight includes several digits of the **fractional part** of the position, so a period can start in the interior of a spatial interval. A positive second derivative in the exponent pays for changes of coefficient between smaller periods. To prove there are enough such changes we use congruence modulo $D$, even when the speed is very close to $b$.

## 1. An induction statement

For any integer $h\ge1$ and $P=b^h$, write
$$
       S_h(x)=s(x\bmod P)+\lfloor x/P\rfloor\quad (x\in\mathbb Z),
                           \qquad Q=P/b.
$$
We allow the extended comparison
$$
      x(t+1)\ge x(t)+S_h(x(t))+a-s(t),
             \qquad 0\le t<Q,\qquad 0\le x(0)<P.                     \tag{2}
$$
The position can be negative. Put $y(t)=x(t)/P$.

Use the following parameters, with natural logarithms:
$$
 \begin{split}
   \tau&=(\log b)/10000,\quad
   A=\lfloor b^2/\log b\rfloor+1/2,\quad z=(a-A)/b^2,\\
   \psi(a)&=\tau(z+z^2/200),\quad G=G(a)=e^{\psi(a)},\\
   \lambda&=\psi'(a)=\tau(1+z/100)/b^2,\qquad
                  \kappa=\psi''(a)=\tau/(100b^4).
 \end{split}
$$
We work on the integer coefficients in
$$
                        A-50b\le a\le20b^2+50b .                    \tag{3}
$$
In particular $1/2\le G\le b^{0.003}$, $\lambda\asymp\tau/b^2$ and $\kappa b^2\asymp\lambda$.

For $l\ge1$ define
$$
 \begin{split}
  \mu(\lambda)&=\frac1b\sum_{j=0}^{b-1}e^{-\lambda j},\\
  \rho_{\lambda,l}(y)
      &=\frac{\exp(-\lambda S_l(\lfloor b^l y\rfloor))}
                  {\mu(\lambda)^l},\qquad
  V_{\lambda,l}(y)=\int_0^y\rho_{\lambda,l}(v)\,dv .
 \end{split}                                                       \tag{4}
$$
Fix $K=60$, abbreviate $V_\lambda=V_{\lambda,K}$, and use $\Delta$ for an endpoint difference over the specified interval. We will prove, simultaneously on (3),
$$
                      \boxed{\ \Delta V_\lambda
                     =V_\lambda(y(Q))-V_\lambda(y(0))\ge G .\ }     \tag{5}
$$

Here are some elementary estimates. On every integer interval $[i,i+1]$ the integral of $\rho_{\lambda,l}$ is $e^{-\lambda i}$. In particular for $0\le y<1$,
$$
                 V_\lambda(y+1)-V_\lambda(y)
                        =1-(1-e^{-\lambda})V_\lambda(y).            \tag{6}
$$
Uniformly for $l\le K+22$ and $-2\le y\le 2b$, the densities are $1+O(\lambda b)$. For $0\le k\le22$ the primitives at $K$ and $K+k$ agree at every multiple of $b^{-K}$ by normalization of the extra digits, so differ by $O(b^{-K})$ on this range. All estimates on the derivatives below are with respect to $\lambda$, and apply also to the values of the parameter between any two choices from (3).

## 2. Controlling returns below a level

For $h\le300$ the result follows directly. All gains from nonnegative inputs are at least $a-300D$, so the final normalized height is at least $(a-300D)/b\gg b^{1/2}$. The integral up to $b^{1/2}$ already suffices. In the induction step let $h>300$ and suppose (5) fails. The endpoint is then at most $2G+2$ by (4).

We claim the following coarse bounds:
$$
 -b^{-80}\le y(t)\le 4G+10,\qquad
                  y(t')\ge y(t)-b^{-80}\quad(t\le t'\le Q).         \tag{7}
$$
Use nonnegative pivots $Y$ on the grid of spacing $H=P/b^{90}$ up to $(4G+10)P$. At a fall below $Y$ the deficit $r=Y-1-x$ enters at most at $Dh$ by the digit bound on the clock. On continued inputs while $0\le r<H$,
$$
                 r'\le F(r)+89D+1-a-s(Q-1-t).
$$
Indeed $S_h(Y-1-r)\ge D(h-90)-1-s(r)$ by complementing the last $h-90$ digits, and $s(t)=D(h-1)-s(Q-1-t)$. The reverse coefficient is below $-\lceil D/2\rceil-3$. By [SpeedB, Section 1](SpeedB.md) the peak is at most $3bDh<H$, uniformly for $h>300$. This verifies the formula by first crossing, also for $Y=0$ with the signed digits. Thus all attained pivots are retained to within $H$ at every later clock. The bound on the endpoint precludes even reaching the largest pivot. Using the grid for each earlier position gives (7).

We also have a lower bound on **each** aligned clock interval $[jQ/N,(j+1)Q/N]$ for $N=b^k$, $0\le k\le22$. In units of $P/N$, write the advance as $Z$. Then
$$
                              Z\ge1-b^{-40}.                         \tag{8}
$$
At the first input round the position down to a multiple $Y$ of $P/(Nb^{48})$. Until reaching $Y+P/N$ the excess $u=x-Y\ge0$ has the ordinary lower rule on the local clock with coefficient at least
$$
                            a-D(48+k)-1 .
$$
The last $h-k-48$ digits are preserved by the translation, the omitted digits of $u<P/N$ sum to at most $48D$, and the signed prefix contributes at least $-1$ by (7). The clock prefix has digit sum at most $kD$. Now [SpeedB, Section 2](SpeedB.md) from clock zero maintains nonnegativity to the hit and leaves a deficit less than $8b$ at the deadline if the hit has not occurred. The proof there uses only its explicit barrier and the recovery inequalities through this clock, whose order requirements hold since $h-k>270$. If there was an earlier hit, (7) applies. Rounding and both possible errors are absorbed by (8).

For $a\le\lfloor A\rfloor-1$, $G\le e^{-3\lambda/2}$ by convexity of $\psi$ and the distance to $A$. By (6) and (8) at $k=0$ we already have (5). For $a\ge20b^2$, apply the speed-$b^2$ argument of [QuantitativeImages, Section 1](QuantitativeImages.md) to target $bP$. It uses only the ordinary digits below $bP$ and reaches it by $Q$ from this input. For clarity, the proof with its explicit coefficient condition works also at the finite orders here. If a checkpoint is lost at a carry of order $l$, then $l\ge10b$ and the recovery at its deadline plus at most $O(1)$ steps fits before the final deadline. If there is no such loss the line $x(t)\ge b^2t$ suffices. Below $bP$ the digits in (2) are ordinary on nonnegative inputs. This contradicts (7). In the rest of the proof
$$
                      \lfloor A\rfloor\le a<20b^2 .                 \tag{9}
$$

## 3. Subdivision only at a carry

Use the primary grid of depth ten, with $N_0=b^{10}$. A cell of depth $k$ is a clock interval as in (8), with $N=b^k$. Write $y_0,y_1$ for its two positions in units of $P$, $Z=N(y_1-y_0)$, and set
$$
   q=\lfloor N y_0\rfloor,\qquad
   p=S_k(q),\qquad d=p-s(j),\qquad
   w=\frac{e^{-\lambda s(j)}}{\mu(\lambda)^k},\qquad
   w'=\frac{e^{-\lambda p}}{\mu(\lambda)^k}.
$$
Here $w'=w e^{-\lambda d}$ and both weights equal $1+O(\lambda b)$. From (7), $|d|\le24b$ for large $b$.

Classify cells in this order.

1. If $Z>2G$, retain it as a fast cell.
2. If $\lfloor Ny(t)/b\rfloor$ is constant on the cell, including its endpoints, retain it as a regular cell.
3. Otherwise divide it into its $b$ children, unless $k=22$, in which case leave it unresolved.

At every fixed depth the starting and ending positions in units of $P/N$ increase by at least $1-b^{-40}$ on the full grid, by (8). A change of the displayed floor involves a multiple of $b$ between the two endpoint positions in those units, with allowance $N b^{-80}$ on both sides by (7). For each multiple this can occur in at most three intervals by (8). Hence at most $O(1+G N_0/b)$ primary cells require subdivision. Within a subdivided cell the full range of the positions at its child grid in units of the child width is at most $2bG+2$ by (7), so at most $O(1+G)$ children themselves need division or are left unresolved. Thus the total relative lengths $1/N$ of nonprimary leaves and unresolved leaves, respectively, are
$$
                        O((1+G)/b),\qquad O(b^{-12}).                \tag{10}
$$
For the latter, the depth-22 bound is $O(((1+G)/b)^{13})$ and $G\le b^{0.003}$. The sum of $w/N$ over all leaves is one since the extra digit weights average to one.

On a regular cell use $\zeta=Ny-q$ and time beginning at $jQ/N$. Since the higher spatial prefix is constant, the exact digit identity and its weight version are
$$
 \begin{split}
   S_h(x)&=p+S_{h-k}(x-qP/N),\\
   \Delta V_{\lambda,K+k}(y)&=(w'/N)\Delta V_\lambda(\zeta).
 \end{split}                                                       \tag{11}
$$
Indeed writing $l=\lfloor Ny\rfloor-q$, we have $S_k(q+l)=p+l$ throughout the spatial interval. This also proves the weight identity between the endpoints by integration, irrespective of small reversals of the trajectory. The translated coefficient is $a+d$, in (3) by (9). Its initial normalized height is in $[0,1)$. The induction hypothesis is
$$
                  \Delta V_{\lambda+\kappa d}(\zeta)\ge G(a+d).
$$
The exponential calculation is exact:
$$
                  w'G(a+d)=wG\exp(\kappa d^2/2).                     \tag{12}
$$

## 4. Summing the changes of weight

Use the sums
$$
     E=\sum_{\rm regular} d^2/N,\qquad
     W=\sum_{\rm fast} Z/N .
$$
We show that failure of (5) implies
$$
            E\ll b(1+G)^2,\qquad
            W\ll\kappa b(1+G)^2,\qquad
                    \Delta V_\lambda\ge G-O(\kappa b(1+G)^2).         \tag{13}
$$
In this section $\Delta V_\lambda$ without cell coordinates refers to the full period.

The change to $K+k$ digits in (11) costs $O(b^{22-K})$ in the sum. On a fast cell the actual contribution in $V_\lambda$ is at least $(wG+Z/4)/N$ by the bounds on the density and $Z>2G$. The unresolved cells have nonnegative contribution, and dropping their share of $G$ costs $O(G b^{-12})$. For a regular cell the main term in (12) is at least $wG+(G\kappa/3)d^2$ before division by $N$. The only remaining issue is the parameter change between (11) and (12).

Set $\phi(x)=\partial_\lambda V_\lambda(\{x\})$. Its absolute value is $O(b)$, and it is periodic and Lipschitz with constant $O(b)$ since $V_\lambda(1)=1$. On $[0,2G+1]$,
$$
         \partial_\lambda V_\lambda(x)=\phi(x)+O((1+G)^2),
          \qquad |\partial^2_\lambda V_\lambda(x)|\ll b^2 .
$$
To verify this, differentiate the density on the unit interval, where the first and second derivatives are $O(b)$ and $O(b^2)$. Each complete unit interval contributes $e^{-\lambda l}$ to the primitive for its integer index $l$, giving derivative sums $O((1+G)^2)$ and $O((1+G)^3)$. On the last fractional interval replacing $e^{-\lambda l}\phi(x)$ by $\phi(x)$ costs $O(\lambda b(1+G))$. These estimates are uniform also at the intermediate parameters for Taylor's theorem. Hence
$$
 \Delta V_{\lambda+\kappa d}(\zeta)-\Delta V_\lambda(\zeta)
   =\kappa d\big(\phi(Ny_1)-\phi(Ny_0)\big)
      +O(\kappa |d|(1+G)^2+\kappa^2 d^2 b^2).                       \tag{14}
$$
The error terms of (14), summed with weights $w'/N$, are $O(\kappa b(1+G)^2+\kappa^2 b^4)$. The leading terms on nonprimary cells cost $O(\kappa b(1+G))$ by (10).

For the remaining leading terms, sum by parts on each string of regular primary cells. On the whole primary grid the total variation of $s(j)$ is $O(N_0)$. This holds by summing the changes of digits at each place, or since positive increments are at most one and the values are nonnegative. The total variation of $S_{10}(q)$ is $O((1+G)N_0)$. Indeed $q$ is nondecreasing by (8) and lies in $[-1,(4G+10)N_0]$. The positive increments of $S_{10}$ on the full integer interval are again at most one. Thus $w'd$ has total variation $O((1+G)N_0)$ over the grid, since $\lambda b=o(1)$. There are at most $O(1+(1+G)N_0/b+W N_0)$ strings, by the subdivision count and the cost of a primary fast cell. Using $\|\phi\|_\infty=O(b)$, $|w'd|=O(b)$, the summed leading terms have absolute value
$$
                        O\big(\kappa b(1+G)+\kappa b^2 W\big).
$$
Combining all contributions gives absolute constants $c,C>0$ with
$$
        \Delta V_\lambda\ge G+c(G\kappa E+ W)-C\kappa b(1+G)^2 .
$$
We used $\kappa b^2=o(1)$ and $\kappa^2 b^4=o(\kappa b)$. This proves (13).

## 5. Displacements on the primary grid

Write
$$
  Y_j=N_0\,y(jQ/N_0),\quad Z_j=Y_{j+1}-Y_j,\qquad
                                z_j=Y_j-j .
$$
Even for divided cells use the original endpoint positions here. On regular primary cells
$$
                         d\equiv\lfloor z_j\rfloor\pmod D .         \tag{15}
$$
We will count indices where $z_j$ is well inside a period of length $D$. For large $b$, if a forward step of size at most $2G$ intersects
$$
                     [lD+D/3,lD+2D/3],\qquad l\in\mathbb Z,
$$
its starting residue has distance at least $D/4$ from zero modulo $D$ up to rounding. Thus $|d|\ge b/5$ if the cell is regular.

First suppose $G-1\ge b^{-3/4}$. By (13) and the upper bound $1+O(\lambda b)$ on the density, $z_{N_0}-z_0\ge N_0(G-1)/2$. The total forward change of $z$ contributed by primary fast cells is at most $N_0 W$. In the divided primary cells it is at most $O(N_0(1+G)^2/b)$ by their number and their upper bound for $Z$. Together these are $o(N_0(G-1))$. The middle thirds in the net rise have combined length $\gg N_0(G-1)$ and each point in them must be traversed in a forward step. Thus there are at least a constant times $N_0(G-1)/G$ regular primary indices with $|d|\ge b/5$. This gives
$$
                         E\gg b^2(G-1)/G,
$$
contradicting (13), since $G\le b^{0.003}$.

## 6. Near a single spatial interval

It remains to treat $|G-1|\le b^{-3/4}$, since the only $G<1$ in (9) has $G=1-\lambda/2+o(\lambda)$. In this section put
$$
                  r=|G-1|+\lambda,\qquad M=r+\lambda b .
$$
By failure of (5), (6), and the lower bound on the density,
$$
             \sum_{\rm leaves}(Z-1)_+/N\ll r .                      \tag{16}
$$
In fact the total net displacement is at most $1+O(r)$ and each negative contribution to $Z-1$ is at most $b^{-40}$ by (8).

We need two refinements. First, using periodicity and the Lipschitz bound, the leading term of (14) has absolute value at most $C\kappa |d| b |Z-1|$. In the full sum use (16), $|d|\le24b$ and $\sum_{\rm regular}|d|/N\le\sqrt E$. The second-order errors are bounded by $O(\kappa^2 b^2 E)$. Thus the total **absolute** cost of all parameter changes, with weights $w'/N$, is
$$
                      O(\kappa(\sqrt E+b^2 r)+\kappa^2 b^2 E).
$$
By the same comparison with (12) as in Section 4, under failure this yields
$$
                 E\ll 1+b^2 r.                                    \tag{17}
$$
In particular this absolute error is $o(\lambda)$ uniformly, as $\lambda\asymp\kappa b^2$ and $r=o(1)$.

Second, for a sufficiently large constant $C_1$,
$$
     \sum_{j=0}^{N_0-1}(Z_j-1-C_1 M)_+=o(\lambda N_0).              \tag{18}
$$
Indeed by the density bound and $w=1+O(\lambda b)$, on every leaf the actual $V_\lambda$ increment multiplied by $N$ exceeds $wG$ by at least $\tfrac12(Z-1-C_1 M)$ when this last expression is positive. All shortfalls below $wG$, after division by $N$, sum to $o(\lambda)$ by the absolute error just proved, (10) and (12). Their total bounds the sum of the positive surpluses under failure. Averaging the resulting bound over the leaves in each primary cell proves (18).

Suppose
$$
                         z_{N_0}-z_0\ge c_1 r N_0                    \tag{19}
$$
for an absolute $c_1>0$. Each completely traversed middle third as in Section 5 gives a consecutive segment, from just before the last entry through its left endpoint until first reaching its right endpoint. More precisely use successive first passages of the right endpoints and in each case start at the last index strictly below the left endpoint before that first passage. We first remove thirds for which large jumps could cause an overlap of these segments.

Discard every third met by a step of size at least $D/20$. The number discarded is $o(\lambda N_0/D)$ by (18), since such a step of size $s$ meets $O(s/D)$ thirds. There remain $\gg rN_0/D$ whole thirds, and their consecutive segments are disjoint. Take only the thirds wholly inside the net rise, omitting its end periods. There are $O(rN_0/D)$ by (16). If $J$ is the total number of steps of these segments, (18) implies
$$
                              J\gg rN_0/M .
$$
Indeed the net rise on the segments is at least $D/3$ per segment and their combined forward change is at most $C_1 M J+o(\lambda N_0)$. Every starting value in a segment is within $D/20$ of that middle third. The number of divided primary cells in the segments is at most
$$
                        O\left(\frac{rN_0}{b}
                               +\frac{J+rN_0}{b}\right)=o(J).
$$
For the first term charge a constant per segment. For the second use the count of spatial multiples of $b$ from Section 3 on each segment, with total increase of $Y_j$ bounded by $J+O(rN_0)$ from (16). The primary fast cells number $O(WN_0)=o(J)$ by (13). Thus (15) gives
$$
                             E\gg b^2 r/M ,
$$
which contradicts (17), since $M=o(1)$ and $r/M\ge1/(b+1)$.

When $G>1$ in (9), $G-1\ge\lambda/3$ by the half-integer choice of $A$. Then (13) and (6) imply (19) by the upper bound on the density. When $a=\lfloor A\rfloor$ and $y(0)\ge2/3$, (6) gives unit gain at most $1-(2/3-o(1))\lambda$, whereas (13) gives gain at least $1-(1/2+o(1))\lambda$. This again implies (19). When $a=\lfloor A\rfloor$ and $y(0)\le1/3$, the elementary unit gain from (8) and (6) already contradicts failure.

## 7. The last starting interval

Take $a=\lfloor A\rfloor$ and $1/3\le y(0)\le2/3$. Now $r=O(\lambda)$ and we have
$$
                Y_j=N_0 y(0)+j+O(\lambda N_0)
$$
by (16) and (8). On the first $\lfloor N_0/4\rfloor$ primary cells put $q_j=\lfloor Y_j\rfloor$. We claim
$$
       \frac1{\lfloor N_0/4\rfloor}
        \sum_{j<\lfloor N_0/4\rfloor} (S_{10}(q_j)-s(j))\ge b/4 .     \tag{20}
$$
Both indices are between zero and $N_0-1$, and their leading digit difference is at least $b/3-O(1+\lambda b)$. The lower nine digits have mean difference $O(1+\lambda b)$. To verify the latter assertion, replace $q_j$ by $\lfloor Y_j+j b^{-40}\rfloor$. These integers strictly increase by (8), and each changes by at most one. The total variation bound of Section 4 shows that the mean cost of the replacements is $O(1)$, since no new integer index occurs twice. The increasing sequence has at most $O(\lambda N_0+1)$ holes in its span. Filling them costs $O(\lambda b+1)$ in the mean. On any consecutive interval of length comparable to $N_0$ the lower nine digits have their full-period mean up to $O(1)$ since their period is $N_0/b$ and their values are at most $9D$. This proves (20).

Deleting the fast and divided primary cells costs $o(b)$ in (20) by (13) and the count in Section 3. Hence $E\gg b^2$, contradicting (17). This finishes the proof of the induction. $\square$

## 8. From one period to early passage

We prove the promised stronger version. Use any integer $1\le k\le b$ and target $kP$, starting at a clock $i_0$ from zero through two with any nonnegative input. At a sufficiently large constant $C_M$ the hit occurs by $kQ/M$. For $2\le h\le300$ each step before the deadline on the ordinary rule gains at least $a-301D$, which gives this result directly. Suppose $h>300$. Nonnegativity until the first hit is guaranteed by SpeedB, part 1, with its own later deadline $kQ+1$. The same proof applies when $k=b$ by taking a power as the target.

Choose an integer $L_0\ge10M+20$ and a fixed constant $C>0$ large enough that
$$
         a'=\lfloor C b^2/\log b\rfloor
               \quad\text{satisfies (3) and}\quad G(a')>4L_0
$$
for all sufficiently large $b$. Indeed $\psi(a')\to (C-1)/10000$. Take $C_M=C+1$. Put $R=Q/b$ and use consecutive clock intervals of length $R$ beginning at $i_0$. Up to the deadline the digit sum of each starting clock $i_0+jR$ is at most $2D+2$ by $j\le b^2$.

At a starting clock with position $x_*$ below $kP$ use the spatial pivot $qQ$ with $q=\lfloor x_*/Q\rfloor$. Until reaching $(q+L_0)Q$ or the original target, the excess above the pivot, allowed to be signed, has the lower rule (2) at order $h-1$ with coefficient $a'$. Indeed for all such inputs
$$
         s(x)\ge s(x\bmod Q)
                 \ge S_{h-1}(x-qQ)-L_0 .
$$
The translated clock costs at most its own digit sum plus $2D+2$ by subadditivity. Thus (5) forces the indicated attainment on this interval. Otherwise the normalized position of the excess at its end is below $L_0$, contradicting the weight bound on $[0,L_0]$.

At the end of this interval any attained pivot $q'Q$ below $kP$ is retained to within $Q/2$. For a fall its deficit has floor $Dh$ and while continuing it has coefficient at most $D+1-a$ on the decreasing clock $P-1-t$, by complementing below $q'Q$ in the last $h-1$ digits and using $t<P$. Thus its peak is at most $3bDh<Q/2$ by SpeedB, Section 1. This holds until the original hit. So each interval gives a net gain of at least $(L_0-2)Q$ or the desired hit. At most $\lceil kb/(L_0-2)\rceil$ intervals are needed. Their total length plus $i_0$ is below $kQ/M$ for large $b$, proving (1) and its extension. $\square$

The [finite checks](verify_weighted_boost.py) test the translated signed rule, the weight identities across subdivision, the derivative bound, and both types of counting on finite grids. They do not determine a numerical cutoff on the base.
