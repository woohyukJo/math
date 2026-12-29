# Discrepancy on a cycle with a moving argument

**Status.** A hand estimate for any ordered phase list. The [finite calculation](BlockGrid.md) supplies its hypotheses in the long-period part of [AllPeriods22](../rivers/AllPeriods22.md).

For $b\ge128$ let $\alpha_i$ be a periodic list of real numbers modulo one, of period $\ell$. Put
$$
 F_i(z)=\alpha_i-\lfloor z+\alpha_i\rfloor=\{z+\alpha_i\}-z,
 \qquad f(z)=1/2-z.
$$
Time in this note advances by $1/b$ per input. A rotation of the list is allowed at the start. The order of the phases enters through the order of blocks on one fixed copy of the period. We only have to bound **one** period, even when a comparison is run for an arbitrarily long time.

## 1. Costs on a single block

Cut the period into successive nonempty blocks of lengths $n_j\le L$, and repeat these cuts on the whole line. For a block $I_j$ define
$$
 D_j(u)=\sum_{i\in I_j}\big(\{\alpha_i-u\}-1/2\big).
$$
Take upper bounds $d_j^+,d_j^-$ on $D_j,-D_j$ respectively, including both limits at jumps. They can be obtained by sorting the fractions. In a block of length $s$ write $\alpha_{(1)}\le\cdots\le\alpha_{(s)}$ and $a=\sum_i(\alpha_i-1/2)$ with the representatives in $[0,1)$. The exact two suprema are
$$
       a+\max_i(i-s\alpha_{(i)}),\qquad
           -a+\max_i(s\alpha_{(i)}-i+1).                            \tag{1}
$$
Indeed the function decreases with slope $-s$ between its upward jumps. Repetitions cause no problem since the first and last indices at a tied value give the two limits.

Let $z$ be $H$-Lipschitz in time and set $M=HL/(2b)$. On a full block, in units of steps, we have
$$
 -d_j^--n_j M\ \le\
   b\int_{I_j}\big(F_{\lfloor bt\rfloor}(z(t))-f(z(t))\big)\,dt
                                      \ \le\ d_j^++n_j M .           \tag{2}
$$
For the upper bound take $u=-\min z$ on the closed block. Monotonicity of $F_i$ bounds the sum by $D_j(u)$ plus $b\int(z-\min z)$. Distance to the point of minimum integrates to at most half the squared duration, which proves the assertion. For the lower bound take $u=-\max z$. In particular a bound on the signed sum in a small interval containing this particular $u$ suffices.

For a partial block of length $x$ in step units, the absolute error is at most $x/2$. Extend $z$ constantly on either missing piece. By (2) a second bound is $d+n_j M+(n_j-x)/2$, where $d$ bounds both signs on all blocks. The smaller bound is at most half their sum. Thus **all** partial blocks at the ends of any time interval together cost at most
$$
                             L/2+d+LM .                             \tag{3}
$$
The argument also covers a single partial block and nonintegral endpoints.

## 2. Restrictions between consecutive blocks

For either sign, allow a finite state $k$ on each block and write $d_j(k)$ for an upper bound on the signed value in that state. Impose any transition relation containing every possible transition of the actual states. Start with $v_0(k)=0$ and compute
$$
          v_{j+1}(k)=d_j(k)+\max_{h\to k}v_j(h).
$$
Here the initial relation must allow every initial state and every maximum in use must exist. A single state with unrestricted transition gives the ordinary partial sums. For $t$ blocks put $s_j=\sum_{h<j}n_h$ and choose a rate $r$ for this sign with $r\ell\ge\max_k v_t(k)$. Set
$$
  E=\max_{j,k}(v_j(k)-rs_j)-\min_{j,k}(v_j(k)-rs_j),
                       \qquad 0\le j\le t .                       \tag{4}
$$
On **any** interval of successive complete blocks the charge is at most $r$ times its length plus $E$. Within a period this follows by telescoping the defining inequalities on the actual path. If a period boundary intervenes, each whole period costs at most the rate times its length, even after freeing the initial state. After subtraction of the rate, the first suffix costs at most minus the minimum in (4), and the last prefix costs at most the maximum there. Their sum is again at most $E$.

Take the larger rate $r\ge0$ and the larger span $E$ of the two signs, after forming each span at its own rate. With
$$
             U=\frac{E+L/2+d+LM}{b},\qquad
             \Delta=r+M+U
$$
we have proved, for any initial rotation $l$ and any interval $I$ of duration $T$,
$$
 \boxed{\quad
  \left|\int_I(F_{\lfloor bt\rfloor+l}(z(t))-f(z(t)))\,dt\right|
                    \le(r+M)T+U .\quad}                             \tag{5}
$$
Rotating the list just changes the two ends of this decomposition. Both signs already include the limits at jumps. Hence the same bound holds on replacing every $\alpha_i$ by $-\alpha_i$, whenever the states and transition bounds are invariant under reflection as below. The sign is interchanged and the one-sided limit is reversed.

**An explicit choice of states.** Subdivide the $u$-circle into $K$ equal closed intervals. In cell $[k/K,(k+1)/K]$ of a block of length $s$, let $c_j$ count its phases less than $j/K$ and assume there are no phases at grid points. Use the bounds
$$
    d^+(k)=a+c_{k+1}-sk/K,\qquad
    d^-(k)=-a-c_k+s(k+1)/K .                                       \tag{6}
$$
Each bounds its own sign by the formula for $D_j$. Consecutive minima of $z$, and likewise consecutive maxima, differ by at most $HL/b$. Indeed points at the same proportional location in the two blocks have distance at most $L/b$. Assign the extrema to cells by the floor of their lifted coordinate times $K$. The cyclic distance of the cell indices is at most $\lceil KHL/b\rceil$. Reflection can equally use the reflected cells, since their endpoints are admitted. The bounds (6) for the reflected list then interchange exactly. For $d$ in (3) take the largest cell bound for either sign.

The gain in (4) is that the largest errors on two consecutive blocks can both enter the sum only if the corresponding values of $u$ are close enough.

## 3. Displacement with an affine reference

Let $G=Rf$ be the velocity of [RotationIteration](RotationIteration.md), and use the discrete rules (1) of [ClockMatching](ClockMatching.md). Take $|A|\le3.07$, $H=4.57$. If
$$
                 \eta_2\ge\Delta+53/b,\qquad \eta_2\le1,
$$
then the lower rule at $A-\eta_2$ and upper rule at $A+\eta_2$ give respectively
$$
 X_{Nb}-X_0\ge NG(A)-(1+U+21/b),\qquad
 X_{Nb}-X_0\le NG_-(A)+(1+U+21/b)                                 \tag{7}
$$
for every positive integer $N$.

Indeed interpolate $X$ linearly and take a reference $Y$ at $A$ from the same height. The unwrapped argument $\xi=A+t-Y$ has $|\xi'|\le1+|A+1/2|\le H$ by the differential inclusion. On an excursion where the adverse difference $Y-X$ is between $20/b$ and $w=21/b+U$, the sampled height $X_i$ is below $Y(t)$ because the step bound is $11/b$. Put $h=\lceil Y(t)\rceil-1$. The argument in the lower rule is at most
$$
      \xi-\eta_2+w+12/b-\lfloor t\rfloor+h
        \ \le\ \xi-\theta-\lfloor t\rfloor+h,\qquad
                             \theta=r+M+12/b .
$$
Here $i=\lfloor bt\rfloor$ and $\lfloor i/b\rfloor=\lfloor t\rfloor$. The derivative in the lower rule is therefore at least
$$
      F_{i+l}(\xi-\theta)+\lfloor t\rfloor-h-12/b .
$$
The last allowance covers the multiplier $(b-1)/b$ and added $1/b$ at the original argument. On the other hand $Y'\le f(\xi)+\lfloor t\rfloor-h$ even at an integer height. Since $f(\xi-\theta)=f(\xi)+\theta$, (5) bounds the growth of $Y-X$ by $U$ on any such excursion. For $X-Y$ use $h=\lfloor Y\rfloor$, $\xi+\theta$ and the reverse comparisons. Neither excursion can reach $w$. The whole-period estimate of [ShiftedSeams, (1)](ShiftedSeams.md) now proves (7).

## 4. The same partition for the first fast coefficient

Suppose we used one state and global bounds on each block. Define $U_0=(E+L/2+d)/b$ with the same $r,E$ as before. With $D=b-1$, take $L<D$ and use $J$ as in [RewardShift](RewardShift.md). Set
$$
 X=bU_0,\qquad
 \mu=\tfrac12-r-X/D-J(L/D),\qquad
 A=\lceil X\rceil+4+\lceil\log(\lceil X\rceil+2)\rceil,
                  \qquad E_0=A/b+4(A+1)/b^2 .
$$
If $\mu>0$ and $E_0<1$, the least first speed-$b$ coefficient satisfies
$$
                       g_*/b>\mu-E_0/(1-E_0).                      \tag{8}
$$

Use the shortest path with total reward greater than $X$ in Section 1 of RewardShift. Cut it at the **prescribed** block boundaries. In each resulting piece choose its own largest shifted translate $Z_j$ plus $X/D$ as comparison translate. The motion and exponential penalty together cost at most $J(L/D)$ per input, by the same edge count as there. For the sums of fractional parts at these fixed translates the deficit below $1/2$ on complete blocks is at most the sum of the corresponding one-sided bounds, even though the translate can change at every cut. The sign needed for $\{y-\alpha_i\}$ is covered by reflection with limits at jumps. Bound the partial pieces as in (3) at $M=0$. The total deficit is at most $nr+X$ on $n$ inputs. Substitution gives total reward at most $X$, a contradiction. The potential and passage argument of RewardShift yields (8). $\square$
