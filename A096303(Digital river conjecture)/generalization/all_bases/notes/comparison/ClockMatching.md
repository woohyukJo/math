# Aligning phases before comparing two clock intervals

**Status.** A direct comparison at order two. The main estimate holds for any periodic forcing of the displayed form. For the application to [LayeredProfile](LayeredProfile.md) we also locate the resulting velocity relative to the rotation of the full mean. The argument compares arbitrary initial rotations and permits different observation lengths.

Let $b\ge128$, $D=b-1$, and $\alpha_i\in[0,1)$ be a periodic list with period $\ell\le b$. Put $P=b/\ell$, $F_i(z)=\alpha_i-\lfloor z+\alpha_i\rfloor$, and $f_0(z)=\operatorname{avg}_i F_i(z)$. Time is in units $b$ and height in units $b^2$. The lower and upper rules at cost $a$ are
$$
       X_{i+1}-X_i\ \gtreqless\
        \frac1{b^2}+\frac D{b^2} F_{i+l}(a+\{i/b\}-\{X_i\}),
                 \qquad |X_{i+1}-X_i|\le11/b .                    \tag{1}
$$
Use $\ge$ on the lower side and $\le$ on the upper. The initial phase $l$ and real height are arbitrary, and $i$ starts at zero. For $|a|\le6$ there are paths of every finite length by using equality. For a nonconstant cost bounded above by $a$ in the lower rule, or below by $a$ in the upper, the indicated inequalities at $a$ still hold.

These rules apply directly to (3) of [TransportCost](TransportCost.md) on the phase sequence of a stable cycle. Indeed $d_{i+1}-d_i=D(\alpha_i-\epsilon_i)$, so the $\epsilon_i$ cancel on converting the count to the height, and the spatial floor can be moved inside the argument using integer translation. The cost here is the moving cost at the input there. Alignments of the initial physical clock use whole periods of $b$ steps.

## 1. A simultaneous velocity

Put
$$
              \eta=\frac1{2P}+\frac{20}b,\qquad
                        C=1+\frac1P+\frac{500}b .
$$
There is a nonincreasing right-continuous real function $F$ such that for every $|A|\le4.25$ and every positive integer $N$,
$$
 \begin{array}{lll}
   \text{lower rule at }A-\eta
       &\Longrightarrow& X_{Nb}-X_0\ge N F(A)-C,\\
   \text{upper rule at }A+\eta
       &\Longrightarrow& X_{Nb}-X_0\le N F_-(A)+C .
 \end{array}                                                       \tag{2}
$$
Here $F_-$ denotes the limit from the left. In the construction below the velocity can be chosen in an explicit interval. The factor $1/2$ in the cost allowance arises by placing the two costs on opposite sides of the same argument.

**Equal lengths.** Work first on $|A|\le4.3$. Let $X$ be a lower path at $A-\eta$ and $Y$ an upper one at $A+\eta$ on $N$ periods. Choose $0\le s<\ell$ so that the phase of $X_i$ equals that of $Y_{i-s}$ on their overlap. Put $\sigma=s/b$. Choose an integer $j$ with $0\le X_s-Y_0-j<1$. Then
$$
                      Y_{i-s}+j-X_i\le22/b,\qquad s\le i\le Nb .
$$
If the difference is nonpositive the next one is at most $22/b$. At a difference in $(0,22/b]$ the unwrapped arguments compare by
$$
       \{i/b\}-\{(i-s)/b\}-2\eta+Y_{i-s}+j-X_i
                           \le\sigma-2\eta+22/b<0 .
$$
The height floor of $X_i$ is no larger than that of $Y_{i-s}+j$, so the comparison also holds for the arguments in (1). The difference cannot increase.

The two end portions cost at most $\sigma$. Indeed the last $s$ upper steps have $F_{i+l}\le2-A-\eta-\{i/b\}$, while the first $s$ lower ones have $F_{i+l}\ge-A+\eta-\{i/b\}$. Their time fractions differ by $1-\sigma$ in matching order. Thus upper gain minus lower gain on those ends is at most $(D/b)\sigma(1+\sigma-2\eta)\le\sigma$, with zero for empty ends. We conclude
$$
                      (Y_{Nb}-Y_0)-(X_{Nb}-X_0)
                              \le 1+22/b+1/P\le C .                 \tag{3}
$$

**Different lengths.** Let $U_M(a)$ be the supremum of upper displacements through $M$ periods and $L_N(a)$ the infimum of lower ones through $N$. At a cut after any integer number of periods an arbitrary rotation is allowed again. Place $N$ copies of an upper increment list of length $M$ and $M$ copies of a lower list of length $N$ on the same interval of $MN$ periods. The two partitions together make at most $M+N-1$ pieces. Apply (3) independently on every piece. There is no demand for continuity across the cuts between copies. Summing and taking extrema gives
$$
           N U_M(A+\eta)-M L_N(A-\eta)\le(M+N)C .
$$
It follows that
$$
    B_+(A)=\sup_{M\ge1}\frac{U_M(A+\eta)-C}{M}
       \ \le\ \inf_{N\ge1}\frac{L_N(A-\eta)+C}{N}=B_-(A).           \tag{4}
$$
Both bounds are nonincreasing since the feasible sets in (1) are nested. Take any nonincreasing selection and pass to its right limit. The result is at most $B_-(A)$ and its left limit is at least $B_+(A)$. This proves (2).

## 2. Locating the velocity

For this section assume $b\ge2^{28}$, $P\ge128$ and $|f_0(z)-(1/2-z)|\le0.10$. Let $G=Rf_0$ be the first rotation in [RotationIteration](RotationIteration.md). We can choose $F$ with
$$
                   G(A+\epsilon)\le F(A)\le G(A-\epsilon),          \tag{5}
$$
using $\epsilon=2.8/P+1000/b$ on the real line and $\epsilon=1.3/P+1000/b$ on $|A|\le1.26$.

Use [SlidingAverage, (1)](SlidingAverage.md) and [ShiftedSeams, Section 2](ShiftedSeams.md) at argument $x$ for the reference with field $f_0$. The unwrapped slope satisfies $|1-Y'|\le H=|x+1/2|+1.10$. On (1) the same proof gives angular allowance $H/(2P)+10/b$ and displacement error
$$
                     (12/b)T+1/(4P)+3/P^2+100/b .
$$
For clarity, replace the unwrapped actual argument by the appropriately shifted reference bound at each input, using the height floor ordering on the strip of gaps from $20/b$ on. Restore the clock floor after summing and use the integer translation of $f_0$. The proof uses just (1), including its step bound. The restored integrand has magnitude below eleven. The displayed allowances cover the multiplier $D/b$, the extra $1/b^2$ per step and both partial end steps. At $H\le6$ and $P\ge128$ the time shift $12/b$ and an adverse strip of width $1/(4P)+3/P^2+113/b$ suffice by (4) of ShiftedSeams. Thus at
$$
            e(x)=H/(2P)+1/(4P)+3/P^2+600/b
$$
the lower rule at $x-e(x)$ gives displacement at least $NG(x)-C$, and the upper rule at $x+e(x)$ gives displacement at most $NG_-(x)+C$.

For $|A|\le4.29$ use $x=A\pm\epsilon$ with the larger $\epsilon$. Here $H\le6$ and $e(x)\le\epsilon+\eta$. The same holds with the smaller $\epsilon$ on $|A|\le1.27$, using $H\le2.9$. Hence
$$
              B_+(A)\le G_-(A-\epsilon),\qquad
                    B_-(A)\ge G(A+\epsilon).
$$
Select the median of $B_+(A),G(A),B_-(A)$ and take right limits. Since $G$ is right-continuous this gives (5) through $|A|\le4.25$ and on the indicated central interval. To extend to all arguments use $G(A-\epsilon)$ below the range and $G(A+\epsilon)$ above, with the larger $\epsilon$ and the cuts taken strictly beyond $\pm4.25$. This preserves monotonicity. At a cut use the right limit. This proves (5). $\square$

When aligning two paths the only charge in the cost from the phase period is $\ell/(2b)$, independently of the speed of the paths. The duration of either path is arbitrary. The additional [arithmetic checks](verify_clock_matching.py) test the two alignments, subdivision into unequal intervals and scalar bounds.
