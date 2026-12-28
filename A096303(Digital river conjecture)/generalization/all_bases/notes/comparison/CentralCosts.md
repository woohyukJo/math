# The velocity drop needed near the final cost interval

**Status.** Uniform hand argument with rational enclosures. It uses only the cost interval at the last application of the period comparison. Neither the passage calculation nor the enclosure requires a list of phase cycles.

We use $f_j,p_j,q_j,\Lambda$ as in [RotationIteration](RotationIteration.md), $d_j=1+p_j-q_j$, and $P_j,D_j$ as in [VelocityBounds](VelocityBounds.md). Write $\omega=1-U+\Lambda$, $U=\sup_z\int\{z+x\}\,d\mu(x)$. Assume $\omega\ge1/128$. This is automatic for the cycle measures in [CentralComparison](../rivers/CentralComparison.md) by [BinaryWidth](BinaryWidth.md).

**Theorem.** Use $k=6$ if $d_1\le1/16$, or $k=7$ without that restriction. Put $i=k-3$ and $p=p_{k-1}$. For $0<r\le1$, throughout
$$
               p-1-0.002\le x\le p+1+0.002
$$
we have
$$
         f_i(x)-f_{i,-}(x+1+r)
              \ \ge\ \min(P_i(r/2),1/200).                         \tag{1}
$$
We can use $1/5000$ on the right at $k=6$ if $r/2\ge2^{-25}$, and $1/25000$ at $k=7$ if $r/2\ge2^{-24}$. This improves the last level of a velocity comparison by localizing the cost at which it is needed.

## 1. A sharper estimate on the negative side

Use $M_j(u)=-f_j(q_j+u)$ and $G_j(u)=\int_0^u(1+M_j(v))^{-1}dv$ as in [EightRotations](EightRotations.md). There $y_*=1+p_{j+1}-q_j\le d_j$, $G_j(y_*)=q_{j+1}-q_j$.

Let $d_j\le w$, and form a nonincreasing lower step function for the integrand of $G_j$ on $[0,1]$. Its primitive $F_0$ is concave. Suppose $F$ is its lower rounding as in EightRotations, with rounding losses on each full grid cell and on the last partial cell. The new test for $M_{j+1}(r)\le1/n$ is
$$
                            F^{n}(1)>F(w)+r .                       \tag{2}
$$
We make one rounding provision for this formula, detailed below.

Indeed the test with safe rounding gives $G_j(1)-G_j(y_*)\ge F_0(1)-F_0(w)>r$, since $F^n(1)\le F(1)$. Thus the descent in EightRotations at a cost $a$ just above $q_{j+1}+r$ starts with $a-q_j=G_j(y_*)+a-q_{j+1}<1$. After the first part of a time period the coordinate $v_1$ satisfies
$$
                       G_j(v_1)\le G_j(y_*)+a-q_{j+1}.
$$
If $v_1\ge w$ the integral from $w$ to $v_1$ is at most $a-q_{j+1}$. Each remaining part until coordinate one is reached gives $F(v_{\rm new})\le v_{\rm old}$. Thus if there are at most $n$ parts in all, $v_1\ge F^{n-1}(1)$. Since $F$ is nondecreasing, (2) gives $v_1>w$, and the integral bound contradicts (2) provided the difference on the right is rounded safely. As before, $n$ interior time boundaries per unit of descent give the velocity bound.

For safe rounding, take the right side in (2) with an upper bound for $F_0(w)$ in place of $F(w)$. The implementation uses $F(w)+2048/S$ where $S=2^{112}$. This covers the rounding down on all cells of the grid and the last partial term. The strict test then works also at costs decreasing to $q_{j+1}+r$. Monotonicity of the integrand bound follows from monotonicity of the test in $r$ and of the initial estimate. In fact only the pointwise integral bounds are needed in this proof.

The width calculation still uses $w_{\rm new}=\min(w/2,w-F(w))$ rounded upwards. The [certificate](verify_central_costs.py) computes every new table in a separate array. It gives the following bounds:
$$
 \begin{array}{c|c|c}
    \text{initial width at most}&\text{later width}&
                      \text{upper speed magnitude}\\\hline
          1/32 &d_5<1/150000&\\
          1/16 &d_5<1/25000&M_3(d_3+0.002)\le1/6\\
          13/72 &d_6<1/30000&M_4(d_4+0.002)\le1/7 .
 \end{array}                                                       \tag{3}
$$
The final initial bound is universal by EightRotations.

## 2. A downward grid with all possible starting times

We improve the two last lower bounds of [DescentGrid](DescentGrid.md) at cost $15/8$ to
$$
                    -f_{3,-}(15/8)>3/8,\qquad
                    -f_{4,-}(15/8)>1/4 .                           \tag{4}
$$
In the grid proof there, a whole partial first period was discarded in deriving the rate. Instead round a new starting time **up to the next multiple of $1/24$**. The path is nonincreasing at all tested costs, so this costs at most $1/24$ in time. Try all 24 possible starting subintervals and use the least lower rate.

More explicitly, start with a grid lower bound $A_1(x)=(x-1)_+$ on $x>1/6$. At cost $a\ge7/6$, use the descent coordinate $w$ in DescentGrid with update from a lower bound $w_0$ on the subinterval of index $r\bmod24$:
$$
           w_{\rm new}=w_0+\frac1{24} A_{j-1}(a-1+r/24+w_0).
$$
Round the argument down on the grid of step $1/24$ and clamp it at the last node three from above. A value of zero at the first node $1/6$ is used for the part strictly above it, with single times irrelevant. If every start crosses by $n$ subintervals use rate $24/(1+n)$, allowing the initial rounding. The cap on the count allows no inference from a test stopped before crossing. Round rates down in units of $10^{-8}$. Keep the other monotone and integral lower bounds of DescentGrid. This gives (4) and strengthens the global estimates at the following radii by inserting the new constants in the calculation of VelocityBounds:
$$
       D_1(2^{-30})^{-1}\le110,\quad
       D_2(2^{-30})^{-1}\le1800,\quad
       D_3(2^{-30})^{-1}\le28000,\quad
       D_4(2^{-8})^{-1}\le300000 .                                  \tag{5}
$$

## 3. The central comparison

If the two velocities in (1) straddle zero, their difference is at least $P_i(r/2)$, by the two cases $x\le\Lambda-r/2$ or $x>\Lambda-r/2$. If both are positive, then $x+1+r\le p_i\le1/6$ and $f_i(x)\ge1$ by the line at $-1/2$ in [RotationStep](RotationStep.md). The other velocity is at most $(U-x-1-r)_+$ by GeometricThreshold. Thus the difference is at least $\min(1,\omega-0.002)>1/200$.

If both are negative we have $q_i\le x\le q_i+d_i+0.002$. The lower argument $x$ has negative velocity of magnitude at most the bound in (3). At the other argument $x+1+r>15/8$ since $q_i\ge q_1\ge7/8$. Thus (4) proves the required separation. This establishes (1), and the two stated numerical consequences follow by the original speed calculation of VelocityBounds. $\square$
