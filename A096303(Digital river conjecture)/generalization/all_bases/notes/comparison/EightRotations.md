# Eight rotations suffice for a width of $2^{-26}$

**Status.** Uniform estimate with an integer certificate for the scalar recursion. This uses the complete time within a descending strip and a better bound on the first period after an integer is left. The estimates hold for all doubling-invariant probability measures on the circle.

Use the notation $f_j,p_j,q_j,\Lambda$ of [RotationIteration](RotationIteration.md). Let
$$
     d_j=1+p_j-q_j,\qquad M_j(x)=-f_j(q_j+x)\quad(x>0).
$$
Thus $[q_j-1,p_j]$ is an interval containing $\Lambda$. Let
$$
         G_j(x)=\int_0^x\frac{du}{1+M_j(u)},\qquad 0\le x\le1 .
$$

**Theorem.** We have
$$
             d_8\le2^{-26},\qquad d_9\le2^{-36}.
$$
In particular $d_{8+k}\le2^{-26-k}$ for all $k\ge0$ by [GeometricThreshold](GeometricThreshold.md). The previous scalar bound in [DescentTime, Section 3](DescentTime.md) gives $2^{-8}$ at the eighth iterate. The difference here comes from using the integral $G_j$ in the descent argument. The result is an estimate for the limiting operator. The separate transfer to integer clocks is essential.

## 1. The first rotation

First $d_1\le13/72$. For the point mass at zero this is immediate. Otherwise write $\theta=p_1$, $g=1-q_1$, $p=f_0(\theta)$ and $H=\int_0^{1/2}f_0(s)\,ds$. By [UnitRotation](UnitRotation.md) and [BroadRows, Section 2](../rivers/BroadRows.md) we have $0\le p<1$ and $H\le1/6$. The excursion on the positive half gives
$$
  d_1=\int_{\theta}^{1/2}\frac{f_0(s)}{1-f_0(s)}\,ds,
            \qquad (1-p)d_1\le H-\theta p .
$$
On the negative half we have
$$
     g=\int_{1/2}^1\frac{-f_0(s)}{1-f_0(s)}\,ds
                    -\int_0^\theta \frac{ds}{2-f_0(s)}
             \le \frac H{1+2H}-\frac{\theta}{2-p}
$$
by concavity, monotonicity and $f_0(s+1)=f_0(s)-1$. Thus $d_1\le H/(1+2H)+\theta(1-p)/(2-p)$. Multiply this last inequality by $p(2-p)$ and the positive-half inequality by $1-p$. Adding eliminates $\theta$:
$$
          d_1\le p(2-p)/8+(1-p)/6\le13/72 .
$$

## 2. What one period can do

Take $j\ge1$, $q=q_j$, $q'=q_{j+1}$, and $y_*=p_{j+1}+1-q$. The area identity for the rotation gives
$$
      0\le y_*\le d_j,\qquad q'-q=G_j(y_*),\qquad
                    d_{j+1}=y_*-G_j(y_*) .                         \tag{1}
$$
By GeometricThreshold, $M_j(x)\le q_j+x\le7/6+x$ on the unit interval. In particular $G_j$ has slopes between $6/19$ and one.

Consider a solution at cost $a>q'$ for the rotation with input function $f_j$. Put $\delta=a-q$ and suppose $\delta<1$. During a descent from an integer $k$ to $k-1$, on the portion from its final departure from $k$ up to the first attainment of $v=1$, put
$$
                          v=\delta+k-y .
$$
In a part of a single time period let the local time run from $t_0$ to $t_1$, using one at the right end. If the initial and final values are $v_0,v_1$ then
$$
                          G_j(v_1)\le v_0 .                         \tag{2}
$$
Indeed put $z=t+v-1$ in local time and extend $G_j(z)=z$ to negative $z$. The velocity argument in the open strip is $q+z$. For $z<0$ one has $\dot v\le0$, and for $z>0$ one has $\dot z\le1+M_j(z)$. Hence $dG_j(z)/dt\le1$ almost everywhere. This also holds on any level set of a discontinuity, by absolute continuity and zero derivative almost everywhere on such a level set. Since $G_j(z)\le z$ and the extension is one-Lipschitz,
$$
 G_j(v_1)\le G_j(t_1+v_1-1)+1-t_1
                \le G_j(t_0+v_0-1)+1-t_0\le v_0 .
$$
This proves (2) including partial periods.

## 3. A lower estimate for the number of periods

Suppose $d_j\le w$ and $0\le F(x)\le G_j(x)$ is nondecreasing on $[0,1]$. Fix $r>0$ and a positive integer $n$ with
$$
                  F^{n-1}(1)> w+\tfrac{19}6 r .                    \tag{3}
$$
Then $M_{j+1}(r)\le1/n$. To see this take $a$ just above $q'+r$ so that (3) still holds with $a-q'$ in place of $r$. In particular $\delta=G_j(y_*)+(a-q')<1$. At the end of the first part of a period in (2) we have
$$
 G_j(v_1)\le\delta=G_j(y_*)+(a-q'),\qquad
                     v_1\le w+\tfrac{19}6(a-q').
$$
Thus it is impossible already to have reached $v=1$. This first step uses the exact area identity. On every remaining piece it suffices to use (2) with $F$. If the descent through $v=1$ takes $m$ pieces of positive duration, then
$$
                F^{m-1}(1)\le v_1<F^{n-1}(1).
$$
Since $F(x)\le x$, one must have $m-1\ge n$. The pieces contain at least $n$ distinct time seams **in the interior of the descent**. Net descent through successive whole spatial strips requires disjoint such intervals, so on $T$ units of time the net loss is at most $(T+1)/n+2$. Passing to velocities and taking the right limit in the cost proves the claim.

For the next width use
$$
                 d_{j+1}\le\min(w/2,w-F(w)).                       \tag{4}
$$
Indeed $x-G_j(x)$ is nondecreasing and (1) applies. The other bound is geometric contraction.

## 4. Integer enclosure

The [certificate](verify_eight_rotations.py) uses scale $S=2^{112}$ and the dyadic intervals $[2^{-k-1},2^{-k}]$ for $0\le k\le64$, each subdivided into sixteen equal parts. Include the interval from zero to $2^{-65}$. On a cell with right endpoint $x$ store a lower bound for the integrand of $G_j$, initially $1/(13/6+x)$. This is valid by monotonicity of $M_j$.

Integrate the constant lower bounds from zero to each grid node, rounding down in units of $1/S$ separately on each cell. For an intermediate argument use the stored prefix and the rounded integral over the partial cell. This defines a nondecreasing lower function $F$. Only multiples of $1/S$ are needed in (3)–(4).

Start at $w=\lceil 13S/72\rceil/S$. At every step update $w$ by (4), rounding up. For each right endpoint $x$ in decreasing order, test (3) with $r=x$ by successively applying $F$ to one, keeping the previous iteration count as the starting count at the next endpoint. If $n$ iterations have been made, the last strict inequality tested was for $F^{n-1}(1)$. Thus the new lower integrand bound is the larger of $1/(13/6+x)$ and $n/(n+1)$. The loop cap can only weaken this estimate. Both updates use the old bounds.

The resulting certified exponents in $d_j\le2^{-m_j}$ are
$$
 \begin{array}{c|rrrrrrrrr}
   j&1&2&3&4&5&6&7&8&9\\ \hline
   m_j&2&3&4&6&9&13&19&26&36 .
 \end{array}
$$
This calculation does not scan radices, phase cycles or orbits of a digital river. $\square$
