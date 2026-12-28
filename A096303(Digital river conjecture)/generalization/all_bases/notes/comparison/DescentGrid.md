# Faster certified descent above the negative threshold

**Status.** Uniform rational inequalities for the input to [DirectionalDrop](DirectionalDrop.md). Only a small grid of velocity arguments and the scalar iteration in [VelocityBounds](VelocityBounds.md) are used.

At an input cost $a\ge15/8$ the lower bounds on $-f_{j,-}(a)$ for $1\le j\le4$ can be taken to be
$$
                    \boxed{7/8,\quad 3/8,\quad 1/5,\quad 1/8 .}     \tag{1}
$$
In particular the last two constants improve the corresponding $\delta_j$ in DirectionalDrop. The bounds are valid for every doubling-invariant measure on the circle.

## 1. Traversing one strip

Use grid points $i/24$ from $1/6$ to $3$. Let $A_j(x)$ denote a nondecreasing lower bound on $-f_{j,-}(x)$ for $x>1/6$ there, extended constantly to the right of each point up to the next one, also past the last point. At the first node the stored value zero is used only strictly to its right. The upper sign threshold for positive motion is at most $1/6$ for $j\ge1$, so we may use $A_1(x)=(x-1)_+$ at grid nodes by [DirectionalDrop, (1)](DirectionalDrop.md).

For $j=2,3,4$ take $A_j\ge0$ throughout and test the grid nodes $a=i/24\ge7/6$. At such a cost an entire solution with input $f_{j-1}$ is nonincreasing, since every argument is at least $1/6$, strictly greater almost everywhere. In a spatial strip $0<y\le1$ put $w=1-y$. At local time $t$ in a period we have
$$
                 \dot w\ge A_{j-1}(a-1+t+w) .
$$
The convention at $y=1$ is included. Thus in each subinterval $r/24\le t<(r+1)/24$, from a current lower bound $u\le w$ one can replace it by
$$
                  u+\tfrac1{24} A_{j-1}(a-1+r/24+u)
$$
unless the strip ends. Begin at $u=0$ at an integer time. If $n$ complete periods suffice to reach one in this calculation, each strip takes at most $n+1$ periods, allowing an initial partial period. This proves the lower bound $1/(n+1)$ on the magnitude by extremal displacement. A cap on the number of periods tried gives no inference on failure.

We also use three elementary lower bounds at each grid point: the preceding node's bound, $a-(j+1)/2$, and $\int_{a-1}^a A_{j-1}(v)\,dv$, by Section 1 of DirectionalDrop. The [rational calculation](verify_descent_grid.py) gives (1).

## 2. Consequence for a change in cost

For $D_j(r)=\inf_a(f_j(a)-f_{j,-}(a+1+r))$, we obtain
$$
  \begin{array}{c|rrrr}
   j &1&2&3&4\\\hline
   r&2^{-28}&2^{-28}&2^{-24}&2^{-22}\\
   D_j(r)^{-1}\ \text{at most}&97&2165&56394&2653943 .
  \end{array}                                                       \tag{2}
$$
Use (1) and $a-(j+1)/2$ together for the selected downward motion in DirectionalDrop. This permits using (1) in place of $\delta_j$ there, including in the formula for $B_j$. The other case of its proof needs only a bound at most one. Run the drop recursion of VelocityBounds with these four constants. The same calculation also gives $D_1(2^{-32})^{-1}\le120$. The estimates on the approach to the sign thresholds in VelocityBounds are unchanged. $\square$
