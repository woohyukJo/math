# A witness with an increasing first step

Fix $b\ge2$, $D=b-1=2^\alpha m$ with $m$ odd, $F(x)=x+s_b(x)$ and $T_d(x)=F(x)+d$ for fixed $d\ge0$. Use $x\ge0$ with $x+d>0$. Fix a doubling cycle $\mathcal R$ modulo $m$. A color denotes a meeting class, allowing different iteration counts, or alternatively the first exit at a specified boundary $Q$. In the latter case consider only positions below $Q$. In either setting $x$ and $T_d(x)$ have the same color when both are in the domain.

An edge is a pair $x,x+m$ in the domain with $x+d\bmod m\in\mathcal R$. It is a change if its colors differ. Call it rising or falling according as $F(x+m)-F(x)$ is positive or negative. A zero difference precludes a change. A rising edge always has first image gap $m$ or $2m$. When $b$ is odd, every rising edge is carry-free in the addition $x+m$.

## 1. Charging a falling change

Let $c$ be the number of carries in adding the single digit $m$ to $x$. Then
$$
 F(x+m)-F(x)=2m-Dc .
$$
If $D=m$ or $D=2m$, a fall requires at least two carries, so $(x,x+m]$ contains a multiple of $b^2$. If $D\ge4m$ it contains a multiple of $b$. In both cases the relevant modulus is greater than $3m$. On a fixed progression of spacing $m$ the half-open intervals for different edges are disjoint. Thus two falling left endpoints **in the same phase** are more than $2m$ apart.

Suppose there is a falling change at $y\ge d+2m$ and $y+2m$ is in the domain. Either a neighboring edge at $y-m$ or $y+m$ is a change, hence rising, or both neighbors have matching colors. In the latter case choose the input phase which doubles to $y+d\bmod m$. On the corresponding progression of starts of spacing $m$ the least permitted point is at most $m$, with image at most $d+2m\le y$. Follow the progression to the first image strictly above $y$. This gives consecutive inputs $x,x+m$ with
$$
 T_d(x)\le y<T_d(x+m).
$$
The crossing exists since $T_d(z)>z$ on permitted inputs and it is reached by the first progression point strictly above $y$. Thus $x+m\le y+m$. Both outputs have the phase of $y$ and their distance is at most $2m$, so the only possible output pairs are
$$
 (y,y+m),\quad(y-m,y+m),\quad(y,y+2m).
$$
In each case the output colors differ by the assumption on the neighbors. Therefore the input edge is a rising change of the same label. No monotonicity along the progression has been assumed.

Each rising change receives at most one charge as a neighbor, since the two possible sources belong to the same phase. As a crossing it receives at most one more, since the at most two crossed edges belong to a common output phase. For $B$ below or equal to the boundary write $V(B),V_+(B)$ for the numbers of changes and of rising changes with both endpoints below $B$. Discarding the initial and final margins gives
$$
 V(B)\le 3V_+(B)+d+3m . \tag{1}
$$
The last margin removes at most $m$ left endpoints, those with $y+m<B\le y+2m$. All charges for the other edges remain below $B$.

For permanent colors and fixed $d$, [ReturnWindows](ReturnWindows.md) therefore gives
$$
 \liminf_{h\to\infty}\frac{h}{b^h}V_+(b^h)
 \ \ge\ \frac{2q}{3D}
$$
if there are $q\ge2$ disjoint orbits of this label. In particular the conjecture on this label follows from a strict upper bound below $4/(3D)$ on that limit inferior.

## 2. A finite witness

Suppose
$$
 B>2d+3m+D(1+\lfloor\log_b(d+3m)\rfloor)
 \tag{2}
$$
and the coloring includes every permitted input below $B+m$. If at least two colors of the label occur below $B$, there is a rising change with both endpoints below $B+m$.

Indeed in the absence of such an edge, Section 1 excludes every change with $d+2m\le y$ and $y+m<B$. On $[d+2m,B)$ the color then depends only on the phase. Take one point of each phase in $[d+2m,d+3m)$. Their images remain in $[d+2m,B)$ by (2), so these phase colors agree under doubling and therefore agree throughout the cycle. Any earlier permitted start enters this interval, by applying the same upper bound to its last input below $d+2m$. This proves the assertion.

The [finite checks](verify_rising_edges.py) test the charging rule and the witness condition on first-exit colorings. The [density application](RankDensity.md) uses the witness at a sequence of moving drifts.
