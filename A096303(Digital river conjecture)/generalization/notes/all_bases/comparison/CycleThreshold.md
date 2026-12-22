# A digit-sum threshold for an arbitrary doubling cycle

Let $b\ge2$, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$. Fix a nonzero cycle
$$
 \alpha_{j+1}=\{2\alpha_j\},\qquad
 0<\alpha_j<1,\qquad d_j=D\alpha_j\in\mathbb Z
$$
of least period $l$. The starting position on the cycle is arbitrary. Equivalently one may fix a proper reduced fraction of odd denominator $r>1$ and take any $b\equiv1\pmod r$. No restriction on the other factors of $D$ is required. In particular $l\ge2$.

Consider the comparison on increasing clocks
$$
 x_{i+1}=F(x_i)+1-\delta-s(i),\qquad
 x_i-i-\delta\equiv d_i\pmod D . \tag{1}
$$
The exact updates preserve the indicated phase. The parameter $\delta$ is integral. Stop at a negative output.

The result below gives a transition for the **first two digit positions** in (1). On the bounded side the estimate propagates to every length and every entry size. On the other side we prove passage through $b^2$. Passage through arbitrarily large powers, and synchronization of the actual rivers, require further arguments.

## 1. The threshold and the theorem

Define
$$
 \epsilon_j=\lfloor2\alpha_j\rfloor,\qquad
 p=\frac1l\sum_{j=0}^{l-1}\epsilon_j
  =\frac1l\sum_{j=0}^{l-1}\alpha_j,
 \qquad
 V(u)=1-p+\frac1l\sum_{j=0}^{l-1}\lfloor u+\alpha_j\rfloor,\quad u\ge0 .
$$
The equality of the two means follows by summing $2\alpha_j-\alpha_{j+1}=\epsilon_j$. The step function $V$ is positive, nondecreasing, and $V(u+1)=V(u)+1$. Put
$$
 J(a)=\int_a^{a+1}\frac{du}{V(u)} .
$$
There is a unique $\theta\in(0,1/2)$ with $J(\theta)=1$. It is rational and depends only on the cycle, including when the radix varies. To compute it, sort the fractions, use the breakpoints $1-\alpha_j$ on the unit interval, and solve one linear equation on the interval containing the root. For example,

| Representative | Period | $\theta$ |
|---|---:|---:|
| $1/3$ | 2 | $1/6$ |
| $1/5$ | 4 | $3/25$ |
| $1/7$ | 3 | $17/126$ |
| $3/7$ | 3 | $1/9$ |
| $1/9$ | 6 | $433/5040$ |

The two cycles of denominator 7 have different thresholds. The threshold is unchanged by rotating the same cycle.

**Theorem.** We may use the explicit constants
$$
 C=2000l^4,\qquad b\ge10^6 l^8.
$$
The cutoffs are chosen for convenience.

1. If $0\le\delta\le\theta b-C$, start at clock 0 at any $x_0=\delta+d_0+Dq$, $q\ge0$. Then (1) reaches $x_i\ge b^2$ without a negative output, within $O(b(l\log b+l^4))$ steps, with an absolute implicit constant.
2. If $\delta\ge\theta b+C$, allow starts and restarts with $0\le x_i\le100D$ at **any** clock, keeping the phase. Every nonnegative part is below $b^2$, and every present value at the end of a block of $b$ clocks is at most $100D$. The same assertions hold for the upper inequality in (1), provided the phase holds at each step.
3. Under the second hypothesis, for $r_0\ge2$ and entry ceiling $b^{r_0}$ the peak is at most $b^{3r_0}$. At every power $b^n$ with $n\ge6r_0+1$ the value, if present, has returned to at most $b^{r_0}$.

In particular, for a fixed rational cycle the change between the two conclusions at a small aligned start is localized within a number of coefficient values bounded independently of $b$.

### Properties of $J$

We have $1/l\le p\le1-1/l$, since a proper periodic binary expansion contains both bits. The mean of $V$ on $[0,1]$ is 1. Thus
$$
 J(0)-1=\int_0^1\frac{(V(u)-1)^2}{V(u)}\,du>0 .
$$
In fact there is a cycle member strictly between $1/2$ and $3/4$, by taking a one followed by a zero in the binary expansion. This member does not contribute a floor at $u<1/4$. Consequently $V(u)\le1-1/l$ there and $J(0)-1\ge1/(4l^2)$. For $u\le1/2$ we have $V(u)\le1$ and for $u\ge1/2$ we have $V(u)\ge1$, with strict inequality for $u\ge1$. In particular $J(1/2)<1$.

The identity
$$
 J(a)-J(a')=\int_a^{a'}\frac{du}{V(u)(V(u)+1)}\qquad(0\le a\le a')
$$
proves strict decrease. The integrand lies between $1/6$ and $l$ on $[0,1]$. This proves existence and uniqueness and gives the useful lower bound $\theta\ge1/(4l^3)$. All the step heights and breakpoints are rational.

## 2. Replacing the units block by a monotone scalar walk

Write $i=qb+t$ with $0\le t<b$ and put $A=\delta+s(q)$. Use the exact integer coordinates
$$
 x_i=t+A+d_i+Dn,\qquad Z=t+A-n,\qquad x_i=bn+Z+d_i .
$$
For the output use $t+1$ and the same $A$, even on the last update of a block. The digit identity
$$
 s(x)=x-D\sum_{a\ge1}\lfloor x/b^a\rfloor
$$
shows that
$$
 Z'\ge T_i(Z),\qquad T_i(Z)=Z+1-\epsilon_i+\left\lfloor\frac{Z+d_i}{b}\right\rfloor . \tag{2}
$$
Indeed $d_{i+1}=2d_i-D\epsilon_i$ and $\lfloor x_i/b\rfloor=n+\lfloor(Z+d_i)/b\rfloor$. Equality holds for the exact update if $x_i<b^2$. For larger inputs the omitted floors make $Z'$ larger. The map $T_i$ and its increment $T_i(Z)-Z$ are both nondecreasing in $Z$, on all integers. For $Z\ge0$ the increment is nonnegative.

At a boundary the next block uses $s(q+1)=s(q)+1-D\nu_b(q+1)$. The same point, now at local clock zero, has
$$
 n_{\rm new}=n_{\rm end}+1+\nu_b(q+1),\qquad
 Z_{\rm new}=Z_{\rm end}-b(1+\nu_b(q+1)). \tag{3}
$$
In particular the change of $Z$ from one block start to the next, before the first carry of the prefix, is its total increment minus $b$.

## 3. A uniform passage-time error

For the equality walk $Z'=T_i(Z)$ beginning at an arbitrary phase, let $\tau(z,w)$ be the number of steps until reaching or passing $w$ from $z$, $0\le z\le w\le4b$, with both endpoints integral. We have
$$
 \left|\tau(z,w)-b\int_{z/b}^{w/b}\frac{du}{V(u)}\right|\le50l^3 . \tag{4}
$$
In particular the estimate is uniform in the starting phase.

To see this, cut $[z,w)$ at the integers where any of the $l$ possible increments changes. There are at most $4l+1$ pieces. In a piece every increment is between 0 and 5, and the mean of the periodic list there is
$$
 V_b(u)=1-p+\frac1l\sum_{j=0}^{l-1}\lfloor u+d_j/b\rfloor
$$
on the correspondingly scaled piece. It is at least $1/l$, so the walk eventually exits. If $N$ steps start inside a piece, their total increment differs from $NV_b$ by at most $5l$ by full periods. The entrance and exit overshoots are each at most 5, so the total increment differs from the length of the piece by at most 5. This also holds for a skipped piece. Thus the total error in replacing the step counts by lengths divided by their means is at most $(4l+1)l(5l+5)$.

Finally
$$
 V(\max(0,u-1/b))\le V_b(u)\le V(u).
$$
The two reciprocals on the outside have integrals differing by at most $l/b$ over any such interval by monotonicity. This proves (4).

## 4. Growth on the lower-cost side

Let $T$ denote the composition of $b$ consecutive maps in (2), in the current starting phase. For an integral $0\le z\le\theta b-C$ put $\Delta=\theta b-z$ and $w=z+b-\lfloor\Delta/(12l)\rfloor$. The estimates above give
$$
 b\int_{z/b}^{w/b}\frac{du}{V(u)}
 \ \ge\ b+\Delta/6-\Delta/12
 \ =\ b+\Delta/12 .
$$
Here $J(z/b)\ge1+\Delta/(6b)$ and the removed part has reciprocal height at most $l$. By (4), $\tau(z,w)>b$, so
$$
 T(z)-b\le z-\Delta/(12l). \tag{5}
$$
For $z<0$, monotonicity of every increment implies $T(z)-z\le T(0)$. Hence for such $z$ the decrement in (5) can be replaced by $\theta b/(12l)$.

Until a value at least $b^2$ is reached, compute a proposed whole block by the equality walk (2). This computation cannot prescribe a negative river value before exit. In fact at $Z\le b/2$ each increment of $Z$ is at most 1, since $\epsilon_i=0$ gives $d_i<b/2$. At $Z>b/2$ the increment is at least 1, since $\epsilon_i=1$ gives $d_i\ge b/2$. Thus $n=t+A-Z$ first does not decrease and then does not increase. The endpoint has $n_{\rm end}\ge n_{\rm start}$ by (5), so $n$ stays nonnegative. This verifies the actual updates up to the first crossing of $b^2$.

Initially $Z=\delta-q\le\theta b-C$. Before $b$ blocks have elapsed, (3) subtracts exactly $b$ at every seam in use. Therefore while $Z\ge0$, $\theta b-Z$ at the block starts grows by a factor at least $1+1/(12l)$ each time. After at most $24l\log b+2$ blocks the value of $Z$ is negative. From then on it falls by at least $\theta b/(12l)\ge b/(48l^4)$ per block. Within another $96l^4+2$ blocks $Z\le-2b$. This is impossible without exit since $n=A-Z\ge2b$ at such a block start. The total is below $b$ by the assumed lower bound on $b$. This proves part 1.

## 5. The upper-cost side

By subtracting multiples of $D$ from the effective cost $A$ in a block we may assume
$$
 \lceil\theta b+C\rceil\le A<\lceil\theta b+C\rceil+D.
$$
Indeed this preserves the required residue and only weakens the upper comparison on $x$. Work from the last fresh entry at $t_0$ with $x\le100D$. It has $n\le100$, hence $Z\ge A+t_0-100>0$. On each full period the scalar walk increases by at least 1. At any later local clock $t\le b$ we therefore have
$$
 n\le100+(t-t_0)-\left\lfloor(t-t_0)/l\right\rfloor
 \le101+b-b/l .
$$
Consequently $x\le t+A+d_i+Dn<b^2$ by $b\ge10^6 l^8$ and $A<2b$. This gives the peak claimed above.

To get a return, put $a=A/b$, $u_0=t_0/b$. For $a\ge\theta$ in the range in question,
$$
 \int_{a+u_0}^{a+1}\left(\frac1{V(u)}-1\right)\,du
 \le -\frac1{6l}\min(a-\theta,1-u_0). \tag{6}
$$
If $a+u_0\le1/2$, removing the initial segment from $J(a)-1$ can only decrease it, and $J(a)-1\le-(a-\theta)/6$. Otherwise the integrand is nonpositive throughout. On the last segment starting at $\max(1,a+u_0)$ it is at most $-(1-p)/(2-p)\le-1/(2l)$ and this segment has length $\min(a,1-u_0)$. This proves (6).

If $b-t_0\ge C$, apply (4) from $A+t_0-100$ to $A+b$. By (6) the required time is at most
$$
 b-t_0-C/(6l)+100l+50l^3 < b-t_0 .
$$
The true $Z$ is at least as large by (2) and monotonicity, so $n_{\rm end}\le0$ and $x_{\rm end}\le b+A+D<100D$. If $b-t_0<C$, then while $x\le100D$ we have $s(x)\le D+100$, whereas $A+t\ge b+\theta b$ throughout the remaining steps. Thus the value cannot increase. This proves the return in either case. The earliest block and every subsequent block use exactly the same estimate, since the cycle may begin at any phase. Part 2 follows.

## 6. Arbitrary floors and late entry

For $r_0\ge2$ put $a=3r_0-1$ and use the pivot $P=b^a$. For $i=qb^j+t$ with $q\ge1$ and $0\le t<b^j$, the nonnegative excess $y=x-P$ satisfies
$$
 y'\le F(y)+1-\delta'-s(t),\qquad \delta'=\delta+s(q)-1\ge\delta .
$$
The residues are exactly those of (1) on the translated clock, with a cyclic rotation of the same phase list. An entry from below has size at most $Da$ because $F(P-1)=P-1+Da$. Fresh starts of the original path are below the pivot.

Use strong induction on $r_0$. If $a\le100$, choose $j=1$. The first $b$ steps cannot reach the pivot by $b^{r_0}+Da b<P$. On every later block the excess is bounded by part 2 with return to $100D$, giving $x\le P+2b^2<b^{3r_0}$. Otherwise take
$$
 v=\max(2,\lceil\log_b(Da)\rceil),\qquad
 j=a-\lceil\log_b(2Da)\rceil .
$$
Now $r_0\ge34$, $v<r_0$, $j\ge6v+1$ and $b^{r_0}+Da b^j<P$. For the middle inequality use $v\le2+\log_{10}(3r_0)$ and $\lceil\log_b(2Da)\rceil\le2+\log_{10}(6r_0)$ at $r_0=34$ and the growing margin thereafter. The induction hypothesis on every subsequent block bounds the excess by $b^{3v}$ and returns it to at most $b^v$. Thus the peak is again at most $b^{3r_0}$.

During the last $b^{3r_0}$ clocks before $b^n$, $n\ge6r_0+1$, the clock digit sum is at least $D(n-3r_0)>3Dr_0$. The state digit sum is at most $3Dr_0$, and $\delta\ge1$. This proves return by strict decrease between restarts, and finishes the theorem. $\square$

**Late entry and an actual row.** At cost $\delta$ one unit below the threshold required by part 2, the same polynomial bound still holds if all entries of height at most $b^{r_0}$ occur at indices at least $b^{6r_0+1}$. Indeed each later block of that length has a nonzero clock prefix. This restores the missing unit of cost without any spatial translation.

For a direct interpretation take $P=b^h$, a local drift $d=P-Dh-1+\delta$ and the map $X\mapsto X+s(X)+d$. At $X=qP-1-w$ with $q\ge1$ and $0\le w<P$, the next assigned row has
$$
 w'=F(w)+1-\delta-s(q-1),\qquad
 w-(q-1)-\delta\equiv-(X+d)\pmod D .
$$
So the upper-cost bound excludes a row repeat from every such small entry in the corresponding cycle whenever $P$ exceeds the polynomial peak. The two-digit growth on the other side does not by itself force repetition for a row of arbitrary width.
