# Periodic orbits at the first two subtractions

Fix $b\ge4$, set $D=b-1=2^\alpha m$ with $m$ odd, and write $s=s_b$. Consider the auxiliary map
$$
                      f_a(x)=x+s(x)-a\qquad(a\in\mathbb Z).
$$
Use nonnegative input and stop on a negative output. Its phase is $x-a\bmod m$ and its label is the doubling cycle of this phase. We fix a nonzero label $\mathcal C$.

**Theorem.** There is a least integer $L$ for which $f_L$ has a periodic orbit on this label. If $r_*$ is the least member above $D/2$ of the stable lift of $\mathcal C$ modulo $D$, then $L=b-r_*$. Set $A=L+1$.

* At $L$ there is exactly one periodic orbit on the label, given by $L+d_i$ with $d_i$ in doubling order on its stable lift. Every sufficiently large input of the label tends to infinity.
* At $A$, all sufficiently large periodic orbits of the label, including every point of each orbit, are precisely translates by $b^j$ of the periodic orbit at $L$. Every sufficiently large $j$ works. Every stable phase of the label modulo $D$ is represented on each such orbit.
* Both lists of periodic orbits needed for this description, the one at $L$ and the bounded exceptions at $A$, are effectively finite.

We use one of these translates in [PowerStops](PowerStops.md) to hold a particular coordinate still up to bounded motion while the other coordinates travel distances proportional to a large power. All subtractions in this note concern an auxiliary map. The physical river will always have nonnegative drift.

## 1. The first subtraction and its unique orbit

For every $a$ the residue $x-a\bmod D$ doubles under the map. At a periodic input it must be divisible by $2^\alpha$. On the stable residues the projection to residues modulo $m$ is bijective. Thus on a periodic orbit we can write
$$
            x_i=a+d_i+D n_i,\qquad
           d_{i+1}=2d_i-D\epsilon_i,\qquad
                   \epsilon_i=\lfloor 2d_i/D\rfloor ,
$$
where $0<d_i<D$ runs over the stable lift. Both halves occur since a run in the lower half strictly increases and one in the upper half strictly decreases. Equality with $D/2$ is impossible. In particular $1\le L=b-r_*\le\lceil b/2\rceil$.

At $a\le0$ every positive point strictly increases and zero cannot lie on a cycle of this label. Take $1\le a\le L$. At any periodic input $x_i>0$, and
$$
     n_{i+1}-n_i=\epsilon_i+\frac{s(x_i)-a-d_i}{D}\ \ge\ 0.        \tag{1}
$$
Indeed $s(x_i)$ is positive and congruent to $a+d_i$. For a low phase $a+d_i\le D$, and for a high phase $a+d_i<2D$. If $a<L$ the inequality is strict at $d_i=r_*$ since then $a+r_*\le D$, precluding periodicity. At $a=L$ the values $x_i=L+d_i$ are below $b$ on low phases and in $[b,2b)$ on high phases. Hence $s(x_i)=x_i-D\epsilon_i$, verifying this orbit.

For any periodic orbit at $L$ the integers $n_i$ must be constant. At $d_i=r_*$ equality in (1) forces $s(x_i)=1$, so $x_i=b^k$ for some $k$. At any low phase $d$ the position is then $b^k-u$ with $u=r_*-d$ between $1$ and $D-1$. Its positivity gives $k\ge1$, and its digit sum is $Dk-s(u-1)=Dk-u+1$. Equality in (1) requires this to be $L+d=b-u$, forcing $k=1$. This proves uniqueness.

The common invariant interval at $a=\lceil b/2\rceil$ gives another useful construction. For $x=b+w$ in $[b+1-a,b+D-a]$ the next difference from $b$ is $2w+b-a$ at $w<0$, and $2w+1-a$ at $w\ge0$. Both stay in $[1-a,D-a]$ by $b\le2a\le b+1$. The interval contains every residue modulo $D$ exactly once.

## 2. A uniform strip for cycles

We give an effective bound independent of the location of the input. Fix any positive integer $a$. Choose a power $V=b^r>2a+2$ so large that
$$
                 Dr-\max_{0\le z\le a}s(z)>a .
$$
Below any positive multiple $Y$ of $V$, the points $Y-a,\ldots,Y-1$ have digit sum greater than $a$ by complementation. Since no step loses more than $a$, no trajectory once at or above $Y$ can later fall below $Y-a$ while present. In particular every periodic orbit has diameter at most $V+a$: take the greatest multiple of $V$ at or below its maximum. This also works when that multiple is zero, by nonnegativity.

Now choose a larger power $B=b^n$ with $B>2(V+a)$ and
$$
                 Dn-\max_{0\le z\le a}s(z)-a>V+a .
$$
A periodic orbit cannot have points on both sides of a boundary $Y=jB$, counting equality on the upper side. Otherwise it must make a downward crossing. The resulting point is in $[Y-a,Y)$, where the very next increment exceeds the diameter bound. Therefore **the entire orbit fits in a single block** $zB+[0,B)$. We can take the same $V,B$ for all positive $a\le\lceil b/2\rceil+1$.

## 3. Stripping the prefix

Within this block subtract $zB$ from every position. The resulting periodic orbit is at subtraction $a-s(z)$, and the label is unchanged since $zB\equiv s(z)\bmod D$. At $a=L$ this forces $z=0$. At $a=L+1$ it forces either $z=0$ or $s(z)=1$, in which case $zB$ is a power of $b$ and the local orbit is at $L$. Conversely every orbit at $L$ is below $B$ and adding any power at least $B$ gives a periodic orbit at $L+1$ with the required label.

The bounded exceptions at $A$ are found by listing cycles contained in $[0,B)$ and discarding edges leaving the interval. The barrier at a multiple of $V$ larger than $B+a$ shows that sufficiently large inputs at $L$ can never visit the bounded list or exit below zero. Since a repeated value would give a cycle, the orbit tends to infinity. $\square$

A useful consequence is **uniform escape after one addition** at $A$. Fix a multiple $M$ of $V$ with $M>B+A$. Starting at or above $b^j+M$, $b^j\ge B$, one stays at or above $b^j+M-A$ and cannot visit the cycle list over $b^j$. A positive multiple of $D$ larger than $M$, added to a step of a periodic orbit there, gives this property with the label unchanged.

## 4. Distance travelled away from cycles

Let $P=b^p\to\infty$ at this fixed base and $\mu=Dp/2$. Until a first repeated value, on any segment of $n=O_b(P/p)$ steps of $f_A$ with inputs of size $O_b(P)$,
$$
                     x_n-x_0=n\mu+o_b(P).                           \tag{2}
$$
This is uniform for fixed constants in the two bounds. Indeed among all integers through a fixed multiple of $P$, at most $O_b(P\exp(-c_b\sqrt p))$ have digit sum differing from $\mu$ by more than $p^{3/4}$, using independent uniform digits through a power a bounded number of orders higher. The inputs here are distinct. The exceptional ones therefore contribute $o_b(P)$ altogether, and $n(p^{3/4}+A)=o_b(P)$. The same estimate holds on a bounded number of such segments, allowing boundedly many intervening changes of size $O_b(p)$. On any uninterrupted segment the upper bound $x_n-x_0\le n\mu+o_b(P)$ still holds after a repeat, since all subsequent motion lies in one bounded interval.

Here and in PowerStops the base is fixed and subscripts on the error allow dependence on the fixed data. The [checks](verify_power_stops.py) test the elementary interval, stationary cycles, exact translations and the release rule on finite examples.
