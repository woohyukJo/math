# Counting changes between successive returns to a phase

Fix $b\ge2$, $D=b-1$, $m$ the odd part of $D$, $s=s_b$, $T(x)=x+s(x)+e$ with $e\ge0$ fixed. Use nonnegative starts with $x+e>0$. A color means the meeting class under $T$, allowing independent iteration counts. The phase is $x+e\bmod m$. Its doubling cycle $\mathcal R$ is the label. Put $\mu=D/2$.

The [neighbor threshold](NeighborThreshold.md) counts color changes in fixed tiles. Here the endpoints of each interval have the same color. The return to that color costs one more change whenever the interval sees more than one color. Almost all return intervals see every member of any fixed finite list of representatives. This argument allows the representatives to occur in different orders.

## 1. Result

For $X=b^h$ and a fixed phase $r$ of a cycle $\mathcal R$ of length $l$, define
$$
 p_{h,r}=\frac1X\#\{0\le x<X-m:\ x+e>0,\ x+e\equiv r\bmod m,\
              x\text{ and }x+m\text{ never meet}\}.
$$
The normalization is by $X$, including for an individual phase. Let $q_{\mathcal R}$ be the number of meeting classes of the label, possibly infinite, and put $f(1)=0$, $f(q)=q$ for $q\ge2$. Then
$$
 \boxed{\displaystyle\liminf_{h\to\infty} h p_{h,r}
       \ \ge\ \frac{f(q_{\mathcal R})}{l\mu}.} \tag{1}
$$
Consequently for $p_h=\sum_r p_{h,r}$,
$$
 \liminf_{h\to\infty}h p_h
 \ \ge\ \frac{2}{D}\sum_{\mathcal R} f(q_{\mathcal R}).
 \tag{2}
$$
In particular any counterexample at this base and drift forces $\liminf h p_h\ge4/D$. For the whole conjecture at $(b,e)$ it is enough to prove $\liminf h p_h<4/D$. Equivalently one can choose just one $r$ per cycle and prove $\liminf h p_{h,r}<4/(Dl)$ for each chosen phase. The subsequences can be different. Necessity when the conjecture holds follows from $p_h=0$.

## 2. Typical return lengths

Write $S(x)=T^l(x)$. It maps phase $r$ to itself and preserves color. Fix $q\ge2$ disjoint orbits with this label. Set
$$
 a_h=l(\mu h+e-h^{7/8}),\quad A_h=l(\mu h+e+h^{7/8}),\quad
 M_h=l(Dh+e).
$$
All three are positive for large $h$. Call a position $0\le z<X$ exceptional if $|s(z)-\mu h|>h^{7/8}$. As in [NeighborThreshold](NeighborThreshold.md), the fourth moment gives $O_b(Xh^{-3/2})$ exceptional positions. Each excludes at most $O_{b,e}(h)$ possible starts $x$ if we require every integer within $2M_h$ of $x$ to be nonexceptional. We discard a margin $2M_h$ at each end and all $x$ up to the greatest chosen start plus $2M_h$. This discards only $o(X)$ positions in all.

For each remaining $x$ in phase $r$,
$$
 a_h\le S(x)-x\le A_h .
$$
Indeed the $l$ steps stay within the tested range by the crude bound $Dh+e$. The same length bounds hold for the gap between consecutive phase-$r$ visits of a selected orbit bracketing $x$. Take the last such visit $u\le x$ and the next one $v>x$. The former exists by the initial margin. There are exactly $l$ steps between them. The part through the first step exceeding $x$ has step lengths at most $Dh+e$, so $u\ge x-M_h$. The remaining steps stay below $x+M_h<X$. Thus every input in the gap is nonexceptional.

If the interval $[x,S(x)]$ misses this orbit in phase $r$, then $u<x$ and $v>S(x)$. Hence $0<x-u<A_h-a_h$. Only $O(X/h)$ disjoint gaps of length at least $a_h$ lie in $[0,X)$ along one orbit. The missed starts number $O((X/h)(A_h-a_h+1))=o(X)$ per orbit. With $q$ fixed, at least $X/m-o(X)$ starts of phase $r$ therefore give return intervals of length at most $A_h$ containing all $q$ colors.

## 3. Closed lists

In each such interval list $x,x+m,\ldots,S(x)$. The colors of the two endpoints agree. A closed list containing $q\ge2$ colors has at least $q$ changes, since each color must be left at least once. A given changing pair $y,y+m$ contributes to at most $\lfloor A_h/m\rfloor$ lists, since $y+m-A_h\le x\le y$ and $x\equiv y\bmod m$. Consequently
$$
 q(X/m-o(X))\le Xp_{h,r}\lfloor A_h/m\rfloor .
$$
This gives (1) for any finite $q$ selected from the available classes. Sum over phases to get (2). $\square$

The [finite examples](verify_return_windows.py) use first exits to color a bounded range. They test the closed lists and their multiplicities. Separate exit values do not establish permanent separation.
