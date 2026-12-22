# The time needed to collapse a full set of entries

Fix $b\ge2$, $D=b-1$, $m$ the odd part of $D$ and $T_d(x)=x+s_b(x)+d$. Write $s=s_b$. Here $d$ tends to infinity. The following obstruction concerns the [finite exit certificate](ExitCertificate.md). Small local intervals can meet quickly even when a full set of entry positions cannot.

Let $\mathcal R$ be a cycle of doubling modulo $m$ of length $l$. Suppose all starts in $[0,d)$ with $x+d\bmod m\in\mathcal R$ visit one common position by time $N$, with possibly different iteration counts. Write
$$
 h=\lfloor\log_b d\rfloor,\quad B=b^h,\quad \mu=D/2 .
$$

**Proposition.** For every drift,
$$
 N\ge \left(\frac lD-o_b(1)\right)\frac d h . \tag{1}
$$
For all but $O_b(B/h)$ integer drifts in each interval $[B,bB)$,
$$
 N\gg_b \frac{l d}{\log(2+h)} . \tag{2}
$$
Both estimates hold simultaneously for every label. In particular, if the first-exit test succeeds at $Q=b^k\ge d+Dk$ for that label, it requires
$$
 Q\ge\left(\frac lD-o_b(1)\right)\frac{d^2}{h}
$$
in general, and $Q\gg_b l d^2/\log(2+h)$ outside the indicated exceptional set. Indeed every entry below $d$ reaches $Q$ in at most $\lceil Q/d\rceil$ steps. The estimates make no prediction that a specified larger boundary will suffice.

## 1. Separating the high part of the digit sum

It suffices to treat $N\le B$, since $l\le m$ is bounded at fixed base. For a start $0\le x<d$ set $x_i=T_d^i(x)$ and $A_i=x_i-x-id$. Uniformly through time $B$,
$$
 0\le A_i\ll_b ih,\qquad x_i\ll_b B^2 . \tag{3}
$$
For example before crossing $b^{2h+3}$ each digit sum is at most $D(2h+3)$ and the resulting upper bound $d+B(d+D(2h+3))$ is smaller than that power for large $h$.

Put $w_i=\lfloor id/B\rfloor$ and $G_t=\sum_{i<t}s(w_i)$. Then
$$
 A_t=G_t+\sum_{i<t}s(x_i\bmod B)+O_b(t\log(2+h)+h),\qquad t\le B. \tag{4}
$$
Indeed $\lfloor x_i/B\rfloor$ lies between $w_i$ and $w_i+C_b h$ by (3). Let $P$ be the first power of $b$ above $C_b h$. The digit sum below $P$ in these two integers differs by $O_b(\log(2+h))$. Above $P$ their quotients are equal or differ by one, so the additional absolute change is at most $1+D\nu_b(\lfloor w_i/P\rfloor+1)$, where $\nu_b$ counts trailing zeros. The $w_i$ are strictly increasing and $w_i<bt$ for $i<t$. Each quotient therefore occurs at most $P$ times. The sum of $\nu_b(j)$ for $1\le j\le M$ is at most $M/D$ by counting multiples of each power. Thus the extra cost is $O_b(t+P)$ in all. This proves (4).

## 2. A circle of length $ld$

Fix a phase $r$ in the cycle. Let $j(x)\in[0,l)$ be defined by $x+d\equiv2^{j(x)}r\bmod m$. Consider the points
$$
 u(x)=x-j(x)d\bmod ld .
$$
For fixed $j$ they form a progression of step $m$ on the arc $[-jd,(1-j)d)$, with each endpoint at distance at most $m$ from a point for large $d$. These arcs tile the circle, so its largest empty gap is at most $2m$.

Suppose the common position is $Z$ and the visit time from $x$ is $t_x$. Then $j(x)+t_x$ is constant modulo $l$, say $c$, and
$$
 u(x)\equiv Z-cd-A_{t_x}\pmod{ld}. \tag{5}
$$
The notation $A_{t_x}$ here uses the trajectory from $x$. The range of these accumulated digit sums must have diameter at least $ld-2m$, since otherwise their translates in (5) would leave a larger gap.

To prove (1) we may take $N\le (1+l/D)d/h$. The identity $Z=x+t_xd+A_{t_x}$ and (3) show that the $t_x$ differ by $O_b(1)$. Thus the $G_{t_x}$ differ by $O_b(h)$. By (4) and $0\le s(x_i\bmod B)\le Dh$ we obtain
$$
 ld-2m\le DhN+O_b(N\log(2+h)+h).
$$
This gives (1).

## 3. Averaging most of the lower digits for typical drifts

Take $d$ uniformly in $[B,bB)$. For each $P=b^p$ with $h^8\le P\le B$, $d\bmod P$ is uniform. By the pigeonhole principle applied to the first $h^4+1$ multiples of $d/P$ modulo one, there is a reduced fraction $a/q$ with
$$
 1\le q\le h^4,\qquad \left|d/P-a/q\right|\le 1/(q h^4).
$$
Exclude the drifts for which any such approximation has $q<h^2$. For a fixed denominator $q$, the possible arcs modulo one have total length at most $2/h^4$. There are at most $q$ arcs, contributing an additional at most $2q/P$ to the grid probability. Summing over $q<h^2$ costs $O(h^{-2}+h^4/P)$ per $P$. Summing over all $p$ excludes only $O_b(1/h)$ of the drifts.

For any retained drift fix one such fraction for each $P$. During a block of $q$ steps from any time $u$ with $u+q\le B$, the points $x_{u+j}/P$ modulo one, $0\le j<q$, are each within
$$
 h^{-4}+O_b(q h/P)=O_b(h^{-3})
$$
of the corresponding points $x_u/P+j a/q$. The error bound uses the individual digit sum bound in (3). The comparison points are a translated uniform grid since $(a,q)=1$. Thus the count in each of the $b$ digit intervals $[v/b,(v+1)/b)$ differs from $q/b$ by $O_b(1+q h^{-3})$ by enlarging and shrinking the interval at both ends. The mean digit at position $p-1$ is $\mu+O_b(h^{-2})$.

Use complete blocks and a remainder of length below $h^4$ separately for each position. There are $O_b(\log(2+h))$ untested low positions. It follows for every $x<d$ and $t\le B$ that
$$
 \sum_{i<t}s(x_i\bmod B)=\mu ht+O_b(t\log(2+h)+h^5).
$$
Together with (4) this gives
$$
 A_t=G_t+\mu ht+O_b(t\log(2+h)+h^5). \tag{6}
$$
By (3) the $t_x$ differ by at most $O_b(1+Nh/d)=O_b(h)$ in the entire range $N\le B$. Hence $G_{t_x}+\mu h t_x$ varies by $O_b(h^2)$. Applying (5) again yields
$$
 ld-2m\ll_b N\log(2+h)+h^5,
$$
which proves (2). $\square$
