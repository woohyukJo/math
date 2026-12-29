# An integer jump bound for the first fast coefficient

**Status.** Hand bound for any nonzero doubling cycle with $b\ge2048$. The [short-period checks](../rivers/verify_short_period_band.py) use it on rational cycles of length at most ten.

Let $D=b-1$ and let $\alpha_i=d_i/D$ traverse a stable cycle of period $\ell$, where $1\le d_i<D$ and $d_{i+1}\equiv2d_i\pmod D$. Write $p=\operatorname{avg}\alpha_i$, and sort the fractions as $x_1<\cdots<x_\ell$. The first fast coefficient $g$ is defined on any minimal rotation orbit of this cycle as in [FastLines](FastLines.md).

For $3/4\le c\le8/5$ define
$$
 m(c)=\min_{\substack{1\le h\le\ell,\ j\in\mathbb Z\\p+h/\ell+j>0}}
            \left(x_h+j-\frac{\log(p+h/\ell+j)}c\right).                  \tag{1}
$$
In checking a proposed lower bound $m\le1/2$ on $m(c)$ only $j=-1,0,1,2$ are needed. For $j\le-2$ the logarithm is undefined. For $j\ge3$ use $e^{(3/4)(j-1/2)}>j+2$, first at three and then by increments.

**Theorem.** Take $m\le\min(1/2,m(c))$ and put
$$
 \mu=m-\frac{4\ell+5}{D},\quad M=1+\lceil0.6(\ell-1)\rceil,\quad
 T=7+\lceil2\log(\max(1,M/6))\rceil,\quad A=M+T-1,
$$
$$
 E=\frac{Ac}b+\frac{A}{0.49b(0.49b-1)}+\frac1{(0.49b-1)^2}.
$$
If $\mu>0$ and $E<1$, then
$$
                 \frac gb>\mu-\frac E{c(1-E)}.                     \tag{2}
$$
For $\ell\le10$ one can use $M=7,T=8$ and subtract $15/b$ from $\mu$ in (2). For $\ell\le10$, $m\le0.19$ and $c\le0.8$, a second bound is
$$
       g/b>m-\frac{1.4\ell+5.5}{D}
           -\frac{1}{b}\begin{cases}7.1&\ell\le9,\\8.2&\ell=10.\end{cases} \tag{2a}
$$

The gain from retaining the integer $j$ can persist as $b$ tends to infinity. For instance, on $1/3,2/3$ the minimum mean of a translated fractional part is $1/6$. At $c=1.1$ the test (1) admits $m=0.2967$.

## 1. A frozen translate

Use the graph in [DriftPenalty](DriftPenalty.md). At a state $(d_i,w_i)$, $0\le w_i<b$, the jump is $J_i=1+d_i+Dk_i$ for an arbitrary integer $k_i$, and $w_{i+1}$ is the residue of $w_i+J_i$ in $[0,b)$. Write
$$
  y_i=J_i/b,\qquad
  R_i=y_i-\exp(c(y_i-w_i/b-\mu)),\qquad
  Z_i\equiv\alpha_i-w_i/b\pmod1,\qquad
  Z_{i+1}-Z_i=(y_i-1)/D.
$$
The last relation is consistent by doubling. Put $h_i=\lceil Z_i-\alpha_i\rceil$, so $w_i/b=\alpha_i-Z_i+h_i$. With $\epsilon_i=\alpha_i+k_i-y_i=(y_i-1)/D$ and $j_i=k_i-h_i$,
$$
      R_i=\alpha_i+h_i+j_i-\epsilon_i
                        -\exp(c(Z_i+j_i-\epsilon_i-\mu)).           \tag{3}
$$

For any fixed real $Z$ put $H_i(Z)=1+\lfloor Z-\alpha_i\rfloor$. We have
$$
 \frac1\ell\sum_{i<\ell}\big(\alpha_i+H_i(Z)\big)
                +\max_{j\in\mathbb Z}\big(j-e^{c(Z+j-m)}\big)\le0 . \tag{4}
$$
The expression is periodic in $Z$ by replacing $j$ with $j-1$ at $Z+1$. It is nonincreasing between successive points $x_h$ and right-continuous. At $Z=x_h$ the average is $p+h/\ell$, so (4) follows from (1).

## 2. One cycle of moving translates

Every edge satisfies
$$
                       R_i\le0.6,\qquad R_i+|y_i-1|\le2 .
$$
Indeed $R_i\le y_i-e^{c(y_i-1.5)}$, whose maximum is $1.5-(1+\log c)/c\le0.6$ by concavity of $1+\log c-0.9c$ and its two endpoints. The second bound is immediate for $y_i\le1.5$. Above that use $c\ge3/4$ and maximize $2y-1-e^{(3/4)(y-1.5)}$. The maximum is $2+(8/3)(\log(8/3)-1)<2$.

Suppose $\ell$ consecutive edges have positive total reward. Then $V=\sum|\epsilon_i|<2\ell/D$ on those edges. At $Z=\max Z_i$ over their input states we have
$$
     h_i\le H_i(Z),\qquad Z_i-\epsilon_i-\mu\ge Z-m+5/D .
$$
For the second bound use $Z-Z_i\le V$ and $|\epsilon_i|\le V$. The function $L(x)=\max_j(j-e^{c(x+j)})$ decreases at rate at least $c/(e^c-1)>0.4$. Indeed at a maximizing index, comparison with $j+1$ gives $e^{c(x+j)}\ge1/(e^c-1)$. On every compact interval there are only finitely many possible maximizers, since both tails tend uniformly to minus infinity. The last bound follows at $c=1.6$ by $e^{1.6}<5$ and monotonicity of $c/(e^c-1)$.

Apply this to (3) and use (4). Over the cycle the total reward is at most
$$
                         V-\ell\cdot0.4\cdot5/D<0 ,
$$
a contradiction. Thus every whole cycle costs at most zero in this graph. On any finite path the total reward is at most $0.6(\ell-1)$ by disjoint consecutive cycles.

For (2a) replace $\mu$ by $m-(1.4\ell+5.5)/D$. Now $R_i\le0.25$ by the same concavity test on $[0.75,0.8]$ with $1+\log c-0.94c$. We have $R_i+|y_i-1|\le1.4$ by the same maximum estimate with $1.19$ in place of $1.5$. In a positive period, $y_i<4$, since otherwise that edge has reward less than $-2.25$, ruling out positive total for $\ell\le10$. Hence $\epsilon_i<3/D$, $V<1.4\ell/D$ and $Z_i-\epsilon_i-\mu\ge Z-m+2.5/D$. The slope lower bound for $L$ is now greater than $0.56$, so again the last loss exceeds $V$. This version gives total reward at most $0.25(\ell-1)$ over arbitrary durations.

## 3. Spatial weight at a variable exponent

At each state let $\Phi$ be the supremum of the rewards of all finite paths starting there, including the empty path. Then $\mathcal H(d,w)=w/b+\Phi(d,w)$ belongs to $[0,M]$. For $w+J=bl+v$ with $0\le v<b$, prepending that edge gives
$$
       l+\mathcal H(d',v)-\mathcal H(d,w)
                        \le\exp(c(J-w-b\mu)/b).                    \tag{5}
$$

Use [OrderedCharge, Sections 2–3](OrderedCharge.md) with $r=e^{-c/b}$, $L=\sum_{j=0}^{b-1}r^j$ and $R=e^c$. Its integral has slope
$\min_{0\le i\le q}r^{s_b(q-i)}R^{(i-A)_+}$ on row $q$. The same carry count applies since $R=r^{-b}$. The relative loss to the first power boundary is bounded at every order by
$$
 \frac{A(1-r^{D-1})}L+\frac{A}{L(L-1)}+\frac1{(L-1)^2}<E.
$$
Here $L\ge b(1-e^{-c})/c>0.49 b$ and $(1-r^{D-1})/L<1-r<c/b$.

For $l\le T$ use (5) directly. For $l\ge T+1$ the required large-jump estimate is
$$
                  M+T+\sum_{i=1}^{l-T}e^{ci}\le e^{c(l-5/2)} .
$$
At $l=T+1$ and $M\le6$ use $e^{(3/4)(7-1.5)}>18$ and $e^{1.6}<5$. If $M>6$, put $x=M/6>1$. The right side is at least $18x^{3/2}$ while the left side is at most $6x+13+2\log x$. For the latter comparison one can replace $18$ by $20$ since $e^{(3/4)(7-1.5)}>20$, and $6x+13+2\log x<20x^{3/2}$ by differentiation. At subsequent increments the left side grows at most by the factor $e^c$ since $(M+T)(e^c-1)\ge e^c$.

Thus passage to $bP-o(P)$ in $P$ clocks from a vanishing fraction, at coefficient $g$, requires $1-E<e^{c(g-b\mu)/b}$, by the proof of OrderedCharge and [SupportedRecords](SupportedRecords.md). This gives (2) using $-\log(1-E)\le E/(1-E)$. For $\ell\le10$ take $M=7,T=8$, which gives $E\le14c/b+66/b^2$ and $E/(c(1-E))<15/b$. For (2a) take $T=5$ with $M=3$ for $\ell\le9$, $M=4$ for $\ell=10$. The large-jump calculation begins with $e^{(3/4)(5-1.5)}>12>9+e^{0.8}$, and $E$ is at most $7c/b+36/b^2$ or $8c/b+40/b^2$ respectively. These imply the stated constants. $\square$
