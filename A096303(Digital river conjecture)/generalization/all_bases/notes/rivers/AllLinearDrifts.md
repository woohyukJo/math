# Near-linear drift bounds for first exits on all labels

Let $b-1=D=2^\alpha m$ with $m$ odd, and let $s_b$ denote the base-$b$ digit sum. For an integer $d\ge0$ take $T_d(x)=x+s_b(x)+d$ on the nonnegative integers with $x+d>0$. The label $\mathcal R$ is the cycle of $x+d\bmod m$ under doubling. Write $\ell=|\mathcal R|$. For a nonzero label put $\beta_{\mathcal R}=\Xi+\Lambda$ on the negative stable lift as in [UniformGrid](UniformGrid.md).

A first offset at $b^k$ is the first position at least $b^k$ minus $b^k$. Write $B_{d,k}(\mathcal R)$ for the number of these offsets from all permitted starts below $b^{k-1}$ on the label. For $d\ge1$ use $R(d,k)$ on this label for the same count on $[0,d+Dk)$, when $d+Dk\le b^k$.

**Theorem.** For every sufficiently large base there are integers $r_{\mathcal R}$ with
$$
 r_{\{0\}}=1,\qquad
 \ell\le r_{\mathcal R}\le\ell+o\left(\frac{\beta_{\mathcal R}\ell}{\log b}\right)
        \quad(\mathcal R\ne\{0\}),\qquad
               \sum_{\mathcal R}r_{\mathcal R}=m+o(m/\log b).       \tag{1}
$$
The little-oh is uniform in nonzero labels. For every sufficiently large $k$ at the given base,
$$
 \boxed{\qquad
       0\le d\le k-(b+1)\log_b k-6b\quad\Longrightarrow\quad
                       B_{d,k}(\mathcal R)\le r_{\mathcal R}
                     \quad\text{on every label} .\qquad}            \tag{2}
$$
The same holds for $R(d,k)$ when $d\ge1$. In particular $r_{\mathcal R}=\ell$ for any family with $\beta_{\mathcal R}\ell=O(\log b)$. These estimates allow several different exits on one nonzero label.

We give another range that can include drifts exponential in $k$. For every sufficiently large $h$ at the given base let $P=b^h$. If
$$
        1\le a\le P-Dh-b-2,\qquad
                 P+Dh+3D\le a+Ds<b^{2h+2},                         \tag{3}
$$
where $s$ is an integer exponent, then $R(a,s)\le r_{\mathcal R}$ simultaneously on every label. In particular the same conclusion for $B_{d,k}$ holds whenever $(a,s)=(d+1,k-1)$ satisfies (3).

## 1. A test at every height

For each nonzero label use the set $\mathcal S_h$ of [UniformGrid, (3)](UniformGrid.md), with $K=\beta_{\mathcal R} b/\log b$. In [LinearDrifts, Section 1](LinearDrifts.md) choose the length $q$ after the list with
$$
         0.78b\le A_q=C-q+D-1\le0.80b,\qquad
                          d_q=P-Dh-A_q-1 .
$$
The list test uses only $K=o(b)$, $\Delta=o(K)$ and the physical entrance bounds at each fixed base. In particular the extra blocks with indices through $\lfloor0.93K\rfloor$ fit before the prefix $b$. Each of the $|\mathcal S_h|$ offsets fails the entrance test for at most one of at least $b/100$ choices of $q$. Thus
$$
                 \min_q R(d_q,2h+2)\le\ell+100|\mathcal S_h|/b .
$$
Take $r_{\mathcal R}$ to be the maximum of $\ell$ and the upper limit of this minimum in $h$. The minimum is integer, hence eventually at most its finite upper limit. The asserted error in (1) follows by UniformGrid. The sum uses $\sum\ell=m$ and $\beta_{\mathcal R}\le2/3$.

For the zero label take $A=\lfloor4b/5\rfloor$ and use [ZeroExit, (1)](ZeroExit.md) at order $2h+3$. We have proved that for **each** sufficiently large $h$ and each label we can take
$$
  d_h=P-Dh-A-1,\qquad 0\le A\le b,\qquad u\in\{2h+2,2h+3\},
                     \qquad R(d_h,u)\le r_{\mathcal R}.             \tag{4}
$$
Here $A$ may depend on both the height and the label. There are only finitely many labels at fixed base.

## 2. A common range for the different tests

Assume (3). Then $a<d_h$ and
$$
             d_h+Du\le P+Dh+3D\le a+Ds<b^u .
$$
Let $w=d_h-a$, so $1\le w\le D(s-u)$. Write $w=Dj+i$, $0\le i<D$. The integer $q=(i+1)b^j-1$ is positive and less than $b^{s-u}$, has digit sum $w$ and satisfies $s_b(q-1)=w-1$. In particular it is the prefix of a block of length $b^u$ at a positive multiple of that length. All starts below $a+Ds$ are below the block, and every jump before it has length at most $a+Ds<b^u$. Hence the step entering it is from the immediately preceding block. That step has length at most $a+w-1+Du<d_h+Du$. Within the block the drift on local offsets is $d_h$ and the label agrees since $q b^u\equiv w\bmod m$. Thus (4) and deterministic continuation give $R(a,s)\le r_{\mathcal R}$.

From the whole domain below $b^{k-1}$ the first offsets at $b^{k-1}$ are below $d+D(k-1)$. The local drift in the second child is $d+1$, with the same label. This gives the last assertion following (3).

## 3. The logarithmic gap

Take $d$ in (2) and choose the least $h\ge0$ such that
$$
                       P\ge\sqrt k,\qquad P\ge d+Dh+b+3 .
$$
Then $h\to\infty$ and $h\le\log_b k+2$ for large $k$ at this base. For $(a,s)=(d+1,k-1)$ the drift condition of (3) follows, and $a+Ds<b^2P^2$ since $d\le k$. If $P/b<\sqrt k$ the remaining condition $P+Dh+3D\le a+Ds$ holds for large $k$. Otherwise the preceding height fails the second condition, so
$$
                P<b(d+D(h-1)+b+3)=b(d+Dh+4).
$$
Consequently
$$
  P+Dh+3D < bd+(b+1)Dh+4b+3D,\qquad
              a+Ds=bd+D(k-d)-D+1 .
$$
Now $(b+1)(\log_b k+2)+(4b+4D-1)/D\le(b+1)\log_b k+6b$ for $b\ge4$. This proves (2). $\square$

The permanent count is bounded by (1) since each fixed finite set of starts is covered at large $k$. For that count and for smaller drifts $d\le k^\gamma$ at fixed $\gamma<1$, [ConstantExcess](ConstantExcess.md) still has the stronger total bound $m+O_\gamma(1)$. The saturation argument of LinearDrifts, Section 3, also works on every nonzero label with the present $r_{\mathcal R}$, using the tests (4) and the range there.

See [QuadraticWindows](QuadraticWindows.md) for the distance travelled on actual rivers. The [checks](verify_uniform_grid.py) include the prefix capacity and the simultaneous bounds in (3)–(4).
