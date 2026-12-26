# Counting only the active clock prefixes

Let $b\ge3$, $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$, $F(x)=x+s(x)$ and $T_e(x)=F(x)+e$. Fix a physical label $\mathcal R$. Use unit stride and let $a_0$ be the computable upper threshold of [GrowthEquivalence](GrowthEquivalence.md) on the **negative stable lift** of $\mathcal R$ modulo $D$, with every rotation allowed. Let $R_{\mathcal R}(e;X)$ count meeting classes represented by permitted inputs at most $X$ on that label. Set
$$
 H_X=1+\log(2+e+\log_b^* X),
$$
with tower convention as in [SparseClocks](../rivers/SparseClocks.md).

**Theorem.** Choose an integer $a\ge a_0$ for which the following crossing statement holds. For every sufficiently large $h$, from $0\le w_0<P=b^h$ on the prescribed comparison cycle, i.e. $w_0+a-1$ in that cycle, the exact comparison
$$
 w_{i+1}=F(w_i)+a-s(i) \tag{1}
$$
reaches $P$ by clock $bP$ without a negative value, except for at most a fixed number of starting values. Then, with $r=a-a_0$, for some fixed $p$,
$$
 R_{\mathcal R}(e;X)\ \ll_{b,a}\ H_X^{\,r}(1+\log H_X)^p . \tag{2}
$$
The hypothesis is available **unconditionally** with $a=30D$ and for $b\ge11$ with $a=3D$. Smaller coefficients may be used when established. The exponent counts the digit sum available to a prefix at which growth from a fresh entry is still possible. No test at $a_0$ for the exact equation is needed.

Here are bounds for the total number $R_b(e;X)$ over all labels, with $p_b$ a constant depending on the base:
$$
 \begin{array}{ll}
 R_b(e;X)\ll_b H_X^{57D-1}(1+\log H_X)^{p_b} & (b\ge3),\\
 R_b(e;X)\ll_b H_X^{4D-1}(1+\log H_X)^{p_b} & (b\ge11),\\
 R_b(e;X)\ll_b H_X^{2b\eta_b+1}(1+\log H_X)^{p_b}
 & (b\text{ sufficiently large}),
 \end{array} \tag{3}
$$
where $\eta_b=\exp(-(\log b)^{2/3}(\log\log b)^{1/3}/30)$. In particular the last line implies a bound by $O_b(H_X^{2b\eta_b+2})$. This reduces the power in [FasterMargin, Section 3](FasterMargin.md). These are growth bounds as the initial cutoff varies. They do not give finiteness uniformly in $X$.

## 1. Local coordinates

Put $d=P-Dh-a$ and $N=bP$. For any fixed $C$ consider $T_d$ on inputs $0\le X_0\le P+Ch$ with $X_0+d$ on the stable physical cycle. The claim is
$$
 \#\{T_d^{\,2N}(X_0)\}\ \ll_{b,a,C}\ h^r(1+\log h)^p . \tag{4}
$$

For $X_0<P$ take $w_i=(i+1)P-1-X_i$ with $X_i=T_d^i(X_0)$. Until the first departure from $[0,P)$, this is (1), with $w_i-i+a-1\equiv-(X_i+d)\bmod D$. Set aside the bounded number of exceptions. At the first hit at clock $t\le N$, the new coordinate $v_t=w_t-P$ is in $[0,Dh+|a|]$.

Use $X_i=iP-1-v_i$ from then on. The starting inputs $X_0\ge P$ may also start in this chart with assigned row $i=1$, $v=-1-(X_0-P)$. For this separate group the number of actual updates is one less than the assigned row. Until leaving the charts their rules are
$$
 \begin{aligned}
 v_{i+1}&=F(v_i)+a-s(i-1) &&(0\le v_i<P),\\
 y_{i+1}&=F(y_i)+s(i)-Dh-a &&(0\le y_i=-1-v_i<P).
 \end{aligned} \tag{5}
$$
The increasing clock for $v$ is $i-1$. Its phase is again the negative of $X_i+d$ for the current position. Positive $y$ portions are bounded by $O(h)$ from the stated initial values and after each sign change, by complementing $i$ in $b^2P$ and applying [AnyStride](AnyStride.md) with coefficient $2D-a$. We only need (5) up to an early record, at clocks below $2N$. Every fresh entry of $v$ is at most $Dh+|a|$. All chart bounds below are used by first crossing.

## 2. A boundary with a short remaining computation

Let $M=b^n$ with $n=\lceil 4\log_b(h+2)\rceil$. Split $[0,N)$ in clocks $i-1$ into intervals $[jM,(j+1)M)$. Call an interval active if $s(j)\le r$. On an inactive interval the local coefficient of the depth is $a-s(j)\le a_0-1$, with the correct phase because $jM\equiv s(j)\bmod D$. All these coefficients use a common linear peak bound by GrowthEquivalence and the coefficient translation there.

For a hit in an inactive interval proceed to the beginning of the first later active interval, or to $N$ if earlier. On the way $|v|=O(h)$, including the initial partial interval. To justify concatenation, choose a fixed entry floor $C_1 h$ for the nonnegative depth, covering every fresh entry. Its peak within an inactive interval is at most $C_2 h$. On the last $\lceil C_2 h\rceil+2$ inputs the local digit costs are at least $Dn-D\log_b(h+2)-O_b(1)$, larger than every digit sum up to $C_2 h$ plus $a$. Thus each continuing step on that side decreases the depth by at least one. A fresh start within the terminal segment already obeys the floor bound, including for a partial first interval. This gives the same floor for the next interval.

For a hit in an active interval proceed instead to its **right** endpoint. By [LinearComparison](LinearComparison.md), on each nonnegative depth portion the peak up to that endpoint is $O(M+h)$, since there are at most $M$ steps. The other side is still $O(h)$. In either case we have reached an origin
$$
 i-1=j'M,\qquad 0\le j'M\le N,\qquad s(j')\le r+1,\qquad
 -O(h)\le v\le O(M). \tag{6}
$$
The possible origins are just the starts and ends of active intervals and $N$. There are $O_b((1+h)^r)$ of them by distributing at most $r$ units over $h+1$ places. In (6) we used $s(j+1)\le s(j)+1$ and $s(N/M)=1$. The separate group beginning with assigned row one uses origin zero directly.

## 3. Using the spatial prefix at each origin

Fix one origin (6) and write $u=i-1-j'M$ on the next interval. If $v<0$ initially, (5) takes the state into $v\ge0$ within $O_b(1)$ steps, allowing dependence on the fixed entry bounds. Indeed $y=O(h)$ and on every fixed number of initial steps $s(i)=O_b(1)$ since $s(j')\le r+1$. Each continuing $y$ update loses at least $Dh/2$ for large $h$. The entry into the other side has size $O(h)$.

We can therefore start all these portions at bounded clocks $u$ with $0\le v\le C_3 M$ and coefficient $a-s(j')$ in a fixed finite range. [SpatialCompression](SpatialCompression.md) supplies at most $O((1+n)^p)$ records, keeping the depth nonnegative and $O(M)$ until each record. Thus the physical identification stays valid and every record determines the actual state at update $2N$, even if signs or row assignments change later. The two conventions for the first row cost at most a factor of two. This proves (4). The saving comes from counting positions after the extra comparison instead of counting all $O(h)$ possible states in a low-cost interval.

## 4. Original drifts and exponents

Advance the permitted starts by $\alpha$ steps for stable residues. This preserves their meeting classes and gives a new upper bound $X'\le 2^\alpha(X+e)+1$. Use [SparseClocks, Section 3](../rivers/SparseClocks.md) with $d=P-Dh-a$, $P$ chosen there large enough that $d-e\ge J_0(X')$. Its extremal prefix gives first offsets at most $P+O_b(h)$ and transfers the same physical label. There is room in its block of width $b^{2h+2}$ for $2N$ local updates since $2b<b^2$ and step sizes there are $P+O_b(h)$. The resulting $h$ is $O_b(H_X)$, so (4) gives (2).

The coefficients $30D$ and $-27D$ from [ExplicitCeilings](../rivers/ExplicitCeilings.md) give the first crossing and a linear bound respectively. Hence $a_0\ge1-27D$. For $b\ge11$ the corresponding pair $3D,-D$ is supplied by [ShortMargins](ShortMargins.md), giving $a_0\ge1-D$. These lower crossings also imply $a_0\le a$ since a fixed stable start is enough.

For sufficiently large $b$ use [AllDepthThreshold](AllDepthThreshold.md) with [FasterMargin](FasterMargin.md) on the chosen negative cycle. Set
$$
 \delta_-=\lfloor b(\Lambda-\eta_b)\rfloor,\qquad
 \delta_+=\lceil b(\Lambda+\eta_b)\rceil,\qquad a=1-\delta_- .
$$
All entries at clock zero except at most $O_b(1)$ have nonnegative initial count, so the lower conclusion applies. In particular a bounded valid entry gives $a_0\le a$. At $1-\delta_+$ the upper conclusion is polynomial in the floor, precluding the exponential alternative of [GrowthGap](GrowthGap.md). Thus $a_0\ge2-\delta_+$ and $r\le\delta_+-\delta_--1\le2b\eta_b+1$. Taking the maximum over the finitely many labels gives (3). $\square$

The [integer examples](verify_spatial_compression.py) check the cell identities and the record construction on complete small input intervals. The high enough coefficient for recovery and the unbounded floor estimates are used in the hand proof.
