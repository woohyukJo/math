# A sublinear bound in the iterated logarithm for every base

Fix $b\ge2$, put $D=b-1$, $s=s_b$, $F(x)=x+s(x)$ and $T_e=F+e$. Write $m$ for the odd part of $D$. Let $R_b(e;X)$ count the distinct meeting classes represented by $0\le x\le X$ with $x+e>0$. Two starts are counted together if some iterates coincide, allowing unequal times.

Define $B_0=1$, $B_{j+1}=b^{B_j}$ and $\log_b^*X=\min\{j:X\le B_j\}$ for $X\ge1$.

**Theorem.** For every fixed base and every fixed nonnegative integer $e$, as $X\to\infty$,
$$
 R_b(e;X)=O_{b,e}\left(
 \frac{\log_b^*X}{(\log(2+\log_b^*X))^{1/14}}\right)
 =o(\log_b^*X). \tag{1}
$$
This is an unconditional bound for the actual rivers. It uses no case-by-case exit tests. It does not prove that the total number of classes over all starts is finite.

## 1. Exact extremal one-step overshoots

Let $G(v)=\max_{0\le x\le v}F(x)$. For $j\ge0$ let $M_j$ be the largest $v$ with $G(v)-v\le j$. Then these maxima exist, $s(M_j)=j$, and
$$
 M_0=0,\qquad
 n_j=\left\lfloor\frac{M_{j-1}+j+1}{D}\right\rfloor,\qquad
 M_j=M_{j-1}+b^{n_j} \quad (j\ge1). \tag{2}
$$
In particular the least possible $G(v)-v$ at any $v\ge X$ is
$$
 J_0(X)=\min\{j:M_j\ge X\}=\log_b^*X+O_b(1). \tag{3}
$$

**Proof.** At $v=a b^k+r$ with $1\le a\le D$ and $0\le r<b^k$, the full preceding interval and the last partial interval give
$$
 G(v)-v=\max\{Dk+a-2-r,\ a+G(r)-r\}. \tag{4}
$$
Indeed $F(a b^k-1)=a b^k+Dk+a-2$ is maximal below $a b^k$, and $F(a b^k+t)=a b^k+a+F(t)$ for $0\le t<b^k$.

Let $j_0=\lceil D/2\rceil$. For $j<j_0$ one has $M_j=j$ by induction, since $G(v)\ge F(v)$, the one-digit case gives $G(v)-v=v$, and (4) with the preceding maxima implies
$$
 a\le j,\qquad r\le M_{j-a},\qquad
 Dk\le M_{j-a}+j-a+2 . \tag{5}
$$
The last right side is at most $2j<D$. The start $M_0=0$ follows from $s(v)>0$ for $v>0$.

For $j=j_0$ take $a=1$, $k=n_j\ge1$ and $r=M_{j-1}<b^k$. This attains the bound $j$ in (4) with digit sum $j$. Any $a\ge2$ in (5) forces $Dk\le2j-2<D$. At all subsequent steps $n_j\ge n_{j-1}+1$ since $M_{j-1}-M_{j-2}=b^{n_{j-1}}\ge b$. Hence $M_{j-1}<2b^{n_{j-1}}\le b^{n_j}$. The same choice $a=1$, $k=n_j$, $r=M_{j-1}$ works. For $a\ge2$ the upper numerator in (5) is less than $M_{j-1}+j+1$ by at least $b$, so the leading position is strictly smaller. For $a=1$ the bounds in (5) already give optimality. This proves (2), including its initial zero exponents.

For (3), first choose an integer $c$ with $b^{c-1}\ge D(1+c)$. Once $M_j\ge D(B_l+c)$, (2) gives $M_{j+1}\ge D(B_{l+1}+c)$. Begin this induction with $l=0$ at a fixed sufficiently large $j$. In the other direction choose a fixed $C$ large enough that $j+2\le B_{j+C}/4$ and $B_{j+C}/2+b^{3B_{j+C}/4}\le B_{j+C+1}/2$ for all $j\ge0$. Equation (2) then propagates $M_j\le B_{j+C}/2$. This proves (3). $\square$

In particular a method that merely minimizes the single bound $G(v)-v$ cannot keep that bound fixed at arbitrarily high locations. We next reduce the number of images after crossing such a location.

## 2. Choosing the next drift

Let $J=J_0(X)+e+1$. Use (3) of [LocalMeeting](LocalMeeting.md) with gap $m$, and set
$$
 n=\left\lfloor\left\lfloor(\log_b J)/2\right\rfloor^{1/7}\right\rfloor .
$$
By averaging over the $J$ integers $J\le d<2J$, at least one satisfies
$$
 \#\{0\le y<3J:T_d^n(y)\ne T_d^n(y+m)\}
   =O_b(J(\log J)^{-1/14}). \tag{6}
$$
For each residue modulo $m$ list the starts $0\le y<3J$ in increasing order. Each change of $n$th iterate between successive entries is counted by (6). Thus the number of distinct $n$th iterates of this whole interval is at most
$$
 m+O_b(J(\log J)^{-1/14}). \tag{7}
$$
This use of the density estimate concerns all the possible entry offsets together. It requires no assumption that an individual river samples a density-one set.

## 3. A distant interval realizing the chosen drift

Let $U=M_{d-e}$, $l=2\lceil\log_b J\rceil$, $P=b^l$, $N=UP$. Then $U\ge X$ and $s(U)+e=d$. Every permitted start at most $X$ reaches the boundary $N$ since $T_e(x)>x$ at every permitted point. If the last input below it is $vP+r$ with $v<U$ and $0\le r<P$, the overshoot is at most
$$
 -(U-v-1)P-1+s(v)+Dl+e
 \ \le\ d+Dl-(U-v-1)(P-1).
$$
Here $s(v)\le U+d-e-v$ follows from $G(U)=U+d-e$. Thus all entry offsets are in $[0,3J)$ for large $J$.

For $0\le y<P$ we have $T_e(N+y)=N+T_d(y)$. The next $n$ steps starting from any entry offset stay inside this interval: $3J+n(2J+Dl)<J^2\le P$ for large $J$. Apply (7) to see that the entire initial range reaches at most the number of positions in (7). The counts of steps taken **before** entering the interval can vary from river to river. Therefore the number of meeting classes is bounded by (7). Equation (3) now gives (1). $\square$
