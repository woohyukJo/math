# A sharp exponent for meetings with a prescribed positive lag

Fix $b\ge2$, $D=b-1$, and let $m$ be the odd part of $D$. Write $s=s_b$, $T_e(x)=x+s(x)+e$, with fixed integer $e\ge0$. Let $g,r$ be fixed positive integers. The smaller start takes fewer steps in the orientation used here.

For $1\le n\le N$ count starts $1\le x\le X$ for which at least one such $n$ satisfies
$$
 T_e^n(x)=T_e^{n+r}(x+g).
 \tag{1}
$$
Write this count as $A(X,N)$. Define $\beta=\beta(b,r)$ by
$$
 \sum_{j=0}^{D} b^{-\beta(1+rj/D)}=1 .
 \tag{2}
$$
There is exactly one such real number, with $0<\beta<1$, by strict decrease.

**Theorem.** If $\gcd(2^r-1,m)\nmid g$, then (1) is impossible at every time. Otherwise for every integer function $N=N(X)\ge1$ with $N\log\log X=o(\log X)$,
$$
 A(X,1)=X^{\beta+o(1)},\qquad A(X,N)=X^{\beta+o(1)} .
 \tag{3}
$$
Both estimates hold even after fixing any residue $\rho$ of $x+g+e$ modulo $m$ with
$$
 (2^r-1)\rho\equiv-g\pmod m .
 \tag{4}
$$
Thus allowing the indicated additional steps has no effect on the exponent. In particular each admissible phase relation has arbitrarily large realizations with just one step from the smaller start.

The congruence follows by doubling the shifted residues in (1) and cancelling $2^n$ modulo $m$. Condition (4) is solvable exactly under the given gcd condition. We prove the counting statements below.

## 1. A single large carry gives the lower bound

Take a positive integer $U$ not divisible by $b$ and put $d=e+s(U)$. We will choose $d$ large with $(2^r-1)d\equiv-g\bmod D$. Every solution of (4) lifts to a solution modulo $D$, since $2^r-1$ is odd. Put
$$
 V=T_d^{r+1}(0),\qquad
 \ell=\frac{V-d+1+g+s(g-1)}{D},\qquad Y=Ub^\ell.
$$
This is an integer exponent. Indeed $V\equiv(2^{r+1}-1)d\bmod D$, so the numerator is congruent to $2((2^r-1)d+g)$. Also $V=(r+1)d+O_{b,r}(\log d)$ by its fixed number of steps. Thus $\ell=rd/D+O_{b,r,g}(\log d)$, and $g,V<b^\ell$ for large $d$.

The upper start $Y$ stays within its prefix for the required steps and reaches $Y+V$. By the borrow at $Y$ the lower start gives
$$
 T_e(Y-g)=Y-g+d-1+D\ell-s(g-1)=Y+V .
$$
This proves (1) with $x=Y-g$ and $n=1$.

To count such points put $p_j=b^{-\beta(1+rj/D)}$, $\mu=\sum j p_j$ and $k=\lfloor\log_b X\rfloor$. Use
$$
 n_0=\left\lfloor\frac{k-\sqrt{k}}{1+r\mu/D}\right\rfloor
$$
digits for $U$. Prescribe $n_0 p_j+O_b(1)$ occurrences of each digit $j$, rounding to integers of total $n_0$. By interchanging up to $D$ zeros and ones adjust the total digit sum so that $e+s(U)$ lies in the chosen solution class modulo $D$. Require both the first and last digit to be 1. These choices are possible for large $k$ since all $p_j$ are positive.

Now $d=\mu n_0+O_{b,e}(1)$ and $n_0+\ell\le k$. In particular $1\le Y-g<X$. The multinomial formula and Stirling's estimate give the logarithm to base $b$ of the number of these digit strings as
$$
 n_0\sum_j p_j\log_b(1/p_j)+O_{b,r}(\log k)
 =n_0\beta(1+r\mu/D)+O_{b,r}(\log k)
 =\beta k+o(k).
$$
The resulting points are distinct, since $\ell$ is the number of trailing zero digits of $Y$. This proves the lower bound in (3).

## 2. Every fast meeting is constrained by a carry

Let $k=\lfloor\log_b X\rfloor+2$, $w=\lceil3\log_b k\rceil$, and $P=b^w$. All points on the two paths up to a meeting in (1) are below $b^k$ for large $X$. Indeed before a first crossing each step is at most $Dk+e$ and $g+(N+r)(Dk+e)=O_{b,e,g,r}(k^2)$. The entire interval from $x$ to the common point has length less than $P$, so it contains at most one multiple of $P$ strictly after $x$.

If all positions belong to the same block of width $P$ with prefix $U$, write $d=e+s(U)$. All increments are $d$ plus a low digit sum in $[0,Dw]$. Comparing the two total displacements gives $g+rd\le nDw$. In particular $s(U)=o(k)$. The number of strings of length at most $k$ with digit sum at most $M=o(k)$ is at most $\binom{k+M}{M}=b^{o(k)}$, by padding with zeros and counting weak compositions. Thus there are only $b^{o(k)}$ possible starts here, including the choice of the low $w$ digits.

Otherwise let $Y=UP$ be the unique boundary in $(x,T_e^n(x)]$, and now write
$$
 d=e+s(U),\qquad \ell=\nu_b(U)=\max\{j:b^j\mid U\}.
$$
The case $d\le 2(g+(N+r)(Dw+1)+1)$ again gives $b^{o(k)}$ choices of $U$ and hence of $x$, since $0<Y-x<P$. Assume $d$ exceeds this threshold.

Let $a$ and $c$ count the inputs strictly below $Y$ on the paths from $x$ and $x+g$ respectively. The increments below and above the boundary are respectively
$$
 d+D\ell-1+s(z),\qquad d+s(z),\qquad 0\le z<P ,
$$
where $z$ denotes the low digits of the input and the second rule includes equality at $Y$. This follows from $s(U-1)=s(U)-1+D\ell$, also valid for composite $b$.

**There can be at most one extra lower-block step on the first path**, so $a-c\le1$. Otherwise at time $c$ both paths have used $c$ lower-block inputs. The second has reached $Y$ or more, and their distance is at most $g+cDw$. The first is still below $Y$, but its next increment is at least $d-1>g+cDw$, giving a contradiction. This argument includes $c=0$.

Subtracting the two total displacements gives
$$
 g+rd=(a-c)(D\ell-1)+E,\qquad |E|\le (N+r)Dw .
 \tag{5}
$$
If $\ell=0$, (5) contradicts the threshold on $d$ since $|a-c|\le N+r$. Otherwise $a-c=1$, so
$$
 \ell=rs(U)/D+O_{b,e,g,r}((N+1)(w+1))=rs(U)/D+o(k).
$$
The error is uniform in the counted starts.

## 3. Counting the prefixes

Write $U=b^\ell V$ and let $l$ be the length of $V$. Then $s(V)=s(U)$ and $l+\ell\le k$, so
$$
 l+\frac rD s(V)\le k+o(k).
$$
At a fixed length $l$, give a string $V$ weight $b^{-\beta(l+r s(V)/D)}$. Even allowing leading zeros, the sum of the weights is exactly 1 by (2). Thus there are at most $b^{\beta(k+o(k))}$ eligible strings of this length. The choices of $l,\ell$ and the distance $Y-x$ together cost at most $k^2 P=b^{o(k)}$. Adding the small-digit-sum cases proves the matching upper bound.

## 4. What this counts

The exponent strictly below one describes short prescribed-lag meetings. It gives no upper bound on the number of pairs that meet after longer times. The [interval construction](PrescribedLag.md) gives a different guarantee, namely simultaneous control of many starts using one common carry. Its time scale is longer than the range used in (3).
