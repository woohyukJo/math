# Separating digit sums along affine progressions

Fix $b\ge2$, $D=b-1$, and write $s=s_b$. This is the arithmetic part of [AffineWindows](AffineWindows.md). A digit block of length $f$ records an integer modulo $b^f$ using residues from $0$ to $b^f-1$. We allow negative coefficients and arbitrary integer offsets. For $z\ne0$ use $\nu_b(z)=\max\{r:b^r\mid z\}$, including for composite bases.

## 1. The switch needed for two input times

Fix integers $c\ne0$ and $r>0$, and put $a_j=c+jr$. For $0\le i<k<n$ set
$$
 \lambda_j=a_i{\bf1}_{j<k}-a_k{\bf1}_{j<i}\quad(0\le j<n).
$$

**Lemma.** There is a constant $k_0=k_0(b,c,r)$ such that for $k\ge k_0$ and every vector of integer offsets $p_j$, one can choose $0\le v<v+1<b^f$ with
$$
 \left\lfloor\frac{p_j+a_jv}{b^f}\right\rfloor
 =\left\lfloor\frac{p_j+a_j(v+1)}{b^f}\right\rfloor\qquad(0\le j<n),
 \tag{1}
$$
such that the digit changes
$$
 \delta_j=s((p_j+a_j(v+1))\bmod b^f)-s((p_j+a_jv)\bmod b^f)
$$
satisfy
$$
 a_i\sum_{j<k}\delta_j-a_k\sum_{j<i}\delta_j
 =\sum_j\lambda_j\delta_j\ne0 . \tag{2}
$$
In fact one can take $k_0=C_b(1+|c|+r)^2$ and one common $f=O_b(n\log(2n))$ for all the choices with $|c|+r\le n$. Condition (1) keeps higher digits fixed. If a coefficient $a_i$ is zero, (2) still applies.

A test based only on $\sum_j\lambda_j a_j\ne0$ would be false for general weights. For instance take slopes $1,b$, both offsets zero and weights $1,-1$. On a switch satisfying (1) the digit sums change by the same amount. To account for this dependence we count distinct locations of carries.

## 2. Locations of carries

Omit coordinates with $a_j=0$, whose changes vanish. For the other coordinates put
$$
 g_j=\prod_{\pi\mid b}\pi^{v_\pi(|a_j|)},\qquad
 u_j=|a_j|/g_j,\qquad \sigma_j=\operatorname{sgn}a_j ,
$$
using primes $\pi$. Take $T=O_{b,c,r}(\log(2n))$ with $g_j\mid b^T$ for all $j$ and $b^T>8(1+\max |a_j|)^2$.

When $v$ is increased by one, the signed change in the floor at level $h$ is $\sigma_j$ times the number of multiples of $b^h$ among
$$
 a_jv+p_j+\min(a_j,0)+t,\qquad 1\le t\le |a_j|.
 \tag{3}
$$
For $h\ge T$ only offsets $P_{jt}=p_j+\min(a_j,0)+t$ divisible by $g_j$ can contribute. There are exactly $u_j$ of them. Each defines the rational number
$$
 z_{jt}=-\frac{P_{jt}/g_j}{a_j/g_j}.
$$
Its denominator is prime to $b$. We call these numbers roots and reduce them modulo any power of $b$ by inverting the denominator. The corresponding event in (3) is $v\equiv z_{jt}\bmod b^h/g_j$. A root of coordinate $j$ has weight $\lambda_j\sigma_j$.

Within one coordinate the roots form a translated progression of length $u_j$ and step $1/u_j$ up to sign. In particular their reductions modulo $b^T$ are distinct. For two different coordinates the number of common residues modulo $b^T$ is at most
$$
 \gcd(u_j,u_{j'}). \tag{4}
$$
Indeed fix one common pair and subtract it from all other pairs. The resulting differences on the two sides are rational numbers in $(-1,1)$ with denominators dividing $u_j,u_{j'}$ respectively. Congruence modulo $b^T$ forces equality since the numerator of their difference over the product denominator has magnitude below $2u_j u_{j'}$. Such differences are multiples of $1/\gcd(u_j,u_{j'})$ in an interval of length strictly less than one, by the span of a single progression.

## 3. A residue class with nonzero weight

Write $H=1+|c|+r$, $g=\gcd(|c|,r)$, $C=c/g$, $R=r/g$, $A_j=C+jR$. Let $u_*$ be the part of $g$ prime to $b$ and $w_j$ the reciprocal of the part of $|A_j|$ supported on primes dividing $b$. At $A_j=0$ put $w_j=0$. Then $\sigma_j u_j=u_* A_j w_j$, interpreting the left side as zero at an omitted coordinate.

There exists $\eta$ bounded above and bounded away from zero in terms of $b$ alone such that for **every** integer interval $I$,
$$
 \sum_{j\in I}w_j=\eta |I|+O_b(1). \tag{5}
$$
Indeed primes $\pi\mid b$ dividing $R$ never divide $A_j$. For each other prime of $b$ expand
$$
 \pi^{-v_\pi(|A_j|)}=1+\sum_{h\ge1}(\pi^{-h}-\pi^{1-h}){\bf1}_{\pi^h\mid A_j},
$$
taking the left side to be zero at $A_j=0$. Multiply the expansions. The sum of absolute coefficients is at most $2^{\omega(b)}$, with $\omega(b)$ the number of distinct prime divisors. Each term uses one residue class modulo the product of its prime powers by coprimality. Counting in $I$ costs at most one unit of error per coefficient. The mean $\eta$ is the product of $\pi/(\pi+1)$ over the primes used. If there are no such primes, $A_j=0$ cannot occur and the mean is one.

Set $S_i=\sum_{0\le j<i} A_j w_j$. Summation by parts in (5) gives
$$
 S_i=\eta\{Ci+Ri(i-1)/2\}+O_b(|C|+Ri).
$$
Write $H_1=1+|C|/R$. For $i\ge 2H_1$,
$$
 S_i/A_i=\eta i/2+O_b(H_1).
$$
For $i<2H_1$ with $A_i\ne0$, the ratio is $O_b(H^2)$ directly by bounding the sum and using $|A_i|\ge1$.

If every residue class of roots modulo $b^T$ has zero total weight, summing all classes gives $A_i S_k=A_k S_i$. If $A_i=0$, this is impossible for $k$ large since $i>0$ and all terms of $S_i$ are negative. Thus for $k$ above a sufficiently large constant times $H^2$ we must have
$$
 i\ge2H_1,\qquad t=k-i=O_b(H_1),\qquad i\ge k/2 .
$$
The last $t$ coordinates have positive slopes, and
$$
 \sum_{i\le j<k} A_j w_j=S_k-S_i=t R S_i/A_i\gg_b t R i .
$$
Choose $j_0$ in this range with $v=u_{j_0}/u_*\gg_b Ri$. Also $v\ll_b Ri$.

Consider each of the $u_*v$ different residues supplied by this coordinate. Its positive weight $a_i$ can only be canceled by earlier positive slopes at indices $j<i$, each with weight $-tr$. Therefore each such residue must see at least $a_i/(tr)\gg i/t$ earlier coordinates. By (4) the number of incidences with earlier positive coordinates, divided by $u_*$, is bounded above by
$$
 \sum_{0\le j<i}\gcd(A_j,v)
 \le \sum_{z\mid v}z(i/z+1)
 \le 2(i+v)\sqrt v .
$$
Here $\gcd(R,v)=1$ because $v$ divides $A_{j_0}$, and the divisor count follows by pairing divisors. Consequently $vi/t\ll_b(i+v)\sqrt v$, which implies $i\ll_b Rt^2\ll_b H^2$. This contradicts the choice of the constant in $k_0$. Some residue class has nonzero weight.

## 4. Changing just the carries of one class

Set $M=\max_j\min\{h:g_j\mid b^h\}$ over the nonzero coefficients. This can exceed $\max_j\nu_b(a_j)$ for composite $b$. Refine the nonzero-weight class from Section 3 one digit at a time, always retaining a subclass of nonzero total weight. Its size starts at most $n$. There are at most $n-1$ strict decreases along the chosen path. There is therefore a level $t\ge T$ with no split over the next $M+2$ digits, with $t\le T+n(M+2)$, by using disjoint groups of this length.

Put $h=t+M$, and let $z$ be any one of the retained roots. Take the least nonnegative representatives
$$
 V\equiv z+b^h\bmod b^{h+1},\qquad
 V'\equiv z+b^{h+1}\bmod b^{h+2}.
$$
Use $f=T+n(M+2)+2M+4$, enlarging it if desired. The two candidates agree modulo $b^h$, so all floor changes at levels at most $h$ agree. For a root outside the retained class no level above $h$ contributes to either candidate, since $b^h/g_j$ is a multiple of $b^t$. For a retained root $z_{ju}$, with $u$ denoting its original offset index, the corresponding integer in (3) is $a_j(V-z_{ju})$ or $a_j(V'-z_{ju})$. Their orders are $h+\nu_b(a_j)$ and $h+1+\nu_b(a_j)$ since the first differing digit of each difference is 1. All orders are below $f$, so (1) holds for both candidates.

For any integer $y$,
$$
 s(y\bmod b^f)=y-D\sum_{h'=1}^{f}\lfloor y/b^{h'}\rfloor-\lfloor y/b^f\rfloor .
$$
It follows that the weighted change at $V'$ minus the weighted change at $V$ is $-D$ times the retained weight. At least one candidate gives (2). This proves the lemma. $\square$

The [carry tests](verify_affine_carries.py) include the obstruction from nonunit slopes. The [root tests](verify_affine_roots.py) check the signed changes, intersections and composite-base depth correction on finite examples. The estimates for arbitrary lengths use the argument above.
