# A common interval of small steps with a test for injectivity

Fix $b\ge2$, $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$, $F(x)=x+s(x)$, and $T_e(x)=F(x)+e$ with fixed $e\ge0$. Permitted inputs have $x+e>0$. For a start $y$ on the label of $z$ let $D_y(z)$ denote the distance from $z$ to the nearest visit on the orbit from $y$ with phase $z+e\bmod m$. Write $\ell$ for the period of this label under doubling.

## 1. Statement

Put $B_0=1$, $B_{n+1}=b^{B_n}$ and $j=\log_b^* M=\min\{n:M\le B_n\}$. Put
$$
 l=\log_b j,\qquad t=\lfloor l/(\log l)^2\rfloor,\qquad
 u=\lfloor j/(\log j)^2\rfloor,\qquad p=57D .
$$
For every sufficiently large $M$ there is a **single cut** $Y$ in
$$
 M<Y<M+2M b^{-u} \tag{1}
$$
with the following properties. For every permitted start $x\le M$ let $z_0(x)$ be its first visit at or above $Y$, and set $z_i(x)=T_e^i(z_0(x))$. For some constant $C_b$ and every $C_b\le i\le t$ all these visits lie in (1), and
$$
 \begin{aligned}
 s(z_i(x))+e &= j+O_b(j/(\log j)^2),\\
 D_y(z_i(x)) &\le \frac{\ell}{2}j+O_b(j/(\log j)^2) \tag{2}
 \end{aligned}
$$
whenever $x,y$ are on the same label. If they never meet, then at the **very same visits**
$$
 D_y(z_i(x))\ge D l-O_b(l/\log l). \tag{3}
$$
For the first fixed $i=C_b$ the error in (3) can be taken to be $O_b(\log l)$. Moreover if the phases of $z_0(x)$ and $z_0(y)$ differ, then
$$
 D_y(z_i(x))\ \ge\ \frac{j}{(1+l)^{3p+12}} . \tag{4}
$$
All constants implicit in these estimates allow a sufficiently large starting threshold depending on $e$.

In particular the liminf of $D_y(z)/\log_b^*z$ on each prescribed phase is at most $\ell/2$, and the liminf of $D_y(z)/\log_b\log_b z$ is zero. The upper bound uses a region of very small displacement. The lower bound uses the injective list argument from [CommonSpacing](CommonSpacing.md) inside this region. The scales $\log_b j$ and $j$ in (2)–(3) differ, so their coexistence gives no contradiction.

## 2. Placing an extremal prefix in a short interval

Write $h=\lfloor\log_b M\rfloor$, $H=h-u$, and take $A=V b^H$ to be the first multiple strictly above $M$. Then $E=e+s(V)\le e+D(u+2)$. For large $M$, every permitted step below $A+b^H$ has size at most $2D(h+1)$ by digit length.

Use $K=100b j$. From [SparseBoundary, Section 1](SparseBoundary.md) use the integers
$$
 M_0=0,\qquad M_n=M_{n-1}+b^{\lfloor(M_{n-1}+n+1)/D\rfloor}
$$
with $s(M_n)=n$, $F(v)\le M_n+n$ for $0\le v\le M_n$, and $\min\{n:M_n\ge X\}=\log_b^* X+O_b(1)$. Take the least $n$ with
$$
 M_n b^K\ge 4D(h+1),\qquad A'=A+M_n b^K,\qquad E'=E+n .
$$
We have $n=j+O_b(1)$, since $h^{1/2}\le 4D(h+1)/b^K\le h$ eventually and $\log_b^*h^{1/2}=j+O_b(1)$ by the tower definition. The minimality of $n$ gives $M_{n-1}<4D(h+1)b^{-K}=o(h)$. Thus $\log_b(M_n+1)=o(h)$ by the recurrence, and $A'+b^K<A+b^H$.

Every trajectory starting at most at $M$ first enters $[A',A'+b^K)$ at an offset $O_b(j)$. Indeed the step from below $A$ cannot cross $A'$. For a last input $A+v b^K+r$ below $A'$ with $0\le r<b^K$ and $v<M_n$, the crossing offset is bounded above by
$$
 -(M_n-v-1)b^K-1+s(v)+DK+E
 \le n+DK+E ,
$$
using $s(v)\le M_n+n-v$. Even an attempted skip is excluded by this estimate. Throughout $[A',A'+b^K)$ the local map is $T_{E'}$.

## 3. Obtaining a short list at this prescribed starting drift

Choose
$$
 d_0=E'+u,\qquad Q=b^a\text{ the least power at least }3j,\qquad
 c=Q-Da-30D,\qquad k_*=2a+2,\qquad k_0=k_*+c-d_0 .
$$
Here $d_0=j+O_b(j/(\log j)^2)$ and $k_0$ lies between $j$ and $4bj$ for large $j$. At the auxiliary parameters $(c,k_*)$ the full first-exit image at $b^{k_*}$ on inputs in $[0,c+Dk_*)$ has size $O_b(a^p\log(2+a))$ by [SparseClocks](SparseClocks.md). The full first-exit image $S_0$ at $(d_0,k_0)$, on inputs in $[0,d_0+Dk_0)$, therefore has
$$
 |S_0|\le R=\lceil(1+l)^{p+1}\rceil .
$$
This is the descent of [NaturalRanks, Section 1](NaturalRanks.md) at its shortest allowed exponent. Explicitly, on decreasing a drift $d$ by one and increasing its exponent $k$ by one, each allowed input lies below $b^k$ in our parameter range. The next child block, beginning at $b^k$, receives offsets below $d-1+Dk$ and acts with drift $d$. Thus the image size can only decrease. Iterating $c-d_0$ times proves the claim. We use this step because $j$ itself has no required proximity to a power of the base.

## 4. An injective list and its last test

Put
$$
 L=\left\lfloor\frac{j}{(1+l)^{p+5}}\right\rfloor .
$$
Use the sequence of options $\tau=1,\ldots,L$ with
$$
 k_i=k_{i-1}+\tau,\qquad d_i=d_{i-1}+1-D\tau .
$$
For each choice follow every current offset to its first exit at $b^{k_i}$ under $T_{d_i}$ and subtract that boundary. Take a choice reducing the cardinality whenever one exists. Stop when none exists, leaving the full menu for one final test. With at most $R$ blocks after the initial one including that test, $DRL=o(u)$, $d_i=E'+u+O_b(RL)$, $d_i>E'$ and
$$
 d_i+Dk_i=d_0+Dk_0+i\le C_0 j
$$
for a constant $C_0=C_0(b)$, say $C_0=4bD+4$. In particular every offset lies in $[0,C_0j]$. For the list $S$ just before the test, [DigitSteering, Theorem 2 and (8)](DigitSteering.md) imply
$$
 |F(v)-F(w)|\ge Dl-O_b(\log l)
 \qquad (v,w\in S,\quad v\ne w,\quad v\equiv w\bmod m). \tag{5}
$$
Indeed a bounded-time merger would reduce the number of exits for one of the choices. All such times are far below the boundary.

Let $J=10(C_0+b+1)$ and $W=j/(1+l)^{3p+12}$. Exclude trial drifts $d$ for which
$$
 |v-w+n d|\le 2W\quad
 (v,w\in S,\quad 1\le|n|\le J).
$$
At most $O_b(R^2(W+1))=o(L)$ choices are lost. For larger $|n|$ the distance is already at least $j$. Next set $C=b^{\lceil(2p+16)\log_b l\rceil}$ and require every $v+nd$, $1\le n\le t+J$, $v\in S$, to lie at distance greater than $2l^4$ from $C\mathbb Z$. The excluded fraction per test is
$$
 O_b\big((l^4+n)/C+C/L\big)
$$
by the period $C/\gcd(C,nD)$ and $\gcd(C,D)=1$. Its sum over $R(t+J)$ tests tends to zero. Thus some final drift obeys all the exclusions.

For this drift write $X_n(v)=T_d^n(v)$. Through time $t+J$ all positions remain $O_b((t+J)j)$ by the digit bound and therefore
$$
 X_n(v)=v+nd+O_b((t+J)l).
$$
Distinct counts give distances at least $W$. For equal counts from distinct entrances of the same phase, if $|v-w|>l^3$ the bound is already larger than (3). Otherwise at each input from time one onward the two positions share a $C$-block. Subtracting the common prefix, the digit sums differ by at most $D\log_b C=O_b(\log l)$. Starting from (5) the total loss is $O_b(t\log l)$, and only $O_b(\log l)$ through any fixed time. This proves the asserted lower estimates in local coordinates.

## 5. Actual entrances and the nearest phase

If the last block has number $r$, choose a prefix $U_r$ of weight $d_r-E'$ with nonzero units digit by filling the lowest digits with maximal values and then a possible partial digit. Set $U_{i-1}=U_i b^{\tau_i}-1$ going backwards. The blocks start at $A'+U_i b^{k_i}$, have the prescribed local drifts, and are consecutive. They fit in $[A',A'+b^K)$ since
$$
 k_r+(d_r-E')/D+2=k_0+u/D+r/D+2<K .
$$
The first start of these blocks is at least $b^{k_0}$ past $A'$. By Section 2 the first entry after $A'$ precedes it. Subsequent steps up to this start have size at most $DK+E'=O_b(j)<b^{k_0}$. The prefix immediately before the first block has weight one less, so the actual first offsets are in $[0,d_0+Dk_0)$. Thus all test entrances lie in $S$. The final block start is the desired $Y$.

Take $C_b=J/2$. At each designated visit, every second trajectory has already visited the prescribed phase in this test block at a position strictly below the first point, and has another such visit strictly above it by time $t+J$. Indeed initial offsets are at most $C_0 j$, all observed steps have size $d+O_b(l)=j+O_b(j/(\log j)^2)$, and each waiting time to the prescribed phase is at most $\ell\le b$. These bounds and the definition of $J$ give both margins. The nearest distance is bounded by half the gap between bracketing phase visits, which is at most $\ell(d+O_b(l))$. Visits outside this segment cannot improve the minimum. This proves (2). Distinct nonmeeting starts have distinct entrances. At equal counts matching phases require equal entrance phases. The estimates in Section 4 therefore prove (3)–(4). Finally $A+b^H\le M+2b^H\le M+2M b^{-u}$.

The proof places a low-drift interval for every sufficiently large $M$. Its relative length bound in (1) does not give a fixed power saving $M^{1-\delta}$. For the separate simultaneous relative approach on a longer step scale see [RelativeSpacing](RelativeSpacing.md).

The [finite examples](verify_spacing.py) check extremal prefixes, block placement, and first-exit rank descent by direct iteration.
