# A crossing bound for every nonzero label

Let $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$ and $F(x)=x+s(x)$. Suppose $m>1$. For any integer $a\le1$ consider nonnegative integral paths
$$
 x_{i+1}\le F(x_i)+a-s(i),\qquad x_i-i+a-1\ne0\pmod m . \tag{1}
$$
The hypothesis is imposed at every input. In particular the phases need not follow a prescribed order.

**Theorem.** At fixed $b$ there is a $c_b>0$ such that, from $o(P)$ with $P=b^h$, even $P/b+c_b P$ consecutive steps cannot reach $P-o(P)$ as $h\to\infty$. The initial nonnegative clock is arbitrary. In particular a path cannot reach $bP-o(P)$ in $P$ steps. At a critical coefficient $a_*\le1$ the fastest limiting speed of [CriticalSpeed](CriticalSpeed.md) is therefore at most 1, on any nonempty union of nonzero cycles, for either rule with unit clock.

We give a hand estimate for all $b\ge64$ and one exact finite calculation below that cutoff. Section 5 gives a bound on how often a group in [RowRegions](../rivers/RowRegions.md) can repeat rows.

## 1. A sufficient inequality

For $0<r<1$ use the cost of [CrossingCost, Sections 1–2](CrossingCost.md),
$$
 \begin{gathered}
 L=\sum_{j=0}^D r^j,\quad G(j)=j+{\bf1}_{j\equiv1\pmod D}\quad(j>0),\\
 C(0)=0,\qquad C(y)=\min_{0\le x<y}\big(C(x)+r^{s(x)+1-G(y-x)}\big),\\
 B_k=C(b^k-1),\qquad H(t)=\min\{r^{-G(t+1)},r^{-3}(r^{-t}-1)\}.
 \end{gathered}
$$
The full permitted increment in (1) is never $1\bmod D$. Thus a positive jump $j$ satisfies $G(j)\le s(x)+a-s(i)$. Monotonicity of $C$ handles all other steps, giving
$$
 C(x_{i+1})-C(x_i)\le r^{1-a}r^{s(i)}. \tag{2}
$$
It suffices to prove, for all $h\ge1$,
$$
 B_{h+1}\ \ge\ (L+\sigma)L^{h-1},\qquad
 \sigma=\begin{cases}1/20&b\ge64,\\1/100&b<64.\end{cases} \tag{3}
$$
Indeed a block of $b^j$ consecutive clocks has weight at most $L^j$ by reduction to its low digits. Moving an endpoint by $o(P)$ changes $C$ by $o(L^h)$ since $C(y+1)-C(y)\le r^{-1}r^{s(y)}$. Choose $c_b=b^{-k}$ with $L^{2-k}<\sigma/2$. The available weight in the theorem is at most $L^{h-1}+L^{h-k}$ for $h\ge k$. This contradicts (3) at height $h-1$ for large $h$. The speed assertion uses attainment of the fastest line in CriticalSpeed and its restriction to powers of $b$.

For both choices of $r$ below, $D(1-r)\ge r$. A path of jumps of length $D$ and monotonicity give $C(t)\le r^{1-D}+rt/D$, as every positive multiple of $D$ has digit sum at least $D$. Consequently
$$
 E_k=\sup_{t\ge0}\{C(t)-r^{kD}H(t)\}\le r^{1-D}+k+1. \tag{4}
$$
In fact $H(t)\ge r^{-t}-1$ and for $t\ge kD$ the increase per step of $r^{kD}(r^{-t}-1)$ is at least $r/D$.

## 2. Joining lower bounds on adjacent blocks

On $0\le t<b^k$ call $V_k$ admissible if $V_k(0)\le0$ and
$$
 V_k(y)-V_k(x)\le r^{s(x)+1-G(y-x)}\quad(0\le x<y<b^k).
$$
This implies $V_k\le C$ by induction. We allow negative values and decreases. Put $W_k=V_k(b^k-1)$. If $\mu_k\ge0$ satisfies
$$
 V_k(t)-r^{kD}H(t)\le\mu_k\qquad(0\le t<b^k), \tag{5}
$$
then the following is admissible at the next scale, with $W_{k+1}=L(W_k-\mu_k)$,
$$
 V_{k+1}(j b^k+t)
 =(W_k-\mu_k)\sum_{i<j}r^i+r^j(V_k(t)-\mu_k),\quad 0\le j\le D . \tag{6}
$$
All sums of digits or weights with index $i<j$ start at zero. Within a block the assertion follows by scaling. For a jump ending at $N+t$ with $N=j b^k$, $j>0$, starting below $N$, the new increment from $N-1$ to $N+t$ is at most $r^{j+kD}H(t)$ by (5). This is at most the cost of the direct jump from $N-1$. For a start $N-d$ with $d\ge2$ it is at most the **difference** of the two costs from $N-d$ to $N+t$ and to $N-1$. Indeed $s(N-d)\le j-2+kD$, $G(d+t)\ge d+t$ and $G(d-1)\le d$, giving a difference at least $r^{j+kD-3}(r^{-t}-1)$. Apply induction in the destination block to the jump ending at $N-1$. Finally (6) at zero is nonpositive.

## 3. Two digits for all large bases

Take $b\ge64$, $\lambda=5/3$, $\beta=\lambda/b$, $r=e^{-\beta}$ and $A=1+0.43\beta$. Write
$$
 t=(u+1)b-1-v,\quad 0\le u,v\le D,\qquad
 V_2(t)=A\sum_{i<u}r^i-\beta r^u\psi(v),\qquad
 \psi(v)=v+\tfrac12{\bf1}_{v>0}.
$$
We record the elementary bounds $\beta<0.02605$, $r^D<0.195$, $5<e^\lambda<5.3$ and $L>31$. These follow from $D\beta\ge105/64$, $1-e^{-\beta}\le\beta$ and the exponential series (through degree eight with the remaining terms bounded geometrically suffices).

### 3.1. Cost of a jump

For a jump to the digit pair $(u+\ell,w)$ set $j=b\ell+v-w>0$, $\chi={\bf1}_{j\equiv1\bmod D}$, $z=\beta v$, $y=\beta w$. After division by $r^u$ admissibility requires
$$
 A\sum_{i<\ell}r^i+\beta(\psi(v)-r^\ell\psi(w))
 \le \exp\{\lambda(\ell-1)+2z-y+\beta\chi\}. \tag{7}
$$
At zero $V_2$ is negative.

* For $\ell=0$ the left side is at most $z-y+\beta/2$. For $p=z-y$ the minimum of $e^{-\lambda+2p}-p$ is $(1+\log 2-\lambda)/2>\beta/2$, using $\log 2>0.693$ from the first three terms of the series for $2\operatorname{arctanh}(1/3)$.
* For $\ell=1$ the tangent to the exponential at $-\beta$ bounds the right side below by $r(1+\beta)+\beta r(2v-w+\chi)$. We have $r(1+\beta)\ge1-\beta^2/2$ and
$$
 r(2v-w+\chi)-\psi(v)+r\psi(w)
 =(2r-1)v+r\chi-\tfrac12{\bf1}_{v>0}+\tfrac r2{\bf1}_{w>0}
 \ge\min(2r-1.5,r/2)>0.43+\beta/2 .
$$
Here $v=w=0$ forces $\chi=1$.
* For $\ell\ge2$ take the tangent at zero, bound the geometric sum by $\ell$ and use $1-r^\ell\le\ell\beta$. The right side minus the left side is at least
$$
 (\lambda-1)(\ell-1)-(0.43\ell+0.5)\beta-\lambda\ell\beta>0 .
$$

### 3.2. Loss at the first two boundaries

Put $M=W_2-L=A(L-r^D)-L$. We have
$$
 M\ge0.43(1-r^D)-r^D>0.15 .
$$
For $k=2,3$ and $0\le t<b^2$ we claim
$$
 M-V_2(t)+r^{kD}H(t)\ge
 \begin{cases}0.1& k=2,\\ -1& k=3.\end{cases} \tag{8}
$$
A lower bound for the left side is
$$
 0.43(1-0.195)-0.195-0.195^k-uA+r^u z+e^{\lambda(u+1-k)-z}.
$$
For $u<k-1$ drop the last two terms. For $u=k-1$ their sum is at least $r^u(1+u\beta)\ge1-(u\beta)^2/2$, by minimizing in $z$. For $u=k$ it is at least $1+\lambda-k\beta\lambda$, by the tangent at zero and $z<\lambda$. For $u\ge k+1$ the exponential alone exceeds $uA$ since $e^{\lambda(u-k)}>uA$. Substitution gives (8), including the closest case $k=2,u=1$, with lower bound $0.113125-0.43\beta-\beta^2/2>0.1$.

Use (6) with $\mu_2=M-0.1$, giving $W_3=L(L+0.1)$. Now $\mu_3=1.1$ works by (8) since $V_3(t)=V_2(t)-\mu_2$ for $t<b^2$. For $t\ge b^2$, $V_3(t)\le C(t)$ and the linear bound used in (4) is already below $r^{3D}(r^{-t}-1)$. At $b^2$ the latter exceeds $e^{\lambda(b-3)}-1$ while the former is less than $b+8$, and the gap increases thereafter.

For $k\ge4$ take $\mu_k=r^{1-D}+k+1$ by (4). Thus for $h\ge2$,
$$
 \frac{B_{h+1}}{L^{h-1}}\ge
 L+0.1-\frac{1.1}{L}-\sum_{k\ge4}\frac{r^{1-D}+k+1}{L^{k-2}}
 \ge L+0.1-\frac{1.1}{L}-\frac{5.3+5+1/(L-1)}{L(L-1)}
 > L+0.05 .
$$
Together with $W_2=L+M$ this proves (3).

## 4. The remaining finite range

For $b<64$ with $m>1$ set $r=1-3/(2(b+2))$. The cost recursion in [CrossingCost](CrossingCost.md) gives $B_{k+1}\ge L B_k-(L-1)E_k$. [verify_speed_gap.py](verify_speed_gap.py) checks the following strict rational inequality in all 56 cases,
$$
 B_2-L-\sum_{k=2}^7\frac{(L-1)E_k}{L^{k-1}}
 -\frac{r^{1-D}+9+1/(L-1)}{L^6}>\frac1{100}.
$$
The minimum lower bound before comparison to $1/100$ exceeds $0.017068$ and occurs at $b=4$. The tail from $k=8$ uses (4). For $2\le k\le7$ the program checks that the linear estimate is below $r^{kD}(r^{-t}-1)$ at $t=(k+3)D$, so only smaller $t$ enter each maximum. The cost recursion stops testing jumps when the jump cost alone, even using the largest possible digit sum in the table, is at least the current minimum for that and every longer jump. All powers in the minima use a common integer denominator. This proves (3) also in the finite range. $\square$

## 5. A bound for actual repeated rows

Use the setting of [RowRegions, Section 1](../rivers/RowRegions.md) with a nonzero stable label. Let $R$ be the number of repetitions in group $q$, $0\le q\le D$, and assume $\delta+q\ge0$. Let $R_0$ count all repetitions except the first if the group starts with an arbitrary inherited negative offset. Include the first if its entry depth is $O_b(h)$ or if the group starts on the nonnegative side. Then
$$
 \limsup_{h\to\infty}R_0\le
 \frac{r^{\delta+q} L}{1+\sigma/L} . \tag{9}
$$
Indeed every counted repetition ends a separate portion of the negative comparison with $a=1-\delta-q$ starting at depth $O_b(h)$ and reaching at least $P$ tentatively. By (3) each costs at least $(1+\sigma/L-o(1))L^{h-1}$. Its available weight by (2) is multiplied by $r^{\delta+q}$. The total clock weight over the group is at most $L^h+R$, as each repeated clock contributes at most one extra unit. Since $R\le R_0+1$, division and absorption give (9).

For $b\ge64$ one has $L/b\le (1-1/5.3)/(\lambda(1-\lambda/128))<0.494$ by $1-e^{-\beta}\ge\beta-\beta^2/2$. Thus there are strictly fewer than $b/2$ counted repetitions for sufficiently large $h$. This estimate bounds their number without determining the exact delay modulo the label period.
