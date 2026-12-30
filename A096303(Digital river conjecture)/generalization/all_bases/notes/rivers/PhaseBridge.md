# Merging any finite list of early first passages

The [finite construction](FiniteBridge.md) now gives the same placement with an explicit step count independent of the depths. The proof below also illustrates the use of a drift designed for a whole interval.

Write $b\ge4$, $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$, $F(x)=x+s(x)$ and $T_e(x)=F(x)+e$ for a fixed integer $e\ge0$. The **phase** of a physical position $x$ is $x+e\bmod m$ and its **label** is the doubling cycle of that phase. Fix one nonzero label $\mathcal R$ of length $\ell$.

This note gives an unequal-time ending for any finite first-passage table on the unit clock, provided that every passage is at least one clock early. No prescribed differences between the leads are needed. The construction also works when $\gcd(b,\ell)=1$. It uses the actual position inside a row to choose which trajectory gets an extra digit sum, so the restriction in [PhaseSymmetry](../common/PhaseSymmetry.md) does not apply.

The ending is unconditional. Bringing all earlier orbits to such a table is a separate issue. [PhaseBridgeEntry](PhaseBridgeEntry.md) gives a sufficient entry condition, including a reason that a lead of zero is excluded at the critical coefficient in sufficiently large bases under the exit hypothesis.

## 1. Statement

Fix an integer $A$. Take **any finite set** of pairs $(\tau,w)$ with
$$
 \tau\ge1,\qquad w\ge0,\qquad
 \zeta=1-A-\tau-w\bmod m\in\mathcal R .
$$
Choose a target $\eta\in\mathcal R$ and assign to each pair the unique $1\le k\le\ell$ with $2^k\zeta=\eta$ modulo $m$. Put $K=\ell+2$.

**Theorem.** For arbitrarily large $h$, even in any prescribed arithmetic progression of positive integers, there are a multiple $Y$ of $P^2$, $P=b^h$, and an integer $N$ such that

* the effective drift on the block $[Y-P^2,Y)$ is $P-Dh-A$, meaning that $T_e(Y-P^2+z)=Y-P^2+T_{P-Dh-A}(z)$ for $0\le z<P^2$,
* the following points coincide for the entire list,
$$
 \boxed{\quad T_e^{\,N+k}\big(Y-\tau P-1-w\big).\quad} \tag{1}
$$

In particular we may use all pairs of the given label in any fixed rectangle $1\le\tau\le T$, $0\le w\le W$. The differences of the step counts in (1) are exactly the differences of the corresponding $k$'s. Repetitions of a phase cause no difficulty.

Here is the connection to the comparison. In the block before $Y$ write the local position as $(i+1)P-1-x$. For $0\le x<P$ its tentative depth after one step is $x'=F(x)+A-s(i)$ at clock $i+1$. A first output $P+w$ at clock $P-\tau$ is precisely $Y-\tau P-1-w$. With the deadline tag $\xi$ of [CriticalPassages](../comparison/CriticalPassages.md), at speed one,
$$
 2^{-\tau}\xi\equiv \tau+w+A-1,\qquad
 \zeta\equiv-2^{-\tau}\xi\pmod m.
$$
The minus sign comes from the depth coordinate. The physical phase at the hit determines the correction in (1).

## 2. Programming translations in decreasing order

For positive $j$ put $j^\circ=j/b^{\nu_b(j)}$, removing all whole factors of $b$. We need the following consequence of [MultipleSums](MultipleSums.md).

**Lemma.** Fix $n\ge1$ and prescribe any multiples $T_j$ of $D$ for $1\le j\le n$ subject only to $T_j=T_{j^\circ}$. There are positive multiples $Z,v$ of $D$ with
$$
 s(jZ)-v=T_j\qquad(1\le j\le n). \tag{2}
$$

**Proof.** For each $i\le n$ with $b\nmid i$, the two strings $W_i^+,W_i^-$ of MultipleSums give a difference $D$ in coordinate $i$ and zero in every earlier coordinate. On indices not divisible by $b$ the matrix of differences divided by $D$ is triangular with diagonal one. It realizes $(T_j/D)_{b\nmid j}$ as an **integer** linear combination. The other coordinates follow from $s(bz)=s(z)$.

To implement a signed difference $s(jU)-s(jW)$, choose a sufficiently large power $B=b^l$ and use a slot for $U$ and another for $B^8-1-B^2W$. By [WindowChange, Section 1](WindowChange.md), their combined digit sum after multiplication by $j$ is $8Dl+s(jU)-s(jW)$. Exchange $U,W$ for a negative sign. Concatenate as many copies as needed, with enough padding that the products through $n$ do not overlap, and include one zero difference. The sum of the baselines is $v$. The result $Z$ is positive and $Z\equiv s(Z)=v+T_1\equiv0\bmod D$. $\square$

## 3. A small integer recursion

Let $d\to\infty$ through positive integers with $d\equiv1\bmod D$. Eventually $d$ will be the last local drift. Fix a constant $d_0>e$ with $d_0\equiv2-A\bmod D$. Choose a sufficiently large constant $R$ in the class $1-d_0\bmod D$. Further conditions on $R$ for the height progression are given in Section 5.

Let $q\ge1$ be a sufficiently large fixed integer and set $n=b^{q+1}-1$. Start one integer for each pair at
$$
 r_n=R+A+F(w)+s(\tau).
$$
Read $j=n,n-1,\ldots,1$. With $u=\tau-1-(n-j)$ use
$$
 r_{j-1}=F(r_j)+T_j+c_{\tau,j},\qquad
 c_{\tau,j}=
 \begin{cases}
 d_0+A+s(u-1),&u\ge1,\\
 0,&u\le0 .
 \end{cases} \tag{3}
$$
We construct the translations of (2) so that all inputs $r_j$ for $j\ge1$ are nonnegative and the outputs are
$$
 r_0=-(K-k)d+O(\log d). \tag{4}
$$
Constants may depend on the finite list and all the fixed data. The computation of $T_j$ is done on (3) alone, before choosing $Z,v$.

First use $T_j=0$ until all $u\le0$. This takes at most $\max \tau$ steps and all residuals stay nonnegative for sufficiently large $R$. Once $u\le0$ on a trajectory,
$$
 r_j\equiv-2^{n-j+1}\zeta\pmod m . \tag{5}
$$
Indeed at the start $r_n\equiv-2\zeta-(\tau-1)$ by the choices of $R,d_0$. For $u\ge1$ the correction $c_{\tau,j}$ is $u+1\bmod m$, so an extra term $-u$ becomes $-(u-1)$ on the next step. All other terms double the residue or add zero. This gives (5) even for $\tau=1$.

### Giving one group the required additional distance

Above $b^q+1$ reserve at least as many disjoint consecutive pairs $j,j-1$ as there are members of the list, with neither index divisible by $b$, after the first steps just described. This is possible by taking $q$ large. Each of these coordinates is free in (2), since multiplying it by $b$ would exceed $n$. Use zero at all unused indices in this part.

Initially every member is unassigned. Throughout this part the unassigned members have bounded nonnegative residuals, and the assigned members have residual $k d+O(\log d)$ with their respective $k$. At an available pair, if any are unassigned, take
$$
 a=\min_{\rm unassigned} F(r_j).
$$
Every member attaining this minimum has the same $\zeta$ by (5), since $2$ is invertible modulo $m$. Use their common $k$ and put
$$
 \lambda=\lfloor kd/D\rfloor,\qquad
 C=\gamma b^\lambda,\qquad 1\le\gamma\le D,\quad \gamma\equiv a+1\pmod D .
$$
Set
$$
 T_j=C-1-a,\qquad T_{j-1}=\gamma-C .
$$
These are multiples of $D$. Exactly the minimizers go to $C-1$ at the intermediate step. Every other input goes to $C+z$ with $0\le z=F(r_j)-a-1=O(d)$, using that every assigned residual is large. Since $z<b^\lambda$, the second step gives
$$
 \begin{aligned}
 F(C-1)+\gamma-C&=D\lambda+2\gamma-2,\\
 F(C+z)+\gamma-C&=F(z)+2\gamma .
 \end{aligned} \tag{6}
$$
The first group has now acquired $kd+O(1)$ and is marked assigned. The others retain the asserted bounds. A zero translation between pairs has the same preservation property by $s(O(d))=O(\log d)$. The number of steps is fixed, so induction justifies these bounds and assigns the entire list. In particular even distinct members requiring the same $k$ can be treated at separate pairs.

### The repeated multiples of the base

Put $E=D\lfloor Kd/D\rfloor$. At $j=b^q+1$ use $T_j=qE$. For $1\le j\le b^q$ set
$$
 T_j=\begin{cases}-E,&j=1,b,\ldots,b^q,\\0,&\text{otherwise}.\end{cases}
$$
The special positive translation is free. The negative translations are exactly one complete family with $j^\circ=1$. All other repeated coordinates in (2) have translation zero. The $q$ subtractions before $j=1$ are paid for by the positive translation, so all inputs are nonnegative. The final subtraction gives (4), since the intervening digit sums are $O(\log d)$. This proves the claim for (3).

## 4. Two actual carries

Choose the drift $d\equiv1\bmod D$ and clock $n_*$ from [SingleDrift](SingleDrift.md) with size parameter $J\to\infty$. For all bounded row indices $a\ge0$ and nonnegative offsets $z=ad+O(\log d)$, it gives equality of $T_d^{n_*-a}(z)$ whenever the residues $2^{-a}(z+d)\bmod m$ agree. In particular $n_*\to\infty$ and $n_*\le J$.

Use (2) on the translations already chosen. Take a power $B=b^L$ strictly above every input $r_j$ in (3), and set
$$
 W=BZ,\qquad
 \Lambda=(W+v-d+1)/D,\qquad
 X=U b^\Lambda,\qquad
 H=X-nW-R,\qquad h=H/D . \tag{7}
$$
Here $U$ has nonzero final digit and $s(U)=d-d_0$, for instance a repunit. Increase $L$ at will, so $\Lambda$ is a large positive integer and $b^\Lambda>2(n+2)(W+v+d+R)$. The congruences in (7) give an integral $h$ because $W\equiv0$ and $U\equiv R\bmod D$. Take $P=b^h$. The parameters can and will be so large that $X=H+nW+R=O(h)$ and $X+b^\Lambda<P$.

For the outer boundary take a repunit $V$ of length $d_0-e$ and put
$$
 \theta=(P-H-A+1-d_0)/D,\qquad Y=V b^\theta P^2 .
$$
The exponent is integral and positive. The prefix $V b^\theta-1$ has effective drift $P-H-A$, and the prefix after the change has effective drift $d_0$ over width $b^\theta P^2$. In particular the local drift at $Y+X$ is $d_0+s(U)=d$ over width $b^\Lambda$.

From a listed point $Y-\tau P-1-w$ one actual step gives
$$
 Y-(\tau-1)P+y,\qquad y=H-1-A-F(w)-s(\tau).
$$
Indeed the digit sum of the local input in the preceding block is $2H-s(\tau)-s(w)$. Thus $p=X-1-y=nW+r_n$. At each subsequent input use
$$
 Y-\max(u,0)P+y,\qquad p=X-1-y=jW+r_j .
$$
As long as $j\ge1$ we have $0\le p<b^\Lambda$ and $0\le y<X<P$. Hence
$$
 s(y)=d-d_0-1+D\Lambda-s(p),\qquad
 s(p)=s(jZ)+s(r_j).
$$
For $u\ge1$ the offset update is $y'=F(y)-A-s(u-1)$ by complementation below the outer boundary. Once $u\le0$ it is $y'=F(y)+d_0$. In both cases
$$
 p'=F(p)-(d+D\Lambda-1)+c_{\tau,j}
    =(j-1)W+F(r_j)+T_j+c_{\tau,j}.
$$
This proves the physical realization of (3) by induction, including the step at $j=1$. When $\tau=1$ the very first step lands above $Y$ and all subsequent corrections $c_{\tau,j}$ vanish.

After $n+1$ actual steps from each listed point the positions are $Y+X+z$, where
$$
 z=-1-r_0=(K-k)d+O(\log d)>0 .
$$
The physical phases there are $2^{n+1}\zeta$. They are also $z+d\bmod m$. With $a=K-k$ the corrected residues are all $2^{n+1-K}\eta$. Thus SingleDrift makes the points equal in $n_*-K+k$ further steps. These steps remain below offset $b^\Lambda$, by increasing $L$ so that $b^\Lambda>J^3$ and using the bound $d+O_b(\log J)$ on increments below $J^3$. This proves (1) with $N=n+1+n_*-K$. All placements used the one fixed external $e$.

## 5. Prescribing the height progression

To prescribe $h\equiv h_0\bmod M$, write $M=M_1M_2$ where $M_1$ is supported on primes dividing $b$ and $(M_2,b)=1$. At the beginning impose also $R\equiv-Dh_0\bmod M_1$. This is compatible with $R\equiv1-d_0\bmod D$. Choose $L,\Lambda$ so large that $M_1$ divides both $B$ and $b^\Lambda$. This gives the desired congruence modulo $M_1$.

For the other part we need
$$
 U b^\Lambda\equiv nW+R+Dh_0\pmod{D M_2}.
$$
The required class of $U$ agrees with $d-d_0$ modulo $D$. Take $a\ge2$ with $b^a\equiv1\bmod D M_2$. Use a units digit $1$ and put the other $d-d_0-1$ ones at distinct positions $ai+\epsilon_i$, $1\le i<d-d_0$, $\epsilon_i\in\{0,1\}$. The resulting residue is $d-d_0+D\sum\epsilon_i$ modulo $D M_2$. These choices suffice for large $d$. They do not change any of the translations or digit sums used above. This proves the progression assertion. $\square$

The [integer checks](verify_phase_bridge.py) test the translations, the changes of sign, and the step counts in reduced coordinates. They do not construct the enormous physical positions of the asymptotic argument or certify an entry hypothesis.
