# Joining a finite list by two digit constructions

**Status.** Theorem (1) is proved in [Lean](../../lean/Classification/General/BridgeCycle.lean) for all $b\ge3$. This version of [PhaseBridge](PhaseBridge.md) removes the large-interval theorem [SingleDrift](SingleDrift.md) from the meeting argument. It gives an explicit bound on the extra iteration counts, independent of the depths in the list. [Finite examples](verify_finite_bridge.py) illustrate the digit identities. The proof uses no numerical certificate.

Write $b\ge3$, $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$, $F(x)=x+s(x)$ and $T_e(x)=F(x)+e$ for a fixed integer $e\ge0$. The phase of a position is $x+e\bmod m$.

## 1. Statement and construction order

Fix an integer $A$ and a nonempty finite list of $M$ pairs $(\tau_i,w_i)$ with $\tau_i\ge1$, $w_i\ge0$. Put
$$
 \zeta_i=1-A-\tau_i-w_i\bmod m .
$$
Suppose the $\zeta_i$ are on one doubling cycle of length $\ell$. Fix a target $\eta$ on it and let $1\le k_i\le\ell$ be determined by $2^{k_i}\zeta_i=\eta\bmod m$. Set
$$
 \begin{gathered}
  K=\ell+2,\qquad a_i=K-k_i,\qquad
  Q=b^q\ge\max_i\tau_i+4M+4,\qquad n=bQ-1,\\
          J=(q+1)K+\alpha+4M+4,\qquad N=n+1+2J-K .
 \end{gathered}
$$
One may take the least such $q$.

**Theorem.** For arbitrarily large $h$ in any prescribed arithmetic progression, put $P=b^h$ and $H=Dh$. There is a multiple $Y$ of $P^2$ such that the effective drift on $[Y-P^2,Y)$ is $P-H-A$, and
$$
       \boxed{\qquad
               T_e^{\,N+k_i}(Y-\tau_i P-1-w_i)
                         \text{ is independent of } i .
              \qquad}                                               \tag{1}
$$
The size of the placement can depend on every entry. The counts in (1) depend only on the base, the number of entries, the largest lead and the cycle data. Repeated phases and repeated pairs are allowed.

An empty list can always be enlarged by adding a pair with $\tau=1$ and $w$ representing $-A-\eta$ modulo $m$.

We first construct a decreasing sequence of auxiliary indices $n,\ldots,0$. It sends entry $i$ to a prescribed row $a_i$ with a nonnegative offset $y_i$. Then the increasing row indices run to $2J$. At row $J$ the offsets agree modulo $D$. Each remaining pair can be joined with one carry. The main issue is that the row construction determines digit sums used earlier on the decreasing indices. We separate out their common contribution before choosing any large multipliers.

## 2. Prescribed digit sums of multiples

For $x>0$ write $\nu_b(x)$ for the number of trailing zero digits, $x^\circ=x/b^{\nu_b(x)}$. We use a divisibility identity in place of the prime-by-prime differences of [MultipleSums](MultipleSums.md).

**Interpolation lemma.** Let $T_i\in D\mathbb Z$ for $1\le i\le L$ satisfy $T_i=T_{i^\circ}$. For every sufficiently large multiple $v$ of $D$ there exists $Z>0$ divisible by $D$ with
$$
                         s(iZ)=v+T_i\qquad(1\le i\le L).            \tag{2}
$$

Fix $1\le j\le L$ with $b\nmid j$. Choose $2^r>L$, $r\ge1$, and set
$$
 t=\gcd(j,b^r),\quad k=j/t,\quad t'=t/\gcd(t,b),\quad
                 A_1=b^r/t,\qquad A_0=b^{r-1}/t'.
$$
Here $k$ is prime to $b$ since every prime exponent in $j$ is below $r$. Also $t'\mid b^{r-1}$. For every $w>0$,
$$
           \nu_b(w A_1)-\nu_b(w A_0)
                           =\mathbf1_{\{t\mid w^\circ\}} .           \tag{3}
$$
To see this remove the common power of $b$ from $w$ and write $z=w^\circ$. For $0\le l<r$,
$$
 b^l\mid z A_1
 \iff t\mid z b^{r-l}
 \iff t'\mid z b^{r-1-l}
 \iff b^l\mid z A_0 .
$$
The second valuation is at most $r-1$ and the first at most $r$ because $b\nmid z$. Only the test at $l=r$ remains. This argument includes composite $b$.

Put $B_0=b^{2r}$, $u=\lfloor(B_0-1)/k\rfloor$. Choose $h_a\ge0$ with $1+kh_a\equiv A_a\bmod b^{2r+1}$ for $a=0,1$. Write
$$
 \Delta_i(h)=s(i(u+1+h B_0))-s(i(u+h B_0)).
$$
For $k\nmid i$ the two unshifted quotients on division by $B_0$ coincide, since $iB_0/k$ has distance at least $B_0/k>i$ from the nearest multiple. Thus $\Delta_i(h)$ is independent of $h$. For $i=kw$ the unshifted quotients are $w-1,w$. The low digits contribute a quantity independent of $h$ and the upper ones contribute
$$
                      1-D\nu_b(w(1+kh)).
$$
The valuations at $h_0,h_1$ equal those at $A_0,A_1$ after multiplication by $w$, since $wA_a<b^{2r+1}$. By (3) this gives
$$
 \boxed{\quad
       \Delta_i(h_0)-\Delta_i(h_1)=D\,\mathbf1_{\{j\mid i^\circ\}} .
       \quad}                                                       \tag{4}
$$
Indeed $k$ is a unit modulo $b$, so $(kw)^\circ=k w^\circ$.

On indices not divisible by $b$ the indicators in (4) form a triangular integer matrix with diagonal one. Taking the coordinates successively realizes all the $T_i$ by signed sums of terms $s(iU)$. The remaining indices follow by removing powers of $b$.

To realize a negative term choose $b^c>L$ and $l$ sufficiently large. Then
$$
                   s(i(b^l-1-b^c U))=Dl-s(iU).
$$
In fact separate the prefix $i-1$ and complement $b^c iU+i-1$ in the $l$ low places. The low $c$ digits of the latter number are precisely $i-1$. Concatenate the positive and complemented integers with enough padding to prevent overlaps in the products through $L$. Include a dummy complementary term with $U=0$. Its length can be increased at will, giving every sufficiently large baseline $v$ divisible by $D$. Finally $Z\equiv s(Z)=v+T_1\equiv0\bmod D$. This proves (2).

### Triangular form used in Lean

The [formal proof](../../lean/Classification/General/Interpolation.lean) needs the identity (4) only for $i\le j$. In particular it is enough to construct $A,B$ with $s(iA)=s(iB)$ for $1\le i<j$ and $s(jA)-s(jB)=D$. Here is a shorter way to deal with a composite base.

Repeatedly strip the gcd with $b$ from $j$ to get $j=kt$, where $(k,b)=1$ and $t\mid b^{r+1}$ for some $r\ge0$. Set
$$
             A_1=b^{r+1}/t,\qquad A_0=\gcd(A_1,b^r).
$$
For $0\le d\le r$ the divisibility tests $b^d\mid w A_0$ and $b^d\mid w A_1$ agree, since $w A_0=\gcd(w A_1,w b^r)$. For $0<w<t$ both products are below $b^{r+1}$. At $w=t$ the second is $b^{r+1}$ and the first is strictly smaller. Indeed equality would imply $b\mid t$, contrary to $b\nmid j$. Their valuations differ by exactly one. The [arithmetic lemma](../../lean/Classification/General/RadixSplit.lean) chooses the two upper factors $1+kh_a$ modulo $b^{r+2}$, and [the column construction](../../lean/Classification/General/Columns.lean) takes the lower power strictly larger than $jk$.

A signed sum can always be stored as the difference of just two columns. Concatenating two words with sufficient padding adds their columns on all indices through the current bound. At the new index the discrepancy still belongs to $D\mathbb Z$ because the preceding difference at index one does, by the digit congruence. Add the required multiple of the new diagonal column, exchanging its two words for a negative multiplier. At an index divisible by $b$ the previous values already suffice. Finally complement only the second word as above. This proves (2), including that the same pair of words serves every sufficiently large baseline.

## 3. The decreasing indices

Choose $d_0>e$ with $d_0\equiv2-A\bmod D$. Choose a sufficiently large $R\equiv1-d_0\bmod D$. Its size only has to guarantee nonnegativity in the initial steps below. We use the recurrence
$$
 \begin{aligned}
 r_{i,n}&=R+A+F(w_i)+s(\tau_i),\\
 r_{i,j-1}&=F(r_{i,j})+T_j+c_{i,j},\qquad u=\tau_i-1-(n-j),\\
 c_{i,j}&=\begin{cases}d_0+A+s(u-1)&u\ge1,\\0&u\le0.\end{cases}
 \end{aligned}                                                       \tag{5}
$$
Only inputs $j\ge1$ must be nonnegative. The common additions $T_j$ will be multiples of $D$ with $T_j=T_{j^\circ}$. Once $u\le0$,
$$
                   r_{i,j}\equiv-2^{n-j+1}\zeta_i\pmod m .          \tag{6}
$$
Indeed initially the right side needs the extra term $-(\tau_i-1)$. While $u\ge1$, the correction is $u+1\bmod D$, so the extra term $-u$ becomes $-(u-1)$. After that it is zero. The same final congruence applies at $j=0$.

The aim is to obtain **fixed** integers $y_i\ge0$ for which
$$
                    r_{i,0}=-a_i W-1-y_i .                          \tag{7}
$$
Here $W$ will be chosen later. We describe the construction symbolically using three large quantities
$$
 C=D b^c,\qquad v=D b^p,\qquad W=Z b^l,\quad
      D\mid Z,\quad s(uZ)=v\quad (1\le u\le(q+1)K).                 \tag{8}
$$
The low digits, then $c$, then $p$, then $Z,l$ are chosen in that order. In particular there will be no dependence of $y_i$ on $p,Z,l$. The identity behind the construction is
$$
        s(uW+zv+tC+x)=v+s(zD)+s(tD)+s(x)                            \tag{9}
$$
for $1\le u\le(q+1)K$, $z,t,x\ge0$, provided $x<b^c$, $tD<b^{p-c}$ and $zD<b^{l-p}$. We may increase $l$ further whenever a strict separation from the next field is needed.

### Assigning the rows

Use zero translations for the first $\max_i\tau_i$ steps. Below them and strictly above $Q+1$ reserve $M$ disjoint pairs of consecutive indices $j,j-1$ with neither divisible by $b$. Every four consecutive indices contain such a pair and our choice of $Q$ provides the space. All reserved indices are free in (2) since multiplying any by $b$ would exceed $n$.

Initially every member is unassigned. At ordinary indices in this part use $T_j=0$. At a reserved pair with unassigned members let $a$ be the minimum of their values $F(r_{i,j})$. All minimizers have the same $k_i$ by (6) and the invertibility of two modulo $m$. Call that integer $k$. Choose $1\le\gamma\le D$ with $\gamma\equiv a+1\bmod D$. Use
$$
  D\lambda=kW+(n-j+2)v+B_*,\qquad U=\gamma b^\lambda,\qquad
                T_j=U-1-a,\quad T_{j-1}=\gamma-U .                  \tag{10}
$$
Here $B_*$ is a positive multiple of $D$ specified below. Both translations are multiples of $D$. At these inputs $c_{i,j}=c_{i,j-1}=0$. The minimizing group is assigned by going first to $U-1$ and then to
$$
             F(U-1)+\gamma-U=kW+(n-j+2)v+B_*+2\gamma-2.
$$
Every other member goes first to $U+z$ with $z=F(r_{i,j})-a-1\ge0$. On the next step it goes to $F(z)+2\gamma$ because $z<b^\lambda$. This last inequality holds for all sufficiently large $l$ since $z$ is at most a fixed multiple of $W$ and $\lambda\ge W/D$.

Here are the exact choices and the induction justifying this procedure. First compute the **unassigned** members alone. Their ordinary steps use $F$, and their nonwinning pair steps use $F(z)+2\gamma$, all independent of (8) and $B_*$. At each used pair at least one member leaves this list. Choose $B_*$ strictly larger than the sum of $a+1$ over all used pairs. Every assigned member at an ordinary input or at the beginning of a pair has the form
$$
                    k_i W+(n-j)v+x,\qquad x\ge0 .                    \tag{11}
$$
The new low value on assignment is $B_*+2\gamma-2$. At a zero translation it is $F(x)+s((n-j)D)$ by (9). At a pair used by someone else, the intermediate excess $z$ above $U$ has form
$$
         k_i W+(n-j+1)v+z_0,\qquad z_0=F(x)+s((n-j)D)-a-1 .
$$
Thus the next low value is $F(z_0)+s((n-j+1)D)+2\gamma$. Each such pair can lower the low value by at most $a+1$. Our choice of $B_*$ makes $z_0$ nonnegative at every use. This proves (11) and computes every low value without knowing $W$ or $v$. Unused pairs after the list is empty take two ordinary steps.

### Removing the common high digits

Let $E=KW+n v+C$. At $j=Q+1$ put $T_j=qE$. For $1\le j\le Q$ put $T_j=-E$ at $j=1,b,\ldots,b^q$ and zero elsewhere. These choices satisfy the repetition constraint. Starting at $j=Q+1$ the inputs have form
$$
                  r_{i,j}=k_i W+(n-j)v+tE+x_{i,j},
$$
where $t$ starts at zero, becomes $q$ and decreases by one at each subtraction. It is nonnegative at every input. The coefficient of $W$ lies between 1 and $(q+1)K$. By (9) the update on the low values is simply
$$
         x_{i,j-1}=F(x_{i,j})+s((n-j+tn)D)+s(tD).                    \tag{12}
$$
After the last subtraction $t=-1$, so
$$
          r_{i,0}=(k_i-K)W-C+x_{i,0}.
$$
Choose $c$ large enough that **all** the computed low values and intermediate low excesses are below $b^c$. Then $y_i=C-1-x_{i,0}\ge0$ gives (7). This finishes the decreasing construction.

## 4. The increasing indices and the final carry

The [row schedule](../../lean/Classification/General/RowMerge.lean) and [its realization](../../lean/Classification/General/Increasing.lean) are proved in Lean. The latter uses the actual digit sum, step and iterates of the classification statement.

Starting at row $a_i$ with offset $y_i$, prescribe increasing row updates
$$
                         y\longmapsto F(y)+1+L_j
                     \quad(a_i\le j<2J),                           \tag{13}
$$
where $L_j\in D\mathbb Z_{\ge0}$. Use $L_j=0$ through $J-1$. By (6)–(7),
$$
                    y_i+1\equiv2^{n+1}\zeta_i\pmod m .
$$
At each step $y+1$ doubles modulo $D$. Thus at row $J$ the shifted residues modulo $m$ all equal $2^{n+1+J-K}\eta$. They are also all divisible by $2^\alpha$ since $J-a_i\ge\alpha$. The offsets at this row agree modulo $D$.

**One carry joins a pair.** At a free row $j\ge J$ put $x=F(y)+1$ for each current offset. If these values are not already all equal, choose $x,x+\Delta$ among them with $\Delta>0$. Then $D\mid\Delta$. Put
$$
                  \lambda=\frac{\Delta+1+s(\Delta-1)}D .
$$
This is an integer by the digit congruence. Also $\lambda>\Delta/D$ and $b^\lambda>\Delta$, by $(1+D)^\lambda\ge1+D\lambda$. Choose $\gamma>0$ not divisible by $b$, with $\gamma\equiv x+1\bmod D$ and $U=\gamma b^\lambda>x$. Such $\gamma$ are arbitrarily large since $(D,b)=1$. Take $L_j=U-1-x$. The two new offsets are $U-1,U+\Delta-1$. They coalesce on the next step because
$$
     F(U+\Delta-1)-F(U-1)=\Delta+s(\Delta-1)+1-D\lambda=0 .         \tag{14}
$$
Every other offset stays nonnegative, and no equality already obtained is lost. If the values $F(y)+1$ were all equal, use zero. Repeating the procedure in disjoint four-step intervals at rows $J$ through $2J-1$ suffices. Choose $j$ not divisible by $b$ and with its next step in that interval. All other translations are zero. Each chosen $j$ satisfies $bj>2J$, so no repetition of a nonzero translation is required. There are at least $M$ such intervals.

Now realize these choices by (2) on $1\le j\le2J$, setting also $L_{2J}=0$. Choose its baseline $v=D b^p$ sufficiently large for the middle digit in (9). This gives $Z$ with $s(jZ)=v+L_j$, including (8) since $(q+1)K<J$. Choose $l$ sufficiently large for the remaining separations in (9)–(11), and for all the offsets in (13) to be below $b^l$. With $W=Z b^l$ and
$$
                              d=W-v+1
$$
we have $d\equiv1\bmod D$ and may make $d$ arbitrarily large. One actual iteration at drift $d$ gives
$$
         T_d(jW+y)=(j+1)W+F(y)+1+L_j .
$$
This verifies (13). In particular the points $a_iW+y_i$ meet at row $2J$, using precisely $2J-a_i$ more steps each. The dependence of (10) on $W$ causes no cycle of choices. Only the unassigned computations and (11)–(12) were used to obtain the initial offsets for (13). The translations $T_j$ are now fixed integers.

## 5. Realization at the external drift

Use (2) a second time, with $T_1,\ldots,T_n$, obtaining $Z',v'$. Choose $l'$ sufficiently large and set
$$
 W'=Z'b^{l'},\qquad
              \Lambda=(W'+v'-d+1)/D,\qquad X=U b^\Lambda,
              \qquad H=X-n W'-R,\quad h=H/D .                      \tag{15}
$$
Here $U$ has nonzero units digit and $s(U)=d-d_0$. We choose $d>d_0$ as large as needed in Section 4. The congruences of $R,d,W',v'$ make $\Lambda,h$ integral. Take $b^{l'}$ above every input in (5), including the large intermediate values at the used pairs. Make $b^\Lambda$ larger than $nW'+R+b^{l'}$ and all positions in the increasing construction. These choices are possible since $\Lambda$ grows at least as a fixed positive multiple of $b^{l'}$ for large $l'$. They are independent of $U$.

For sufficiently large $U$ put $P=b^h$ and
$$
  D\theta=P-H-A+1-d_0,\qquad
             Y=V b^\theta P^2,\qquad s(V)=d_0-e,\quad b\nmid V .
$$
The exponent $\theta$ is a positive integer. Since $s(Vb^\theta-1)=s(V)-1+D\theta$, the required effective drift before $Y$ holds. On offsets above $Y$ of size below $P$ the drift is $d_0$, and on offsets from $Y+X$ through $b^\Lambda-1$ beyond it the drift is $d$. We have $X+b^\Lambda<P$ for sufficiently large $U$.

At the listed position the first physical step gives $Y-(\tau_i-1)P+y$, where
$$
             y=H-1-A-F(w_i)-s(\tau_i),\qquad
                    X-1-y=nW'+r_{i,n}.
$$
Indeed the local input in the last block has digit sum $2H-s(\tau_i)-s(w_i)$. At the next inputs the position has the form
$$
 Y-\max(u,0)P+y,\qquad p_0=X-1-y=jW'+r_{i,j},
               \qquad u=\tau_i-1-(n-j).
$$
For $j\ge1$, $0\le p_0<b^\Lambda$ and $0\le y<X$. Hence
$$
        s(y)=d-d_0-1+D\Lambda-s(p_0),\qquad
                       s(p_0)=v'+T_j+s(r_{i,j}).
$$
When $u\ge1$ the step gives $y'=F(y)-A-s(u-1)$ by complementing the leading part below $Y$. Once $u\le0$ it gives $y'=F(y)+d_0$. In both cases
$$
       X-1-y'=F(p_0)-(d+D\Lambda-1)+c_{i,j}
                        =(j-1)W'+r_{i,j-1}.
$$
This proves (5) at the actual positions. At $j=0$ the position is $Y+X-1-r_{i,0}=Y+X+a_iW+y_i$. The next steps are exactly (13). Their total number from the original point is
$$
                 1+n+2J-a_i=N+k_i ,
$$
as required. All parameters of the two digit constructions may be fixed before taking $U$ large.

### Height and prefix choices

For $h\equiv h_0\bmod L$ factor $L=L_1L_2$ with $L_1$ supported on primes dividing $b$ and $(L_2,b)=1$. At the start choose $R\equiv-Dh_0\bmod L_1$ in addition to its congruence modulo $D$. This is possible since $(D,L_1)=1$. Require $L_1\mid b^{l'}$ and $L_1\mid b^\Lambda$ in (15). The condition modulo $L_2$ is then
$$
                 U b^\Lambda\equiv nW'+R+Dh_0\pmod{D L_2}.
$$
The required class of $U$ reduces to $d-d_0\bmod D$. Let $a\ge2$ satisfy $b^a\equiv1\bmod D L_2$. Use a units digit one and the other $d-d_0-1$ ones at positions $a r+\epsilon_r$ with $r$ distinct positive integers and $\epsilon_r\in\{0,1\}$. This gives residue $d-d_0+D\sum_r\epsilon_r\bmod D L_2$. For $d-d_0>L_2+1$ the choices suffice and the positions can be arbitrarily high. This proves (1). $\square$

The independent freedom in $U$ and $V$ is used in [FastPlacement, Section 3](FastPlacement.md) for the height choice in [VariableHeights](VariableHeights.md). Without a prescribed progression, any sufficiently large $U$ with the stated digit sum and nonzero last digit works, and $V$ only has the two displayed digit conditions. In particular $Dh=U b^\Lambda-(nW'+R)$ with fixed $\Lambda,nW'+R$. This permits exactly the leading-digit placements used there.

### What the formal proof supplies

[The two constructions](../../lean/Classification/General/FiniteBridge.lean) give the exact count (1). The [physical realization](../../lean/Classification/General/Realization.lean) uses the same $T_e$ as the classification statement. The placement provides the local step law on the $b$ consecutive squares of side $P$ ending at $Y$, with coefficients $A+j$ for $0\le j<b$.

[The bounded-window corollary](../../lean/Classification/General/EarlyRectangle.lean) requires only a hit with $1\le\tau\le T$ and $0\le w\le W$ for fixed $T,W$. Indeed, evaluating the drift at $Y-P^2$ gives $Y+e+A\equiv2\pmod m$. Thus the phase of $Y-\tau P-1-w$ is exactly $1-A-\tau-w$ modulo $m$. Filter the rectangle by the desired doubling cycle before choosing $h$. Every hit by a path in that cycle survives the filter. This also handles an empty filtered family.

The corollary gives arbitrarily high placements in any prescribed progression. The proof of actual entry into the window and the density of choices used in [FastPlacement](FastPlacement.md) are separate questions.

**Examples.** Run `python -B verify_finite_bridge.py` here. The script tests (4), the complementary slots with a prescribed baseline, the row assignments up to congruence at row $J$, and (14). It works with the separated low values when the full integers would have enormous digit lengths. All estimates in the theorem are proved above for arbitrary finite lists.
