# A first large excursion also resets the other side of a row

Fix **any** $b\ge2$, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$. Put
$$
 P=b^r,\qquad Z\ge1,\quad k=\lceil\log_b Z\rceil,\quad
           C=Dr-B,\qquad d=PZ-C .
$$
All parameters here except asymptotic constants are integers. Write $T_d(x)=F(x)+d$ on $x\ge0$. A track $a$ is an integer in $[0,Z)$. Its row centers are $P(a+iZ)$. We will choose a **later clock** for the observations than in [DelayedRemainder](DelayedRemainder.md).

Use $H=100D(r+2)$ and choose $M,J$ by [RowSpeed, (2)](../comparison/RowSpeed.md) so that
$$
 H\le M<(b+1)H,\qquad \max_{0\le z\le M}F(z)\le M+J,\qquad
                   J=\log_b^* r+O_b(1).
$$
Use any parameters
$$
 \begin{gathered}
      0\le k\le r^{1/3},\qquad J+1\le B\le r^{1/3},\\
      r/2\le u<r,\qquad D(r-u)\ge B+3Dk+J+10D,\\
      R=b^u,\qquad E=R/b^4,\qquad X=R/b^6,\qquad
                          A(r)=\sqrt{r\log\log(10+r)} .
 \end{gathered}                                                     \tag{1}
$$

**Theorem (hand proof).** There are constants $\gamma_b>0$ and $C_b$ such that for all sufficiently large $r$ an integer $\nu$ can be chosen with
$$
           r+3\gamma_b\sqrt r\le\nu\le r+C_b A(r).
$$
Set $I_a=\lceil(b^\nu-a)/Z\rceil$. Simultaneously on every track, for all
$$
       0\le i\le b^{r+\gamma_b\sqrt r},\quad x\ge0,\qquad
                         |x-P(a+iZ)|\le X ,
$$
one has
$$
     \boxed{\quad
        0\le T_d^{\,I_a-i}(x)-P(a+I_a Z)<R .
       \quad}                                                       \tag{2}
$$
There is also a later observation, $I_a'=I_a+b^r+\lceil b^{\lfloor r/2\rfloor}/Z\rceil$, at which **the absolute displacement from its own row center is at most $M$**.

The symmetric input window in (2) gives nonnegative final positions relative to the row. For fixed $Z$ and $B=J+O_b(1)$ the admissible input width can be as large as
$$
                      P\, b^{-O_b(1+\log_b^* r)} .
$$
We do not identify different tracks. For a family of multipliers where one can obtain **exact** meetings at row-corrected phases, see [TwoSidedRows](TwoSidedRows.md).

The proof selects the first order at which an auxiliary upper path makes a large positive excursion. Until one order earlier, the positive side stays within the desired bound. A part of the same excursion fits in that earlier order, with enough extra digit weight on the negative side to force a crossing there. This avoids needing a sharp asymptotic estimate of the reverse comparison at its transition. The longer observation time is important in view of [LinearWindows, Section 7](LinearWindows.md).

## 1. The elementary charts

At index $i$ write $L=a+iZ$ and $x=LP+y$. Each step advances the assigned index by one. Until either edge of $[-P,P)$ is crossed,
$$
 \begin{array}{ll}
  y'=F(y)+s(L)-C & (y\ge0),\\
  z'=F(z)-B-s(L-1),\qquad z=-1-y,\quad z'=-1-y' & (y<0).
 \end{array}                                                       \tag{3}
$$
In the second case $L>0$ by nonnegativity. Up to $L<b^{3r}$ a sign change in either direction gives new magnitude at most $H/2$, since all the digit costs are at most $3Dr$. A negative portion from a fresh change stays at depth at most $M-1$ until it ends, by the ceiling and $B\ge J+1$. An original negative portion starting with depth at most $X$ stays below depth $X+M+1$. Indeed a crossing of the positive pivot $X$ by the depth gives excess below $H/2$. Above $X$ the coefficient on the excess is at most $1-B$ by subadditivity. This proves the claim by the same ceiling. In particular any such negative input has
$$
                        0<E+y<E.
$$
On this side put $v=E+y$. By complementing the $u-4$ lower places of $z$ in (3),
$$
                  v'=F(v)+D(r-u+4)+s(L-1)-C .                     \tag{4}
$$
We use this through the first output at least $E$.

## 2. Selecting one order for all tracks

Let $G(w)=\max_{0\le z\le w}F(z)$. For each $a$ begin at row index zero with $U_0=M$ and run
$$
                   U_{i+1}=\max(M,G(U_i)+s(a+iZ)-C).
$$
Choose $N$ least such that on some track the value $R$ is reached or exceeded using inputs with $a+iZ<b^N$. This includes the output of the last such input. We claim
$$
                 r+4\gamma_b\sqrt r<N\le r+O_b(A(r)).              \tag{5}
$$
For the lower bound take $n=\lceil r+4\gamma_b\sqrt r\rceil$. On the clocks below $b^n$ use the identity
$$
               s(L)-C=Dn-C-s(b^n-1-L).
$$
This is the decreasing-clock envelope of [GrowingStride, (3)](../comparison/GrowingStride.md) at stride $Z$, with coefficient $Dn-C$. The base-$b$ logarithm of its peak from floor $M$ is at most
$$
        O_b\left((1+(Dn-C)_++\log M)
                        (1+(Dn-C)_++\log M+\log Z)\right).
$$
Here $B,k=O(r^{1/3})$, so we can choose $\gamma_b$ so small that this is below $r/3$ for large $r$. The same bound holds with one additional coefficient unit.

For the other inequality use the decreasing list formula of [AdaptivePrefixes, Section 4](../comparison/AdaptivePrefixes.md) with target exponent $u$ and stride $Z$. Its clock exponent is $n_u=u+O_b(A(r))+k$ and the required coefficient is $O_b(A(r)+k)$ by the explicit construction there. The prefix tree is independent of the stride. Choose $n=r+\lceil C'_b A(r)\rceil$ sufficiently large for $n\ge n_u$ and $Dn-C$ at least the required coefficient. The final aligned list below $b^{n_u}$ in the complemented clocks is present, in one residue modulo $Z$. The nonnegative envelope is a lower trajectory for the required rule on this list. Hence it reaches $R$, proving (5).

Set $\nu=N-1$. Whenever $L<b^\nu$ the positive side, from any entry at most $M$, stays strictly below $R$, including the output, by the definition of $N$. Indeed the envelope at the entry index is at least $M$.

## 3. The initial positive side

Take $i_0=b^{r+\lfloor2\gamma_b\sqrt r\rfloor}$. All allowed starting indices precede $i_0$, and $a+i_0Z<b^n$ for the smaller $n$ of Section 2. Through $i_0$ a continuous nonnegative portion starting below or at $X$ stays below $X+b^{r/3}$. This follows by taking the excess over $X$ at a crossing with the one additional coefficient unit in Section 2. The crossing height is below $M$. In particular the state at $i_0$ is below $E/2$. If a switch has already taken place, Sections 1 and 2 suffice instead.

For the remaining positive portion set $w=E-1-y$, $L_0=a+i_0Z$. By $s(L_0)\le2Dk$ and subadditivity, at the $j$th input from this origin we have
$$
 w'\ge F(w)+C-D(u-4)-2Dk-s(jZ)
                     \ \ge\ F(w)+1+J-s(t_j),\quad
                      t_j=\lfloor jZ/b^k\rfloor .                  \tag{6}
$$
The last inequality uses (1) and $s(jZ)\le s(t_j)+Dk$. The clock $t_j$ advances by zero or one. As long as $w$ remains nonnegative it satisfies $w\ge t_j-M$. Indeed this holds initially. When $0\le t_j-w\le M$, subadditivity and the sparse ceiling give
$$
              t_{j+1}-w'\le F(t_j-w)-J\le M .
$$
For $w>t_j$ use $s(t_j)\le D(u+1)<M$ through $t_j=bE$. Nonnegativity before $t_j$ first reaches $M$ follows from $w(0)>E/2-1$: at most $b(M+1)$ updates are needed and each can lose at most $O_b(r)$. Thereafter the proved comparison ensures it. Thus $w$ reaches $E$ by $t_j=bE$, forcing a switch. This uses $jZ\le b^{u-3+k}+Z$, so $L<b^\nu$ throughout. This also justifies the chart $0\le y<E$ until the switch.

## 4. Transplanting a large excursion

We must exclude an initial negative portion surviving through all inputs with $L<b^\nu$. On a witnessing track of Section 2 consider the upper path up to its **first** attainment of $R$. Split those inputs by the two leading digits of $L$ in $N$ places. One of the at most $b^2$ resulting intervals has net gain at least $(R-M)/b^2>3E$. In it put
$$
                   L=w_* b^{N-2}+t,\qquad 0\le t<b^{N-2}.
$$
The low words $t$ increase by $Z$.

Let $A$ be the least multiple of $E$ at or above the height at the beginning of this interval. Then the final height is at least $A+2E$, $A\le R$ and $s(A)\le4D$. We extract a path $p$ in nonnegative coordinates starting below $H$ and reaching at least $2E$, with steps
$$
                  p'\le F(p)+s(A)+s(w_*)+s(t)-C .                  \tag{7}
$$
To see this, write $\xi_i\le U_i$ for an input attaining $G(U_i)$. Use the last suffix over which every such chosen input is at least $A$ and the next value is not supplied by the floor. Its first height above $A$ is at most $H/2$, since a preceding choice below $A$ can overshoot it by only $O(Dr)$ and the floor is at most $A$. If the suffix begins at the start of the interval the initial excess is zero. It cannot be empty by the same one-step bound. Take $p=\xi_i-A$ at each input and the actual final excess at the end. Subadditivity at $A$ gives (7), and all inputs are below $R$.

Fix any of the original tracks $a$. Copy this suffix at the inputs
$$
          L'=b^{N-2}+t-\lambda,\qquad
                  0\le\lambda<Z,\qquad L'\equiv a\pmod Z .
$$
One $\lambda$ works on the whole suffix. These inputs are positive and below $b^\nu$, including when $b=2$. Their row indices are after every allowed start by (5). Also
$$
                         s(L'-1)\ge s(t)-D(k+1).
$$
For $t\ge\lambda+1$ use subadditivity on $t-\lambda-1$ and $\lambda+1$. Otherwise the last $N-2$ digits are a complement with weight at least $D(N-2)-D(k+1)$, enough by $t<Z+1$ and (5).

Assume the original path is still negative. The increment in (4) beyond $F(v)$ exceeds the corresponding term in (7) by at least
$$
                   D(r-u+4)-D(k+1)-6D\ \ge\ J .
$$
Initially $p-v\le M$. If $0\le p-v\le M$ the next gap is at most $F(p-v)-J\le M$. If $p<v$, use $s(p)\le Du<M$ for the same upper bound. At the final output this forces $v\ge2E-M>E$, a contradiction. Hence all initial negative portions have switched. By Sections 1–3 the displacement at $I_a$ is strictly below $R$.

In fact the final displacement is nonnegative. On the last $r^2$ input rows, both $s(L)$ and $s(L-1)$ are at least
$$
                         D\nu-D(k+3\log_b r+3)>C
$$
by complementation and (5). Thus once nonnegative the displacement stays so. Any negative portion already reduced to depth at most $M-1$ ends in at most $M$ further steps. When $b\ge3$ the copied interval ends before these last $r^2$ inputs. For $b=2$ a late switch forced within that interval also suffices, since the output of a switch is nonnegative. This proves (2).

## 5. A later narrow observation

Write $a'=a+I_aZ-b^\nu\in[0,Z)$. On the next rows the unshifted rule (3) has $C-1$ in place of $C$ with low prefix $a'+jZ$ on the positive side. It uses $B+1$ on the negative side when this prefix is positive. At $j=0$ the input is already nonnegative. In every case a switch has size below $H/2$.

Before the low prefix reaches $b^{r+2k+5}$ an upper bound on a positive excess over $R$ is obtained by the decreasing-clock estimate in Section 2 at this smaller order and with $C-1$. Its coefficient is $O_b(1+k+B)$, so its peak is $b^{O_b((1+k+B+\log r)^2)}< b^{r/3}$. To send an initial positive $y<R$ below zero use the complement at $bR$ with low origin $a'$, as in (6). The available constant before $-s(t_j)$ is at least $C-1-D(u+1)-2Dk\ge1+J$. Thus there is a switch by $jZ\le b^{u+2+k}+Z$. All later positive peaks from the small floor are below $b^{r/3}$, while negative depths remain at most $M$.

For $b^r\le j<b^r+\lceil b^{\lfloor r/2\rfloor}/Z\rceil$ we have
$$
                s(a'+jZ)\le Dk+D(\lfloor r/2\rfloor+2).
$$
Thus on a positive run the update decreases $y$ by at least one, since $s(y)\le D(r/3+1)$ there and $k,B=o(r)$. These clocks suffice to consume even the entire $b^{r/3}$ bound. After a switch any new positive entry is at most $M$ and the same decrease applies. This proves the narrow observation. $\square$

The [checks](verify_first_excursion.py) test the two signed rules, the copied interval, the tracking ceiling and its end conditions. They include the common-clock change used for exact meetings in TwoSidedRows.
