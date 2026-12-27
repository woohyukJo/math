# Programming several terminal tables at the same height

Let $b$ be sufficiently large, $D=b-1=2^\alpha m$ with $m$ odd, and $T_e(x)=x+s_b(x)+e$. Write $s=s_b$, $F(x)=x+s(x)$. Take a fixed finite collection of integers $A_i$ in a common interval of length at most $D-\lceil4b/5\rceil$. Repeated coefficients are allowed. For each experiment $i$ choose a finite list of pairs
$$
           \tau\ge1,\qquad w\ge0,\qquad
                  \zeta=1-A_i-\tau-w\bmod m
$$
with $\zeta$ in one nonzero doubling cycle $\mathcal R_i$ of length $\ell_i$. The labels may differ across experiments. Fix a positive integer $K$ and assign to each pair an integer $1\le k\le K$ depending only on $i,\tau,\zeta$.

**Theorem.** At unbounded **common** heights $h$ put $P=b^h$ and $H=Dh$. There are local drifts $d_{0,i}\to\infty$, exponents
$$
 k_i'=(P+H-A_i+1-d_{0,i})/D
$$
and integers $N_i$. For every $0\le e<\min_i d_{0,i}$ take
$$
        V_i=(b^{d_{0,i}-e}-1)/D,\qquad Y_i=V_i b^{k_i'}.
$$
The block $[Y_i-P^2,Y_i)$ has effective drift $P-H-A_i$. On the list for $i$ the visits
$$
               T_e^{N_i-k}(Y_i-\tau P-1-w)                        \tag{1}
$$
are equal exactly for equal $2^{-k}\zeta\bmod m$. They lie in $Y_i+[0,b^{k_i'})$. The same calculations work in local coordinates for **any** boundary with the two stated local drifts and enough room, in particular for two consecutive blocks of width $b^{k_i'}$ with drifts $d_{0,i}-1,d_{0,i}$.

With $K\ge\max_i\ell_i$ one can merge the entire list in each experiment. The experiments are separate placements with the same $h$, not independent choices along a single physical trajectory. For any fixed choices of the program parameters in Section 2, the resulting heights can be made arbitrarily large with bounded multiplicative gaps, by varying one high digit. One may also restrict them to a prescribed arithmetic progression. More generally the height used for experiment $i$ can be $h+\delta_i$ for any fixed integer shifts $\delta_i$ chosen in advance, using the corresponding $P,H$ and $k_i'$ in each.

This extends [PhaseBridge](PhaseBridge.md) by using several different final drift scales in a single digit construction. Among other things it lets us impose incompatible assignments in different tests of the very same input list.

## 1. Setting the drifts

Choose an integer $s_0\ge2$ congruent to $\max_i A_i-1\bmod D$ and put
$$
                 B_i=D+A_i-\max_i A_i .
$$
Thus $\lceil4b/5\rceil\le B_i\le D$. Choose $q$ large and $n=b^{q+1}-1$. In the range $j=n,n-1,\ldots,b^q+2$, after at least $1+\max\tau$ steps, reserve as many disjoint pairs $j,j-1$ of consecutive indices as there are list members in total. Neither coordinate in a pair is divisible by $b$. They are free coordinates for the translation lemma of PhaseBridge, since multiplying any of them by $b$ exceeds $n$.

Choose distinct positive integers $l_i$ so that $b^{|l_i-l_{i'}|}>2(n+K+1)$ whenever $i\ne i'$. Let $r\to\infty$ and set
$$
   d=b^r,\quad P_i=b^{r-l_i},\quad Q_i=P_i/b,\qquad
   d_i=P_i-D(r-l_i)-B_i,\qquad d_{0,i}=d_i-s_0,\quad t_i=d-d_i .
$$
In particular
$$
      d_{0,i}\equiv2-A_i\bmod D,\qquad t_i\equiv A_i-1-s_0\bmod D .
$$
All constants in estimates with $d\to\infty$ may depend on the fixed data, including the spacings of the $l_i$. Each $d_i$ is a fixed positive fraction of $d$ to leading order. We will use [LinearRows](LinearRows.md) at $P_i$.

## 2. A common list of translations

Choose a fixed large $R\equiv s_0\bmod D$. For each pair in experiment $i$ start at
$$
                       r_n=R+A_i+F(w)+s(\tau).
$$
Here the subscripts on $r_j$ denote a decreasing index, unrelated to the exponent $r$. Read $j=n,\ldots,1$, put $u=\tau-1-(n-j)$ and require
$$
       r_{j-1}=F(r_j)+T_j+t_i+
            \begin{cases}
                d_{0,i}+A_i+s(u-1),&u\ge1,\\
                0,&u\le0 .
            \end{cases}                                            \tag{2}
$$
The multiples $T_j$ of $D$ must be common to all lists, with $T_{bj}=T_j$ whenever both occur. We will have $r_j\ge0$ for $j\ge1$, and
$$
                           r_0=-k d_i+O(\log d).                    \tag{3}
$$
Whenever $u\le0$ at an input,
$$
                 r_j+t_i\equiv-2^{n-j+1}\zeta\bmod m .             \tag{4}
$$
Indeed initially $r_n+t_i\equiv-2\zeta-(\tau-1)$. While $u\ge1$ the extra term in (2) is $u+1\bmod D$, so the additional $-u$ becomes $-(u-1)$. Thereafter (4) follows by doubling.

Start with zero translations. On unused coordinates above $b^q+1$ keep zero. After the first $\max\tau$ steps, every **unassigned** member has
$$
       r_j=(n-j)d-(n-j-\tau+1)d_i+O(\log d) .                       \tag{5}
$$
Indeed each of the first $\tau-1$ steps adds $d+O(\log d)$, the later ones add $d-d_i+O(\log d)$. We next preserve (5) while adding one large prescribed amount to each selected group.

Put $E=D\lceil(4n+4K+10)d/D\rceil$. The required additional amount is
$$
                    G_i(\tau,k)=E-nd+(n-\tau+1-k)d_i .
$$
It exceeds $2nd$ for large $d$. A member already assigned has (5) plus this amount and the same type of error. At a reserved pair with unassigned members let
$$
                 a=\min_{\rm unassigned}\big(F(r_j)+t_i\big).
$$
Assigned members lie strictly above this minimum. For an unassigned member the quantity compared is
$$
          (n-j+1)d-(n-j-\tau+2)d_i+O(\log d).
$$
The positive integer multiplier of $d_i$ lies between $1$ and $n$. The spacing of the $l_i$ makes equality impossible across different experiments, while within one experiment equality requires the same $\tau$. More precisely each unequal leading coefficient leaves a gap $\gg d$ with a fixed positive constant. By (4) the minimizers also have the same $\zeta$, so they require the same $k$. This is why the scale separation precedes the digit construction.

Use $\lambda=\lfloor G_i(\tau,k)/D\rfloor$, $Z_*=\gamma b^\lambda$ with $1\le\gamma\le D$, $\gamma\equiv a+1\bmod D$, and put
$$
            T_j=Z_*-1-a,\qquad
            T_{j-1}=\gamma-Z_*+D\lfloor a/D\rfloor .               \tag{6}
$$
Both are multiples of $D$. At the intermediate clock the minimizers have $Z_*-1$, all others $Z_*+z$, $0\le z=F(r_j)+t_i-a-1=O(d)<b^\lambda$. The next outputs are respectively
$$
 \begin{array}{ll}
 D\lambda+2\gamma-2+D\lfloor a/D\rfloor+t_i,&\text{minimum},\\
 F(z)+2\gamma+D\lfloor a/D\rfloor+t_i,&\text{otherwise}.
 \end{array}
$$
The additional term $D\lfloor a/D\rfloor$ restores the common baseline $a$ up to a bounded error. Thus relative to the two ordinary steps only the minimizers gain $G_i(\tau,k)+O(\log d)$, all others have error $O(\log d)$. All these inputs are nonnegative. Mark the minimizers assigned. This proves the induction and processes the whole list. After completion any remaining reserved pairs use zero.

Finally put $T_{b^q+1}=qE$. Use $-E$ on $1,b,\ldots,b^q$ and zero on the other remaining indices. The positive translation is free and the negative ones form a complete repetition family. These translations preserve nonnegativity of all inputs and subtract $E$ in total. Individual digit sums outside the exceptional intermediate clocks in (6) are $O(\log d)$. Hence the final value is
$$
                    nd-(n-\tau+1)d_i+G_i(\tau,k)-E+O(\log d)
                        =-k d_i+O(\log d)
$$
as required.

## 3. The two carries

By [PhaseBridge, Section 2](PhaseBridge.md), there are positive multiples $Z,v$ of $D$ with $s(jZ)-v=T_j$ through $n$. Take $B=b^L$ larger than all $r_j$ at positive indices and put
$$
 W=BZ,\qquad \Lambda=(W+v-d+1)/D,\qquad
 X=U b^\Lambda,\qquad H=X-nW-R,\qquad h=H/D .
$$
Increase $L$ as needed so $\Lambda>0$, $b^\Lambda>2(n+2)(W+v+d+R)$ and it exceeds $10d^2$. Use any $U$ of digit sum $s_0$ with nonzero units digit. Thus $h$ is integral. We have $X=O_b(h)$ and $X+b^\Lambda<P=b^h$ for large parameters.

At $Y_i$ the width $b^{k_i'}$ has local drift $d_{0,i}$ since $s(V_i)=d_{0,i}-e$. Write $\theta_i=k_i'-2h=(P-H-A_i+1-d_{0,i})/D$. The preceding prefix in units of $P^2$ is $V_i b^{\theta_i}-1$, so its drift is $P-H-A_i$ as required. In offset coordinates after $Y_i$, the change at $X$ gives drift $d_i=d_{0,i}+s_0$ on the next $b^\Lambda$ positions.

One ordinary step from $Y_i-\tau P-1-w$ gives $Y_i-(\tau-1)P+y$ with $y=H-1-A_i-F(w)-s(\tau)$, so $X-1-y=nW+r_n$. Induct at the inputs on
$$
       Y_i-\max(u,0)P+y,\qquad X-1-y=jW+r_j .
$$
We have $0<y<X<P$, $0\le jW+r_j<b^\Lambda$ for positive $j$. Thus
$$
             s(y)=s_0-1+D\Lambda-s(jZ)-s(r_j).
$$
If $u\ge1$, the update of $y$ is $F(y)-A_i-s(u-1)$, using the digit sum in the final block. If $u\le0$ it is $F(y)+d_{0,i}$. On inserting $D\Lambda=W+v-d+1$ the two rules give exactly (2). The last output therefore lies at $Y_i+X+z$ with
$$
                       z=-1-r_0=k d_i+O(\log d)=kP_i+O(\log d).
$$
It has phase $2^{n+1}\zeta$ at drift $e$, which is also $z+d_i\bmod m$. The fixed number $k$ and the error fit the row windows at $P_i$ since $P_i\asymp d$ and $b$ is fixed. LinearRows gives equality after $Q_i+1-k$ further steps exactly when $2^{-k}\zeta$ agrees. These steps fit since the positions relative to $Y_i+X$ stay below $10d^2$. This proves (1) with $N_i=n+Q_i+2$. To merge a list take the common corrected phase in its cycle and use one of $1,\ldots,\ell_i$ for each $k$.

For a specified height progression $h\equiv h_0\bmod M$, factor $M=M_1M_2$ as in PhaseBridge, Section 5, with $M_1$ supported on primes dividing $b$ and $(M_2,b)=1$. At the outset make $s_0>M_2+3$ and choose $R\equiv-Dh_0\bmod M_1$ as well as $R\equiv s_0\bmod D$. Make $B$ and $b^\Lambda$ divisible by $M_1$. Modulo $D M_2$ choose $U$ so that
$$
             U b^\Lambda\equiv nW+R+Dh_0 .
$$
This fixes a residue congruent to $s_0\bmod D$. With $c\ge2$ a period of $b$ modulo $D M_2$, take a units digit one and $s_0-1$ additional ones at distinct positions $ci+\epsilon_i$ for distinct positive $i$, with $\epsilon_i=0,1$. The residue is $s_0+D\sum_i\epsilon_i$, giving all the required choices. The highest one can have $\epsilon_i=0$ and can move upwards by steps of $c$. At fixed program parameters the ratio of successive resulting heights tends to $b^c$, giving the stated multiplicative gaps. Without a progression one may simply move the highest one by single steps.

For shifted heights put $H_i=H+D\delta_i$, $P^{(i)}=b^{h+\delta_i}$. Start (2) with $R_i=R-D\delta_i$ in place of $R$, taking $R$ large enough in advance. These fixed starting changes do not affect (4) or (5). We have $H_i=X-nW-R_i$ for the same $X$ and use $P^{(i)},H_i$ throughout the outer calculation for that list. The two changes of local drift and the inner width are unchanged.

## 4. A necessary population of unlisted offsets

For one of the lists let $a=d_{0,i}-1$, $k'=k_i'$. In the natural image $A_{\mathcal R_i}(a,k')$ of [NaturalRanks](NaturalRanks.md) call an offset listed if some input producing it visits a member of the list relative to the right boundary, before its first crossing. Let $f_i$ count the **distinct unlisted offsets** and $v_i$ the number of distinct corrected phases on the whole list. Then
$$
                    R(a-1,k'+1)\le f_i+v_i.                         \tag{7}
$$
Indeed all natural starts in the larger block begin in its child zero. The second child, with drift $a$, receives natural inputs by the preceding jump bound. Its last block of width $P^2$ has drift $a+D(k'-2h)=P-H-A_i$. Its first offsets pass to the third child, of drift $a+1=d_{0,i}$. By (1) the listed ones reach at most $v_i$ common points in that child. Every other offset makes at most one contribution, proving (7). Only the second and third children implement the program, so no assumption about their assignments in a different test is necessary.

Write $\rho_\infty$ for the eventual minimum $\min_k R(d,k)$ as $d$ tends to infinity, on this label. It exists by monotonicity in NaturalRanks and boundedness in [DenseTables](DenseTables.md). It bounds the number of permanent classes from above by [ExitCertificate](ExitCertificate.md). Since $a-1\to\infty$, (7) gives
$$
                   f_i\ge \rho_\infty-v_i .
$$
In fact with a full merger $v_i=1$ the same bound holds on a common height for **all** the chosen coefficients. For sufficiently large $b$ one may include all early tables of DenseTables at once. A counterexample would force some unlisted entrance at each such terminal choice on these heights. Density close to one over all heights does not contradict this because the programmed heights above can be sparse.

The [integer checks](verify_common_height.py) test selection, separated scales, repeated translations, both local drift changes, and phase corrections. They do not construct the very large integers of the asymptotic program.
