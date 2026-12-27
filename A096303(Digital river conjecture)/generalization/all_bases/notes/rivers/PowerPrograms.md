# A polynomial multiplier and a longer range of drifts

Let $b$ be sufficiently large. Write $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$, $F(x)=x+s(x)$, $T_e(x)=F(x)+e$. Use $e,x\ge0$, $x+e>0$ and the label $\mathcal R$ of $x+e\bmod m$ under doubling. Write $\ell$ for its period and $l_j(x)$ for $j$ iterated logarithms to base $b$.

**Theorem (hand proof candidate).** There are an absolute constant $A_*$ and a constant $\delta_b>0$ at each sufficiently large base such that for every sufficiently large $k$,
$$
     \boxed{\quad 0\le e\le l_2(k)^{\delta_b}
     \ \Longrightarrow\
               B_{e,k}(\mathcal R)\le
          1+\left\lfloor A_*(\ell\log b/b)^2\right\rfloor .
           \quad}                                                   \tag{1}
$$
Here $B_{e,k}$ counts distinct first positions at or above $b^k$ from all starts of the indicated label below $b^{k-1}$. Take the allowance at the zero label to be one. For fixed $e$ one can mark at most this many points on each label in
$$
                  (X, X+X b^{-(l_3(X))^{\eta_b}}]                  \tag{2}
$$
for some $\eta_b>0$ and all sufficiently large $X$, so that every permitted start through $X$ visits a mark. The total allowance exceeds the number of labels by $O((\log b)^2)$.

This replaces $c_b l_3(k)$ in [ShortPrograms](ShortPrograms.md) by a positive power of $l_2(k)$. We need to prescribe the phase corrections only modulo the period. With this freedom [PowerStops](PowerStops.md) shortens a digit construction to a polynomial multiplier. The principal change in the physical placement is to leave all sites **below** the last large carry until one extra ordinary step. That step puts them near a new multiple with the desired local drift. The number of possible permanent classes in (1) is unchanged.

## 1. A simultaneous placement with a shorter height bound

Use any fixed integer $C$ and a finite nonempty list
$$
                  \tau_i\ge1,\quad w_i\ge0,\qquad
                   \zeta_i=1-C-\tau_i-w_i\bmod m\in\mathcal R
$$
on a nonzero label. Prescribe one integer residue $\kappa_i\bmod\ell$ for each different $\zeta_i$. Prescribe also an arithmetic progression $h\equiv h_*\bmod M_0$. Take an inner power $P=b^p$ tending to infinity and $d_0=P/2+O_b(1)$ with $d_0\equiv2-C\bmod D$, for example the first such integer at or above $P/2$.

For each sufficiently large $p$ there is an unbounded increasing sequence of heights in this progression with successive ratios bounded independently of $p$, and first height at most
$$
                               \boxed{ b^{P^{C_1}} }                \tag{3}
$$
for a fixed $C_1$ depending on the data. For a chosen height use the outer power $B=b^h$, $H=Dh$ and put
$$
                          k'=(B+H-C+1-d_0)/D .
$$
Use a boundary $Y$ with local drift $B-H-C$ on the preceding block of width $B^2$, and $d_0$ on the next block of width $b^{k'}$. For example take $e=d_0-1$, $Y=b^{k'}$, since $d_0-1+D(k'-2h)=B-H-C$. As in [PhaseBridge](PhaseBridge.md) any $0\le e<d_0$ also works with $Y=V b^{k'}$ where $V$ is a repunit of digit sum $d_0-e$.

There are a common time parameter $n_*$ and bounded positive $k_i\equiv\kappa_i\bmod\ell$ such that
$$
 T_e^{n_*-k_i}(Y-\tau_i B-1-w_i)=T_e^{n_*-k_j}(Y-\tau_j B-1-w_j)
       \quad\Longleftrightarrow\quad
             2^{-\kappa_i}\zeta_i=2^{-\kappa_j}\zeta_j\bmod m .     \tag{4}
$$
All these visits occur inside the block after $Y$. One can in particular send every listed point to the same visit. No goodness assumption about entrances at height $h$ is made in this construction.

## 2. Preparing the residuals before the prefixes

Use [PowerStops](PowerStops.md) on the label $\mathcal C=-\mathcal R$. Its $A=L+1$ is the fixed subtraction in an auxiliary, finite computation. Let $M,N,B_0=C_0P$ be as there, using $a_i=(\tau_i-1)/2$. Take a fixed $l\ge\max_i\tau_i+\alpha$. Write $M_0=M_1 M_2$ with $M_1\mid b^\infty$, $(M_2,b)=1$.

Choose $R_0=P+O_b(1)$ with
$$
       R_0\equiv 1+A-d_0\bmod D,\qquad
       R_0\equiv-Dh_*\bmod M_1,\qquad R=NA B_0+R_0 .
$$
These congruences are compatible. Start with $r_N^{(i)}=R+C+F(w_i)+s(\tau_i)$, and read the indices $j=N,\ldots,1$. With $u=\tau_i-1-(N-j)$ require
$$
 \begin{split}
          r_{j-1}^{(i)}&=F(r_j^{(i)})+T_j+
                \begin{cases}
                    d_0+C+s(u-1),&u\ge1,\\
                    0,&u\le0 ,
                \end{cases}\\
          T_j&=-A B_0-s(jA)-A+S_j .
 \end{split}                                                       \tag{5}
$$
For $y_j=r_j-jA B_0$ the low rule is exactly (1) of PowerStops, plus the indicated correction. Use $S_j=0$ during the first $l$ steps. Throughout these steps $y_j$ is positive and below $B_0$, since it starts at $P+O_b(1)$, with only a fixed number of corrections of size $P/2+O_b(1)$, and other terms $O_b(p)$. At index $N-l$,
$$
                y_{N-l}^{(i)}=(1+a_i)P+O_b(p).
$$
The initial value of $y_N-A$ is congruent to $-2\zeta_i-(\tau_i-1)$ modulo $m$. Its residue doubles on each step with the additional correction $u+1$ while $u\ge1$. Thus
$$
                 y_{N-l}^{(i)}-A\equiv-2^{l+1}\zeta_i\pmod m .
$$
It is stable modulo $D$ since there are at least $\alpha$ uncorrected steps. This checks every input hypothesis of PowerStops. It gives $k_i$, the adjustments in (5), and a multiplier $Z$ and baseline $v$ with
$$
 \begin{gathered}
   T_j=s(jZ)-v,\qquad
   0< Z\le P^{O_b(1)},\quad v=A B_0+A+O_b(p),\\
   Z\equiv-A,\quad v\equiv 2A\pmod D,\qquad
                         r_0^{(i)}=(M-k_i)P+o(P)>0 .               \tag{6}
 \end{gathered}
$$
All $r_j$ are below $P^3$ eventually. They have been computed before any choice of a high prefix, and in particular before knowing the digit sum of that prefix.

## 3. Choosing two adjacent regions with different drifts

We need the drift at the final rows to be
$$
               d_1=P-Dp-D .
$$
Put
$$
 \begin{gathered}
    W=P^3 Z,\qquad d=d_1-s(Z),\qquad s_0=d-d_0,\\
    \Lambda=(W+v-d+1)/D,\qquad
    X_0=U b^\Lambda,\qquad H=X_0-NW-R .                             \tag{7}
 \end{gathered}
$$
Here $d=P+O_b(p)\equiv1+A\bmod D$, so $\Lambda$ is integral by (6). We have $s_0=P/2+O_b(p)>0$, $P^3\ll_b\Lambda\le P^{O_b(1)}$. Choose $U$ with $s(U)=s_0$ and final digit one. The residue $NW+R\bmod D$ equals $R_0$ because $W+A B_0\equiv0\bmod D$. Therefore $D\mid H$. The fixed component $M_1$ divides $W$ and $B_0$ eventually, giving the required height residue modulo $M_1$. For the rest require
$$
               U b^\Lambda\equiv NW+R+Dh_*\pmod{D M_2}.
$$
It suffices to take $s_0-1$ further ones at positive places $ci$ or $ci+1$ for $1\le i<s_0$, with $c\ge2$ and $b^c\equiv1\bmod D M_2$. The choices supply every lift of the required residue modulo $D$, since each upper place adds $D$ and $s_0\to\infty$. This gives a first $U$ with $O_b(P)$ digits. The last chosen place may then increase by any multiple of $c$. Consequently $h=H/D$ is positive, satisfies (3) at the first choice and has the desired progression and bounded ratios. In these estimates $NW+R=o(b^\Lambda)$, $X_0=O_b(h)$ and $X_0+b^\Lambda<b^{k'}$.

At $Y+X_0$ the local drift over width $b^\Lambda$ is $d$. At $Y+X_0+W$ the local drift over width $P^3$ is $d+s(Z)=d_1$. This latter block lies inside the former one since $W+P^3<b^\Lambda$. This explains the subtraction of $s(Z)$ after the construction of $Z$.

## 4. The extra step

From a listed point the first step has position
$$
       Y-(\tau_i-1)B+x,\qquad x=H-1-C-F(w_i)-s(\tau_i).
$$
Then $X_0-1-x=NW+r_N^{(i)}$. In general the positions at index $j$ are
$$
              Y-\max(u,0) B+x,\qquad X_0-1-x=jW+r_j^{(i)} .
$$
Here $0<x<X_0<B$. For $j\ge1$ the right-hand side lies below $b^\Lambda$ and $r_j<P^3$, so
$$
          s(x)=s_0-1+D\Lambda-s(jZ)-s(r_j).
$$
When $u\ge1$ the update of $x$ adds $s(x)-C-s(u-1)$ after advancing one row, by complementation below the outer boundary. Otherwise it adds $s(x)+d_0$. Substituting (7) gives exactly (5), proving the positions by induction. In particular after $N+1$ steps the position is $Y+X_0-1-r_0$, still short of $Y+X_0$.

One further step, using the same complement with $r_0$ alone, gives
$$
 \begin{split}
        Y+X_0+W+v-1-F(r_0^{(i)})
          &= Y+X_0+W+(A C_0-M+k_i)P+o(P).
 \end{split}                                                       \tag{8}
$$
Thus all the offsets are positive and below $P^3$. Their shifted phases at local drift $d_1$ are $2^{N+2}\zeta_i$ modulo $m$. All row indices $A C_0-M+k_i$ are bounded positive integers at the given base. Apply [LinearRows, (2)](LinearRows.md) at power $P$, coefficient $D$ and these row indices. Its fixed positive width contains the errors in (8) and all needed visits fit in $P^3$. The row correction is the common shift $-(A C_0-M)$ followed by $-k_i$ in the phase index. This proves (4) with
$$
                  n_*=N+2+P/b+1-(A C_0-M).
$$

## 5. The rank and the visits

For (1) use the early table at the coefficient $C$ of [CoefficientSweep](CoefficientSweep.md) and the progression in its Section 4 giving $t_h=\ell$. Set all corrected phases equal. As in [ShortPrograms, Section 4](ShortPrograms.md), at every sufficiently large such placement the natural rank satisfies
$$
                          R(d_0-1,k'+1)\le r_{\mathcal R}
$$
where $r_{\mathcal R}$ is the right side of (1). Indeed the first child ending at $Y=b^{k'}$ has at most $r_{\mathcal R}-1$ distinct unlisted outputs, and its listed paths meet in the next child.

Choose $P$ the largest power with $P^{C_1}\le l_2(k)/2$, increasing $C_1>1$ in (3) if necessary. Then $d_0\asymp_b l_2(k)^{1/C_1}$ and the first available height is $o(l_1(k))$. Use a height between $l_1(k)/(2C_2)$ and $l_1(k)/2$ by the bounded ratio property, with $C_2$ fixed. Now $k'\gg_b k^{1/(2C_2)}$ and $k'=O_b(\sqrt k)$. For $\delta_b=1/(2C_1)$ and $0\le e\le l_2(k)^{\delta_b}$ we have $d_0-2-e\ge1$. The interval propagation of [NaturalRanks, (1)](NaturalRanks.md) from $(d_0-1,k'+1)$ to $(e+1,k-1)$ holds, since $k'+1+d_0-2-e\le k-1$ and already $\psi(k'+1)>k$. The second child at exponent $k$ receives every stated start in this natural domain. This proves (1) after including [ZeroExit](ZeroExit.md) and taking common constants and thresholds.

For (2) take $n=\lfloor\log_b X\rfloor+1$, $j=\lfloor l_2(n)^{\delta_b}/(4D)\rfloor$ and $k=n-j$. At the next multiple of $b^k$ the local drift is at most $e+D(j+1)\le l_2(k)^{\delta_b}$ eventually. Every earlier path arrives at an offset below $b^{k-1}$ by the digit length bound. Mark its next first exit as in [ProgrammedExits, Section 3](ProgrammedExits.md), using (1) at that local drift. The distance is $O_{b,e}(b^k)$. Since $j\gg_b l_2(n)^{\delta_b}\asymp_b l_3(X)^{\delta_b}$, we obtain the visit bound
$$
                (X,\ X+X b^{-(l_3(X))^{\eta_b}}]
$$
for $0<\eta_b<\delta_b$. $\square$

The [checks](verify_power_stops.py) include the two changes of coordinate, both prefix weights, and the extra crossing in (8). They use finite inputs and do not certify a starting base.
