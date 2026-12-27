# Removing one exponential from the height of a simultaneous merger

Let $b$ be sufficiently large, $D=b-1=2^\alpha m$ with $m$ odd, and $F(x)=x+s_b(x)$, $T_e(x)=F(x)+e$. Use the label of $x+e\bmod m$ under doubling, with $e,x\ge0$, $x+e>0$. Write $l_j(x)=\log_b^{(j)} x$ for $j$ logarithms. We use the hand proofs of [CoefficientSweep](CoefficientSweep.md) and [SparseSteps](SparseSteps.md).

**Theorem.** For some absolute $A_*>0$ and some $c_b>0$ at each such base, for every sufficiently large exponent $k$ and
$$
                              0\le e\le c_b l_3(k)
$$
all starts below $b^{k-1}$ on a label $\mathcal R$ of period $\ell$ have at most
$$
              r_{\mathcal R}=1+
                   \left\lfloor A_*(\ell\log b/b)^2\right\rfloor     \tag{1}
$$
different first positions at or above $b^k$. Take $r_{\{0\}}=1$. For fixed drift every permitted start through $X$ visits one of at most $r_{\mathcal R}$ positions of its label in
$$
                \boxed{\qquad
                  (X,X+O_{b,e}(X/l_3(X)^{\delta_b})]
                        \qquad}                                    \tag{2}
$$
for some $\delta_b>0$. The sum of the allowances exceeds the number of labels by $O((\log b)^2)$.

This replaces four logarithms by three in both assertions of [ProgrammedExits](ProgrammedExits.md). For labels where (1) is one, the conclusion is a simultaneous common visit. It applies to every label on a set of bases of natural density one by CoefficientSweep. This is a quantitative gain. The proof does not reduce the remaining number of classes when the allowance exceeds one.

## 1. A finite list at a movable boundary

Fix any integer $A$ and a finite list of $(\tau_i,w_i)$ with $\tau_i\ge1$, $w_i\ge0$ and $\zeta_i=1-A-\tau_i-w_i\bmod m$ on the given nonzero label. Assign fixed positive integer rows $k_i$ depending only on $\zeta_i$. Prescribe any arithmetic progression $h\equiv h_*\bmod M$ of heights. Take
$$
                d=b^p-Dp-D,\qquad d_0=d-s_0 ,
$$
where $p$ tends to infinity and $s_0\ge M+3$ is fixed, congruent to $A-1\bmod D$. Thus $d\equiv1$, $d_0\equiv 2-A\bmod D$. For each large $p$ there are arbitrarily large heights $h$ in the progression with bounded successive ratios independent of $p$, beginning at a height at most
$$
                             b^{b^{C_1 d}}                          \tag{3}
$$
for some constant $C_1$ depending on the fixed data. At any of these heights put
$$
           P=b^h,\quad H=Dh,\qquad k'=(P+H-A+1-d_0)/D .
$$
At a boundary $Y$ with local drift $P-H-A$ on the preceding block of width $P^2$ and drift $d_0$ over the next block of width $b^{k'}$, there is a common integer $n_*$ such that
$$
    T_e^{n_*-k_i}(Y-\tau_iP-1-w_i)
       =T_e^{n_*-k_j}(Y-\tau_jP-1-w_j)
       \quad\Longleftrightarrow\quad
                         2^{-k_i}\zeta_i=2^{-k_j}\zeta_j\bmod m .   \tag{4}
$$
The outputs lie in the next block. In particular all listed points can be merged by choosing $1\le k_i\le\ell$ with a single corrected phase. One realization uses $e=d_0-1$ and $Y=b^{k'}$. Indeed $e+D(k'-2h)=P-H-A$. Other external drifts $e<d_0$ can use the prefixes in [PhaseBridge](PhaseBridge.md).

## 2. Spacing on the decreasing indices

Use the $N,B$ of SparseSteps for $a_i=\tau_i-1$ and the stated $k_i$. Write $s=s_b$. Choose a fixed large positive $R_0\equiv s_0\bmod D$ and put $R=NDB+R_0$. With indices decreasing from $N$ to one, take
$$
 \begin{split}
 r_N^{(i)}&= R+A+F(w_i)+s(\tau_i),\\
 r_{j-1}^{(i)}&=F(r_j^{(i)})+T_j+
    \begin{cases}
        d_0+A+s(u-1),&u=\tau_i-1-(N-j)\ge1,\\
        0,&u\le0.
    \end{cases}
 \end{split}                                                       \tag{5}
$$
The extra term vanishes after the first $l=\max_i(\tau_i-1)$ steps. On these steps use $T_j=-DB-s(jD)$. In low coordinates $y_j=r_j-jDB$ the initial value is positive and bounded. Each extra term is $d+O_b(1)$, and $s(y_j)=O_b(\log d)$ there, keeping the inputs positive and in the chart for sufficiently large $B/d$. Thus
$$
             r_{N-l}^{(i)}=(N-l)DB+(\tau_i-1)d+O_b(\log d).
$$
The subscript on the error allows dependence on all fixed data. The congruence in PhaseBridge, (5), gives
$$
                     r_{N-l}^{(i)}\equiv-2^{l+1}\zeta_i\bmod m .
$$
In detail $r_N^{(i)}\equiv-2\zeta_i-(\tau_i-1)$ and the correction at $u\ge1$ is congruent to $u+1$. It changes the subtractive term $-u$ to $-(u-1)$ after doubling. Thus distinct target rows have different residues, as required. SparseSteps gives $T_j=s(jZ)-v$ with $Z,v>0$ divisible by $D$ and
$$
     r_0^{(i)}=-k_i d+o(d),\qquad
         \log_b Z+v=O_b(d),\qquad 0<r_j^{(i)}=O_b(Nd)\quad(j>0).
$$
All these choices precede the choice of the height.

## 3. The physical steps

Put
$$
   W=b^d Z,\qquad \Lambda=(W+v-d+1)/D,\qquad
                      X_0=U b^\Lambda,\qquad H=X_0-NW-R .
$$
Choose $U$ with $s(U)=s_0$ and units digit one. Then $H$ is divisible by $D$ and positive. All positive-index residuals are below $b^d$ and $NW+R=o(b^\Lambda)$. For the progression write $M=M_1M_2$ with $M_1\mid b^\infty$ and $(M_2,b)=1$. In choosing $R_0$ impose $R_0\equiv-Dh_*\bmod M_1$ as well. This is possible since $(M_1,D)=1$, and the other terms in $H$ vanish modulo $M_1$ eventually. For $M_2$ require
$$
                   U b^\Lambda\equiv NW+R+Dh_*\pmod{D M_2}.
$$
As in PhaseBridge, Section 5, choose a fixed $c\ge2$ with $b^c\equiv1\bmod DM_2$. Put $s_0-1$ further ones at places $ic$ or $ic+1$, $1\le i<s_0$. Each choice of the upper place adds $D$ modulo $DM_2$. The required residue agrees modulo $D$, so enough choices are available. The largest place may then move up by multiples of $c$. This proves the progression and bounded-ratio assertions. The initial prefix has bounded length and $\log_b\Lambda=O_b(d)$, proving (3).

From a listed point one step gives position $Y-(\tau_i-1)P+y$ with $y=H-1-A-F(w_i)-s(\tau_i)$. Thus $X_0-1-y=NW+r_N^{(i)}$. At index $j$ the corresponding position is
$$
              Y-\max(u,0)P+y,\qquad X_0-1-y=jW+r_j^{(i)} .
$$
For $j\ge1$, $0<y<X_0<P$, and
$$
               s(y)=s_0-1+D\Lambda-s(jZ)-s(r_j^{(i)}).
$$
As long as $u\ge1$ the low position changes by $s(y)-A-s(u-1)$ after advancing one row. Once $u\le0$ it changes by $s(y)+d_0$. Substitution gives exactly (5) since $W+v=d+D\Lambda-1$. This verifies the positions inductively, also at the last step.

After the $N+1$ steps the position is $Y+X_0+k_i d+o(d)$, using the convention that the constant $-1$ is absorbed by the error. The phase there is $2^{N+1}\zeta_i\bmod m$. The local drift starting at $Y+X_0$ is $d_0+s(U)=d$. Apply [LinearRows, (2)](LinearRows.md) at power $b^p$ and coefficient $D$. Since $d/b^p\to1$, the indicated offsets lie within its fixed positive fraction of a row for each $k_i$, including errors of either sign. Its required iterations fit inside the width $b^\Lambda$ since they use positions $O_b(b^{2p})$ and $\Lambda\gg b^d$ at fixed $b$. Also $X_0+b^\Lambda<b^{k'}$. This proves (4) with $n_*=N+1+b^{p-1}+1$.

## 4. Applying the shorter placement

For a given label use $A=C$ in Section 1, its fixed early list, and the progression in [CoefficientSweep, Section 4](CoefficientSweep.md) where $t_h=\ell$. Use the common corrected phase. The argument of ProgrammedExits, Section 1, now gives
$$
                          R(d_0-1,k'+1)\le r_{\mathcal R}
$$
for every sufficiently large chosen $h$ at the given base. Indeed the natural inputs lie well before the initial block of the list, and all unlisted paths together account for at most $r_{\mathcal R}-1$ offsets at the boundary. The others meet in its next child by (4).

Given a sufficiently large $k$, choose the largest $p$ with $d\le l_3(k)/(2C_1)$. Then $d\asymp_b l_3(k)$ and the height in (3) is $o(l_1(k))$: here $l_1(k)=b^{b^{l_3(k)}}$. By the bounded ratios there is a chosen height
$$
                    l_1(k)/(2C_2)\le h\le l_1(k)/2
$$
with $C_2$ fixed. Hence $k'\gg_b k^{1/(2C_2)}$ and $k'=O_b(\sqrt k)$. For a sufficiently small $c_b>0$, $e\le c_b l_3(k)$ implies $d_0-2-e\ge1$ and
$$
          k'+1+(d_0-2-e)\le k-1\le\psi^{d_0-2-e}(k'+1)
$$
using the propagation function $\psi$ of [NaturalRanks](NaturalRanks.md). Even one application suffices on the right. Thus $R(e+1,k-1)\le r_{\mathcal R}$. All the stated starts enter that second child in its natural domain, proving (1). Use [ZeroExit](ZeroExit.md) for the zero label and take common constants over the finitely many labels.

Finally, in ProgrammedExits, Section 3, put $N_X=\lfloor\log_b X\rfloor+1$, $j=\lfloor \eta_b l_3(N_X)\rfloor$, $k=N_X-j$ for a fixed $0<\eta_b<c_b/(3D)$. The next multiple of $b^k$ has a local drift at most $e+D(j+1)\le c_b l_3(k)$ eventually. The entry bound and placement of first exits in that proof give distance $O_{b,e}(b^k)=O_{b,e}(X/l_3(X)^{\eta_b})$. This gives (2). $\square$

The [checks](verify_sparse_steps.py) include the preliminary shifts, construction of the decreasing indices, and the height and drift identities on reduced inputs. The analytic average along a growing program is a hand estimate.
