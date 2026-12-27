# Prescribing which earlier orbit a short interval joins

Fix a sufficiently large base $b$, put $D=b-1=2^\alpha m$ with $m$ odd, and write $s=s_b$, $F(x)=x+s(x)$, $T_e(x)=F(x)+e$. The integer $e\ge0$ is fixed, and $x\ge0$ is permitted when $x+e>0$. Fix a nonzero label $\mathcal R$ of $x+e\bmod m$, of length $\ell$. Write $l_1(M)=\log_b M$, $l_{i+1}(M)=\log_b l_i(M)$ at large arguments.

**Theorem (hand proof candidate).** Prescribe integers $a$ and $L\ge1$. For every sufficiently large $M$ there are an interval $I_M$ of bounded length independent of $M$, and at most $\ell^\ell$ possible origins $H\equiv a\bmod D$ with $[H,H+L)\subset I_M$, such that
$$
           I_M\subset (M,M+C M/l_2(M)^c)                            \tag{1}
$$
for some $C,c>0$ depending only on the fixed data. Assign to every phase $\phi\in\mathcal R$ **any** permitted start $z_\phi\le M$ of this label. There is one of the prepared origins at which
$$
 \begin{gathered}
     0\le u<L,\quad \phi=a+u+e\bmod m\in\mathcal R\\
       \Longrightarrow\quad H+u\text{ meets }z_\phi
             \text{ at a point at most }M+C M/l_2(M)^c .
 \end{gathered}                                                     \tag{2}
$$
The phases of the targets themselves need not equal $\phi$. Different numbers of steps are allowed. The bounded interval and all possible origins can be fixed **before** choosing the targets.

In particular take $L=m$ and one target for each permanent class, possible for large $M$ by [PeriodBound](PeriodBound.md). One can arrange that all these classes are represented inside **one interval of length $m$**. One may instead make the whole label in a fixed interval of any prescribed finite length join just one specified earlier start. The earlier orbits need not **visit** the chosen interval; representatives start there and meet them later. This distinction is important in view of [CutoffDelay](CutoffDelay.md).

## 1. A family of incoming offsets

We also prove the assertion for the following inputs $y(H)$ in place of $H+u$. Fix an integer $A$ and require $e\equiv2-A\bmod D$, $H\equiv0\bmod D$. Use any fixed list of $(\tau,w)$ with
$$
       \tau\ge1,\qquad w\ge0,\qquad \zeta=1-A-\tau-w\bmod m\in\mathcal R .
$$
Form $y(H)$ by starting at $H-1-A-F(w)-s(\tau)$ and making the updates
$$
                    y\gets F(y)-A-s(u-1),\qquad
                              u=\tau-1,\ldots,1 .                  \tag{3}
$$
The assigned target now depends on $\zeta$. Formula (1) refers to the origins $H$ and the meeting bound of (2) holds also here. The offsets (3) themselves may have spread $O_b(\log M)$.

These are precisely the exit offsets of [LeadGraph, Section 3](LeadGraph.md) after a listed early hit. Thus [TargetPassage](TargetPassage.md) holds in sufficiently large bases **without its two-interval hypothesis**, with a prescribed target for each hit phase. The input to the list still needs to be justified separately. We prove the ordinary and early-hit alternatives separately with the same construction.

## 2. A suitable inner drift

Write $C_0$ for the raised coefficient of [RepresentativeTowers](RepresentativeTowers.md) on the label. At a large integer $n$, among the last $3\ell+1$ exponents of $[n,3n/2]$ choose a $p$ for which the drift
$$
         P=b^p,\qquad d=P-Dp-(C_0+D-1)
$$
survives the first stage of that theorem at index zero. This is possible by its deletion bound. Write
$$
          H_1=\lceil b^{7n/4}\rceil,\qquad
                 X_1=b^{\,b^{H_1-2}},\qquad
                 Y_1=b^{\,b^{2H_1+1}} .
$$
At drift $d$ all starts of the label through $X_1$ meet representatives $0\le v<m$ by $Y_1$.

A second property of this same $d$ is the row test of [SuccessiveRows](SuccessiveRows.md), as checked in Section 3 of RepresentativeTowers. For $1\le k\le\ell$ an offset $z=kd+O(\log d)$ meets the bounded representative $v$ of phase
$$
                          v+d\equiv2^{-k}(z+d)\pmod m               \tag{4}
$$
at drift $d$, within positions $O_b(d^2)$. Indeed $z=kP+O_b(p)$ and $k$ is fixed in the order limit. We use this test for all the phases.

## 3. Preparing every assignment before choosing the inner boundary

Put $\delta=[1-d]_D$, $d'=d+\delta$, where brackets denote the least nonnegative residue. Thus $d'$ is one modulo $D$ and $d\bmod D$ is fixed. The possible rows in (4) permit any target phase on the label. Enumerate all assignments of one representative phase on the label to each input phase, at most $\ell^\ell$ assignments. Associate to each a separate positive integer $R$, with a common residue $d-e-a\bmod D$ in the ordinary case and $d-e\bmod D$ in (3). Take them to be the terms of a sufficiently widely spaced arithmetic progression of difference divisible by $D$. They are **bounded independently of $n$**. We justify the spacing below.

Use $N=b^{q+1}-1$ descending clocks $j=N,\ldots,1$ as in [PhaseBridge](PhaseBridge.md). Take $q$ sufficiently large for all the data before fixing the spacing, and $n$ sufficiently large after fixing both. At each item of each assignment initialize
$$
     r_N=R-1-u\quad\text{for the input }H+u,\qquad
     r_N=R+A+F(w)+s(\tau)\quad\text{for (3)} .
$$
Use a common sequence of translations $T_j\in D\mathbb Z$ with $T_{bj}=T_j$ whenever both are present, and run
$$
      r_{j-1}=F(r_j)+T_j+\delta+c_j.                                \tag{5}
$$
For the ordinary case $c_j=0$. In (3) put $v=\tau-1-(N-j)$ and use $c_j=e+A+s(v-1)$ for $v\ge1$ and zero thereafter. We require nonnegative inputs at $j\ge1$. The aim is
$$
                         r_0=-kd+O(\log d).                         \tag{6}
$$
At an ordinary input choose $1\le k\le\ell$ such that $2^{N-k}\phi$ is the assigned representative phase. For (3) use $2^{N+1-k}\zeta$ instead. The exponents count actual steps from the initial ordinary point or from the early hit.

Initially use zero translations, leaving room for all the nonzero $c_j$. On the remaining clocks the residues $r_j+\delta\bmod m$ double at each step. They are $-2^{N-j}\phi$ in the ordinary case and $-2^{N-j+1}\zeta$ in (3). For the latter, the initial residue is $-2\zeta-(\tau-1)$, and the nonzero-clock corrections remove one unit of that lag per step. Consequently at the same assignment, two equal tested values $F(r_j)+\delta$ after this initial part require the same $k$.

Here are details producing (6) simultaneously. Put $K=\ell+2$. Above $b^q+1$, after the initial part, reserve enough disjoint pairs $j,j-1$ with neither index divisible by $b$, at least one per item over all assignments. They are free coordinates since their multiples by $b$ exceed $N$. On unused indices use zero. At a reserved pair put
$$
      a_*=\min_{\rm unassigned}(F(r_j)+\delta),\qquad
      \lambda=\lfloor (K-k)d/D\rfloor,\qquad
      B_*=\gamma b^\lambda,\qquad
           1\le\gamma\le D,\quad\gamma\equiv a_*+1\bmod D .
$$
Use the common $k$ of the minimizers, and set
$$
     T_j=B_*-1-a_*,\qquad T_{j-1}=\gamma-B_*+D\lfloor a_*/D\rfloor .
$$
Each minimizer reaches $B_*-1$ and then
$$
             D\lambda+2\gamma-2+D\lfloor a_*/D\rfloor+\delta
                                =(K-k)d+O_b(1) .
$$
Every other item reaches $B_*+z$, $z=F(r_j)+\delta-a_*-1\ge0$, and then
$$
                         F(z)+2\gamma+D\lfloor a_*/D\rfloor+\delta . \tag{7}
$$
The intermediate errors $z$ are $O_b(d)$ and smaller than $b^\lambda$. Assigned items remain of the stated order with $O_b(\log d)$ error. They no longer minimize. Before assignment all values outside the exceptional intermediate clocks stay bounded in $n$. More precisely, if the spacing parameter is $B$ and all $R$ are positive and $O(B)$, each ordinary step or pair changes an unassigned input by $O(1+\log B)$ by (7), with constants for the fixed data. The initial values have fixed additive corrections. Taking $B$ sufficiently large keeps all inputs positive and prevents ties between different assignments, as required. If there is no unassigned item left the remaining free translations can be zero.

Finally take $E=D\lfloor Kd/D\rfloor$, set $T_{b^q+1}=qE$ and $T_j=-E$ at $j=1,b,\ldots,b^q$. All other remaining translations are zero. The first $q$ subtractions are covered by the initial credit $qE$ and the last one gives (6). All positive-index residuals are nonnegative, all translations and inputs having size $O(b^{Kd/D})$ where the implied constants depend on the fixed data.

## 4. Positioning the program just above $M$

By PhaseBridge, Section 2, choose positive multiples $Z,v$ of $D$ realizing $s(jZ)-v=T_j$ through $N$. As in [TargetPassage, Section 1](TargetPassage.md), the number of digits of $Z$ and the value of $v$ are $O(b^{Kd/D})$ by the fixed integer matrix of differences. Put
$$
       f=\lceil b^{(K+5)d}\rceil,\qquad W=b^f Z,\qquad
                      \Lambda=(W+v-d'+1)/D .                       \tag{8}
$$
Then $\Lambda$ is a positive integer, $\log_b\Lambda=f+o(f)$, and every positive-index residual is below $b^f$.

Take the parameter in Section 2 to be
$$
                     n=\lfloor(2/3)\log_b l_3(M)\rfloor-c_0
$$
for a sufficiently large fixed integer $c_0$. Then $d\asymp l_3(M)$, since $p$ is within a fixed distance of $3n/2$, and we can make $(K+5)d\le l_3(M)/3$. Also $H_1\asymp l_3(M)^{7/6}$. It follows that
$$
 \begin{gathered}
     l_2(M)=o(\Lambda),\qquad \Lambda=o(l_1(M)),\\
     d+D\Lambda<X_1,\qquad Y_1<b^\Lambda .                           \tag{9}
 \end{gathered}
$$
In detail $f$ grows faster than every fixed power of $l_3(M)$ and is at most $l_2(M)^{1/3}+1$. Thus $f\gg H_1$ with ratio tending to infinity, while $f=o(b^{H_1-2})$. These are exactly the comparisons needed in (9).

Write $t=\lfloor l_1(M)\rfloor+1$, $u_0=\lfloor d/(5D)\rfloor$, and $V=\lfloor M/b^{t-u_0}\rfloor+2$. Give the prefix
$$
         U=V b^{t-u_0-\Lambda}+U_0
$$
a low part $U_0$ made of $d-e-s(V)$ ones. This is a positive number of digits since $s(V)\le D(u_0+1)$. They fit in the available space, and $s(U)=d-e$, with units digit one. Define
$$
                         X=U b^\Lambda,\qquad H=X-NW-R .            \tag{10}
$$
All the origins have the required residue and differ only by their $R$ values. We have $X-M\ge b^{t-u_0}$, $NW+R=o(b^\Lambda)$, and
$$
           X+b^\Lambda-M\le4 b^{t-u_0}
                             \ll M/l_2(M)^c
$$
for a fixed $c>0$ since $u_0\gg l_3(M)$. This gives a common bounded interval in (1) containing every ordinary mask. All of (9)–(10) up to the choice of $R$ is independent of the actual targets.

## 5. Realization and choice of the origin

For any $z_\phi\le M$, follow $T_e$ until first reaching or passing $X$. Every jump before $X$ is $O_b(\log M)<b^\Lambda$. Immediately before $X$ the block of width $b^\Lambda$ has drift $d-1$ since the last digit of $U$ is one. Thus the offset $y$ at the crossing is below $d+D\Lambda$. Immediately afterwards the drift is $d$, with the label computed from $y+d$. By (9) every such $y$ meets a bounded representative within the block. For each input phase select one corresponding representative phase. Choose the origin $H$ of this assignment.

At a program input with position $x$ and $X-1-x=jW+r_j$, $j\ge1$, the exact identity is
$$
               s(x)=d-e-1+D\Lambda-s(jZ)-s(r_j).
$$
It uses $jW+r_j<b^\Lambda$. Applying $T_e$ gives (5) with $c_j=0$, by (8). When computing the preliminary steps of (3), use their indicated shifts instead, which add $c_j$ to the residual update. The initialization in Section 3 is precisely $X-1-x=NW+r_N$ for the respective first point. All steps stay in the digit chart until the final crossing. Hence after the program each item reaches
$$
                           X-1-r_0=X+kd+O(\log d).
$$
Its phase there is $2^N\phi$ or $2^{N+1}\zeta$, respectively. Equation (4) merges it with the very representative selected for its target. These row meetings and those following the target crossings are inside $[X,X+b^\Lambda)$ by (9). Determinism gives (2), including its bound on the meeting point. $\square$

In the early-hit application take the outer drift $e_{\rm out}<e$, $H=Dh$, $P_{\rm out}=b^h$, and a boundary with right drift $e$ and preceding coefficient $A$ as in TargetPassage. Its right chart has width $b^{(P_{\rm out}+H-A+1-e)/D}$, much larger than $X+b^\Lambda$. Thus (3) really connects every listed point to the prescribed orbit in the same physical map. This justifies the application even if two listed points use different actual numbers of steps to reach the boundary.

The [integer checks](verify_local_targets.py) test the corrections, the complementary row and the ranking of all assignments before a target is chosen. The large orders in (8)–(10) are used only in the hand proof.
