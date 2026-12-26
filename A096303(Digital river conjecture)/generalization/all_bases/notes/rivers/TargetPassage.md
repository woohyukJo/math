# Joining all early passages to one specified offset above the cut

Write $D=b-1=2^\alpha m$, $s=s_b$, $F(x)=x+s(x)$ and $T_e(x)=F(x)+e$. Fix a nonzero doubling cycle $\mathcal R$ modulo $m$, of length $\ell$. Assume (1) and the bounded rank hypothesis of [BoundedRepresentatives](BoundedRepresentatives.md) at coefficient $A$. They follow under the assumptions of [PhaseBridgeSeveral](PhaseBridgeSeveral.md).

Take a fixed external drift $e\ge0$, a finite list of early pairs
$$
        \tau\ge1,\quad w\ge0,\qquad
        \zeta=1-A-\tau-w\bmod m\in\mathcal R
$$
and **one** nonnegative integer $z_*$ with $2-A+z_*\bmod m\in\mathcal R$.

**Theorem.** For arbitrarily large $h$ there is a cut $Y$ of the form in [PhaseBridge](PhaseBridge.md), with $P=b^h$ and drift $P-Dh-A$ on the preceding block of width $P^2$, such that **all**
$$
                         Y-\tau P-1-w
$$
in the list meet $Y+z_*$ under $T_e$. The step counts can be different. The drift immediately after $Y$ can be any fixed positive $d_0>e$ in the residue $2-A\bmod D$.

The point above $Y$ may take a very large number of steps to reach the inner cut. We first prepare the ability to choose any one of the $\ell$ phases there, with the same inner cut and the same two drifts in all cases. Its trajectory in local coordinates is then independent of the remaining choice. This is why we can choose the required phase **after** finding a representative for that trajectory.

## 1. Allowing the last drift in a prescribed residue

Use a large drift $d\equiv2-A\bmod D$ with the properties of BoundedRepresentatives. Section 3 will specify the size of the interval needed in that theorem. Write $\delta=[1-d]_D$ for the least nonnegative representative. We use the translation device of [PhaseBridge, Section 2](PhaseBridge.md). For fixed $n$, translations $T_j$ are now allowed whenever
$$
 T_j\equiv\delta\bmod D,\qquad T_j=T_{j/b^{\nu_b(j)}}\quad(1\le j\le n).
$$
Here $\nu_b(j)$ is the number of trailing zero digits. There are $Z>0$, $Z\equiv0\bmod D$, and $v>0$, $v\equiv-\delta\bmod D$, with
$$
                          s(jZ)-v=T_j . \tag{1}
$$
Apply that device to $T_j-\delta$ and subtract $\delta$ from its baseline, including a fixed dummy slot to keep the baseline positive. Moreover the digit length of $Z$ and the value of $v$ are at most $C_n(1+\max_j |T_j|)$ for fixed $b,n$. Indeed the triangular integer matrix there and its inverse are fixed, so the sum of absolute slot multiplicities has this bound. Each slot uses only a fixed number of digits and a fixed contribution to the baseline.

## 2. All choices prepared at once

Write $K=\ell+2$. For each possible target $\eta\in\mathcal R$ and each pair choose $1\le k\le\ell$ with $2^k\zeta=\eta$ modulo $m$. Choose $q$ sufficiently large and $n=b^{q+1}-1$ so that above $b^q+1$, after $\max \tau$ initial steps, there are disjoint consecutive pairs of indices $j,j-1$ with $b\nmid j$ and $b\nmid j-1$, at least one pair per entry of this enlarged list. Each such index is free since its product by $b$ is above $n$.

Choose large fixed positive multiples $R_\eta$ of $D$, separated as described below. In descending order $j=n,\ldots,1$ run all the entries together by
$$
 \begin{aligned}
 r_n&=R_\eta+A+F(w)+s(\tau),\\
 r_{j-1}&=F(r_j)+T_j+c_{\tau,j},\\
 u&=\tau-1-(n-j),\qquad
 c_{\tau,j}=\begin{cases}
 d_0+A+s(u-1),&u\ge1,\\
 0,&u\le0.
 \end{cases}
 \end{aligned} \tag{2}
$$
One translation at each index is used for the entire enlarged list. We require nonnegative inputs and the outputs
$$
                         r_0=-(K-k)d+O(\log d). \tag{3}
$$
Use $T_j=\delta$ by default, in particular until all $u\le0$. Direct substitution gives
$$
              r_j\equiv d-1-2^{n-j+1}\zeta-\max(u,0)\pmod m. \tag{4}
$$
In the initial congruence use $R_\eta\equiv d-d_0$ and $d_0\equiv2-A$. In the update use $c_{\tau,j}\equiv u+1$ when $u\ge1$.

For the reserved pairs use the minimum construction from PhaseBridge with the following changes. Take the minimum $a$ of $F(r_j)$ among unassigned entries. We show below that all its minimizers have the same target. They also have the same $\zeta$ by (4), so use their common $k$. Set
$$
 \lambda=\lfloor kd/D\rfloor,\quad
 C=\gamma b^\lambda,\quad 1\le\gamma\le D,\quad
 \gamma\equiv a+1+\delta\bmod D,\qquad
 T_j=C-1-a,\qquad T_{j-1}=\gamma-C+\delta .
$$
The minimizers go to $C-1$, then to $D\lambda+2\gamma-2+\delta$. Assign these entries. The others go to $C+z$, $z=F(r_j)-a-1\ge0$, then to $F(z)+2\gamma+\delta$. As in PhaseBridge, an assigned entry is at $kd+O(\log d)$ outside the intermediate steps and an unassigned entry is bounded independently of $d$. In particular $z<b^\lambda$ and prior assignments never minimize while unassigned entries remain.

To justify separation, number the $\ell$ targets and take $R_\eta=iD L$ for $1\le i\le\ell$ and a large fixed integer $L$. Until assigned, the non-intermediate inputs are $O_{b,n}(L)$, allowing constants depending on the fixed data. This follows by induction using the formula for $F(z)+2\gamma+\delta$ and the default updates. Between two still unassigned entries each such update changes their difference by $O_{b,n}(1+\log L)$, since the deducted minimum is common and the digit sums have that bound. The same estimate holds on evaluating $F$ to find the minimum. There are at most $n$ updates. Thus different targets never tie for the minimum for sufficiently large fixed $L$. We take $d$ large only after fixing $L$.

Once the assignments are complete, put $E=D\lfloor Kd/D\rfloor$. Use $T_{b^q+1}=\delta+qE$ and set $T_j=\delta-E$ at $j=1,b,\ldots,b^q$. Leave all other unused translations at $\delta$. These prescriptions obey (1). The $q$ subtractions before $j=1$ are paid for by $qE$, keeping all inputs nonnegative. The final subtraction gives (3). In particular the sizes of the translations and every input are $O(b^{\ell d/D})$ with constants depending only on the fixed data.

## 3. Choosing the scale before the target

Take the drift $d$ of BoundedRepresentatives with $B=\ell+5$, and let $B'$ and $k_2=\lfloor b^{B'd}\rfloor$ be as there. Use (1) and put
$$
 L_0=\lceil b^{(\ell+2)d}\rceil,\quad W=b^{L_0}Z,\quad
 \Lambda=(W+v-d+1)/D,\quad X=U b^\Lambda
$$
with $U$ a repunit of length $d-d_0$. Here $\Lambda$ is integral because $v\equiv d-1\bmod D$. The bound of Section 1 and the padding give, for large $d$,
$$
 \max_{\eta,\tau,w,j\ge1} r_j < b^{L_0},\qquad
              k_2+2 < \Lambda,\qquad
              d+D\Lambda\le b^{\,b^{B d}} . \tag{5}
$$
Indeed the digit length of $W$ is $L_0+O(b^{\ell d/D})$, so $\Lambda$ grows faster than $b^{B'd}$ but has digit length less than $b^{Bd}-2$.

Run $T_{d_0}$ from $z_*$ to its first position $X+y$ at or above $X$. The drift on the block of width $b^\Lambda$ just before $X$ is $d-1$, and just after it is $d$. All earlier jumps are at most $O_b(d+\Lambda)<b^\Lambda$ by digit length. Thus $0\le y<d+D\Lambda$ and $y+d\bmod m\in\mathcal R$. By (5) and BoundedRepresentatives there is $0\le v_*<m$ with $v_*+d\bmod m\in\mathcal R$ such that $y$ and $v_*$ meet at drift $d$ by their first exits at $b^{k_2}$. The exit positions are at most $b^{k_2}+d+Dk_2<b^\Lambda$, so this is an actual meeting in the block at $X$.

Now select the unique target with
$$
                  2^{n+1-K}\eta\equiv v_*+d\bmod m . \tag{6}
$$
Everything through (5) and the entire trajectory just used were independent of this choice.

## 4. Realization and the class count

Put
$$
 H=X-nW-R_\eta,\qquad h=H/D,\qquad P=b^h,\qquad
 \theta=(P-H-A+1-d_0)/D,\qquad Y=Vb^\theta P^2 ,
$$
where $V$ is a repunit of length $d_0-e$. The congruences give positive integer $h,\theta$ for all large $d$. Indeed $X\equiv d-d_0\equiv R_\eta\equiv0\bmod D$, and $P\equiv1\bmod D$. The drift before and after $Y$ is as asserted, with ample room for the entire interval through $Y+X+b^\Lambda$ since $X+b^\Lambda<P$.

Use the physical calculation of [PhaseBridge, Section 4](PhaseBridge.md). From $Y-\tau P-1-w$ the first update gives $Y-(\tau-1)P+y_1$ with $X-1-y_1=nW+r_n$. Each subsequent input has offset $y_j'$ with $X-1-y_j'=jW+r_j$ on row $Y-\max(u,0)P$. These quantities $jW+r_j$ are nonnegative and below $b^\Lambda$ by construction. In particular
$$
 s(y_j')=d-d_0-1+D\Lambda-s(jW+r_j),\qquad
 s(jW+r_j)=s(jZ)+s(r_j).
$$
Using $W+v=d+D\Lambda-1$ yields exactly (2). After $n+1$ steps every listed orbit therefore reaches
$$
                     Y+X+z,\qquad z=-1-r_0=(K-k)d+O(\log d).
$$
Its phase there is $z+d\equiv 2^{n+1}\zeta\bmod m$. With row $K-k$ the corrected phase is $2^{n+1-K}\eta$, which equals $v_*+d$ by (6). SingleDrift now merges this offset with $v_*$ at drift $d$ well within width $b^\Lambda$. By determinism, both this meeting and that of $y$ with $v_*$ lie on a single orbit, so all listed points meet $Y+z_*$. This proves the theorem. $\square$

**Corollary.** Under the hypotheses of PhaseBridgeSeveral let $p_+$ count the tags of the lower sets having a recurring record of the second kind, as in [RecurringPassages](RecurringPassages.md). The number of meeting classes at any fixed $e$ on this label is at most
$$
 \boxed{\quad\min\left\{\frac{\ell}{g}|\mathcal M|,\ \max(1,p_+)\right\}.\quad} \tag{7}
$$
Indeed when $p_+>0$ take $z_*$ to be any one of those offsets and use the whole finite list of early pairs. Every fixed finite family of starts enters the four preceding blocks as in PhaseBridgeSeveral for sufficiently large placements. Each is represented by one of the $p_+$ points above the cut, including every early arrival via the specified one. There is no need for the specified offset itself to be attained by an earlier start. If $p_+=0$ use PhaseBridge directly. The other bound is [RepeatedPassages](../common/RepeatedPassages.md). This proves (7), in particular coalescence when $p_+\le1$. The proof does not merge two different prescribed offsets above the cut.

The [integer checks](verify_target_passage.py) cover the finite rank comparisons, the simultaneous choices in (2), the common translation residue and the phase match. They do not compute the limiting rank or verify a general exit hypothesis.
