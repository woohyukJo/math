# Prescribed targets on increasing intervals near every cutoff

Let $b$ be sufficiently large, $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$, $F(x)=x+s(x)$. Use $T_e=F+e$ with fixed $e\ge0$ and permitted starts $x\ge0$, $x+e>0$. Fix a nonzero doubling label $\mathcal R$ of $x+e\bmod m$, of period $\ell$, and a residue $a\bmod D$. Put
$$
       \eta=\exp(-(\log\log b)^{3/2}/2),\qquad
          J=\log_b\log_b X,\qquad R_X=J^{1-4\eta}.
$$

**Theorem (hand proof candidate).** For every sufficiently large $X$ there is a list of at most $\ell^\ell$ origins $H\equiv a\bmod D$, all in one interval of length $O_b(J)$ inside
$$
                            (X,\ X+X b^{-R_X}].                     \tag{1}
$$
For each phase $\phi\in\mathcal R$ prescribe an arbitrary permitted target $z_\phi\le X$ of this label. Then at one of the prepared origins,
$$
 \boxed{\quad H+u\ \text{meets}\ z_\phi,\qquad
      0\le u\le R_X,\qquad \phi=a+u+e\bmod m\in\mathcal R .
         \quad}                                                     \tag{2}
$$
The meetings occur inside (1), possibly after different numbers of steps. The origins are fixed **before** choosing the targets. A single phase may choose the target of any other phase in the same label.

In particular one can prescribe one target for the whole label in an interval of growing length, or make every permanent class of the label occur in that interval. For the latter take a representative from each class, possible for large $X$ by [PeriodBound](PeriodBound.md), and assign a different phase to each representative. As in [LocalTargets](LocalTargets.md), the earlier orbits need not themselves visit this short interval. That note supplies origins of bounded spread at a fixed input length. Here we allow larger spread and obtain both a growing length and a smaller distance above $X$.

## 1. The two small scales

Set $n=\lfloor(\log_b J-5)/(1+2\eta)\rfloor$. Use [ShortRepresentatives](ShortRepresentatives.md) to take $n-3\ell\le p\le n$ with
$$
         P=b^p,\qquad d_1=P-Dp-(C+D-1)
$$
and the property (1) of that note. Here $C$ is the raised coefficient on the negative stable lift. In particular all starts at drift $d_1$ on the label through $X_n=b^{b^n}$ meet some bounded representative $v<m$ by $Y_n=b^{b^{\lceil(1+2\eta)n\rceil}}$. We have
$$
              P\asymp_b J^{1/(1+2\eta)},\quad
            R_X=o(P/p^{10}),\quad P=O_b(J).
$$
Use a second exponent
$$
             f=b^{\lceil(1+2\eta)n\rceil+1}.
$$
It satisfies $f\asymp_b J$, $f\le J/b^3$, $P=o(f)$ and $Y_n<b^f$. All thresholds and constants may depend on the fixed data.

## 2. Preparing the choices

Use the auxiliary subtraction $A=L+1$ of [StationaryCycles](StationaryCycles.md) on $\mathcal C=-\mathcal R$. Choose $1\le c\le D$ with
$$
                          c\equiv 1+A-d_1\pmod D.
$$
Use one group in [GroupedStarts](GroupedStarts.md) for each assignment $\gamma:\mathcal R\to\mathcal R$, with distinct fixed $t_\gamma$ as in that note. Take its common $M,N,B_0=C_0P$ from the extension of PowerStops there. Put $H_p=\lfloor P/p^{10}\rfloor$.

For each group choose an integer $R_\gamma^0=t_\gamma P+2H_p+O_b(1)$ with
$$
            R_\gamma^0\equiv 1+A-e-a\pmod D,\qquad
            R_\gamma=NcB_0+R_\gamma^0 .
$$
Use residuals with starting values $r_N=R_\gamma-1-u$ for $0\le u\le R_X$, retaining the indicated label. The low coordinates are in (1) of GroupedStarts, and
$$
                     y_N-A=R_\gamma^0-1-u-A\equiv-\phi\bmod m .
$$
At this site prescribe the residue of $k$ by
$$
                   2^{\,N+1-(cC_0-M)-k}\phi=\gamma(\phi)\pmod m.   \tag{3}
$$
This is well defined modulo $\ell$. The data in (3) can change with $p$ since the possible choices at the fixed base form a finite set and $N$ has been fixed. Run the single simultaneous construction of GroupedStarts, Section 3. It supplies $Z,v$ with
$$
 \begin{gathered}
    Z\equiv-c,\quad v\equiv c+A\pmod D,\quad
      \log_b Z=o(P),\quad v=c B_0+A+o(P),\\
        r_{j-1}=F(r_j)+s(jZ)-v,\qquad
        0<r_j<P^3,\quad r_0=(M-k)P+o(P).
 \end{gathered}                                                     \tag{4}
$$
Every target choice is available using the same $Z,v$.

## 3. Positioning the origins

Set
$$
          W=b^f Z,\qquad d=d_1-s(Z),\qquad
               \Lambda=(W+v-d+1)/D .
$$
We have $d\equiv1+A\bmod D$, $d=P+o(P)$, and $\Lambda$ is integral. From (4),
$$
                 \log_b\Lambda=f+o(P)+O_b(1),\qquad
                       J=o(\Lambda),\quad\Lambda=o(\log_b X).
$$
Take $q=\lfloor\log_b X\rfloor+1$ and $l=\lfloor P/(8D)\rfloor$. Use
$$
   V=\lfloor X/b^{q-l}\rfloor+2,\qquad
   U=V b^{q-l-\Lambda}+U_0,\qquad Y=U b^\Lambda ,
$$
where $U_0$ is the repunit with $d-e-s(V)$ ones. This is positive since $s(V)\le D(l+1)$. Its digits fit below those of the first term since $P+\Lambda=o(q)$. Thus $s(U)=d-e$ and its last digit is one. Set
$$
                            H_\gamma=Y-NW-R_\gamma .
$$
All these origins have residue $a$ since $W+cB_0\equiv0\bmod D$. They differ by $O_b(P)$. Moreover
$$
           Y-X\ge b^{q-l},\qquad NW+\max R_\gamma=o(b^\Lambda),
                  \qquad Y+b^\Lambda-X\le4 b^{q-l}<X b^{-R_X}.
$$
The last inequality follows from $R_X=o(P)$. Hence the origins, their intervals of starts, and the full comparison block after $Y$ fit inside (1).

From the origin $H_\gamma+u$, at index $j$ the distance to $Y-1$ is $jW+r_j$. At positive indices the digit sum of the position is $d-e-1+D\Lambda-s(jZ)-s(r_j)$ since $r_j<b^f$. Thus (4) follows exactly as in [PowerPrograms, Section 4](PowerPrograms.md). After $N$ updates the distance is $r_0$. One more step gives
$$
               Y+W+v-1-F(r_0)=Y+W+(cC_0-M+k)P+o(P).
$$
Over the width $b^f$ starting at $Y+W$, the physical drift in local coordinates is $d+s(Z)=d_1$. The row test of [SuccessiveRows](SuccessiveRows.md) at coefficient $C+D-1$ applies as in ShortRepresentatives. The fixed positive width accommodates the $o(P)$ displacement. Thus each site meets the bounded representative $v'<m$ of phase $v'+d_1=\gamma(\phi)\bmod m$ there, by (3). The row meetings use only $O_b(P^2)$ positions locally.

## 4. Turning representatives into arbitrary targets

There is a point to check because an earlier path may jump past $Y+W$ on its first approach to $Y$. Before $Y$, every jump is $O_{b,e}(\log X)<b^\Lambda$, so the crossing step comes from the preceding block of width $b^\Lambda$ with drift $d-1$. Its length is at most
$$
                       d-1+D\Lambda=W+v .
$$
A path jumping directly to or beyond $Y+W$ therefore arrives at an offset less than $v=O_b(P)$. On the other hand a path entering $[Y,Y+W)$ uses the local rule at $d$, so its first offset at $Y+W$ is at most $d+D(1+\lfloor\log_b W\rfloor)$. Both bounds are $O_b(J)<X_n$. They are also below $b^f$.

Now take the given targets. Their first offsets at $Y+W$ belong to the correct label at $d_1$. By Section 1 they each meet some bounded representative by position $Y+W+Y_n$, inside this block. For each $\phi$ take $\gamma(\phi)$ to be the phase of that representative for the target $z_\phi$. Select the corresponding prepared origin. Both meetings occur on the orbit of the chosen representative and stay within (1). This proves (2). $\square$

## 5. Early records instead of ordinary offsets

The same result holds for the input formula (3) of LocalTargets, with $a=0$ there, $e\equiv2-C'\bmod D$ and a fixed finite table $(\tau,w)$ of coefficient $C'$. In this variant one may simultaneously use **every** $H_\gamma+u$ with $0\le u\le R_X$, $D\mid u$, as the parameter of that formula, assigning targets by the hit phase $\zeta=1-C'-\tau-w\bmod m$. In particular the parameter can run over a consecutive interval after division by $D$.

Indeed take $R_\gamma^0\equiv1+A-e\bmod D$. Use the same groups, now for the phases $\zeta$, with
$$
   r_N=R_\gamma-u+C'+F(w)+s(\tau),\qquad
   r_{j-1}=F(r_j)+s(jZ)-v+e+C'+s(l'-1)
$$
while $l'=\tau-1-(N-j)\ge1$. Afterwards use (4). The bounded initial corrections, before any adjustable step, keep the low coordinates in the interval of GroupedStarts up to changing $2H_p$ by $o(H_p)$. In fact the initial point is $t_\gamma P+2H_p+o(H_p)$ and each of these finitely many steps changes it by $O_b(p)$. The phase calculation of PowerPrograms, Section 2, gives the negative of $2^{l+1}\zeta$ after $l$ preliminary steps covering these corrections. Thus replace $N+1$ by $N+2$ in (3), and select the representative by the same argument. The preliminary positions remain below $Y$ since $NW$ exceeds every fixed multiple of $W$. This proves the variant. The [checks](verify_growing_targets.py) test the changes of drift, representative selection, and placement identities.
