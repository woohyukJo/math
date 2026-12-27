# Tracking a finite near hit at speed $b$ with two additional units

Use [FastBracket](FastBracket.md) and its notation on a nonzero minimal rotation orbit $\mathcal P_r$. Let $d=f_r$ have a successful witness at one of the tested orders $n$. Write
$$
 \begin{gathered}
          S=b^{n-1},\quad B=bS=b^n,\quad p=n-D_0,\quad Z=b^p,\quad
          W=Z+b^2,\quad I=Z/b,\quad a=d+2,\\
               D=b-1,\quad s=s_b,\quad F(x)=x+s(x).
 \end{gathered}
$$
We take sufficiently large $b$. Then $-0.01b<d<0.55b$ by (2) there. For the lower comparison take a simple target $E=j b^h$, $1\le j\le b$, for $h$ sufficiently large after fixing the base. At clock zero, one or two use any input at least $-2DN$ of signed order $N\ge h$. Up to the first hit the lower rule is
$$
 x'\ge x+
 \begin{cases}
 s(x), &x\ge0,\\
 DN-1-s(-1-x), &-b^N\le x<0
 \end{cases}
                 +a-s(t),\qquad x-t+a-1\equiv 2^t p_0\bmod D,
                         \quad p_0\in\mathcal P_r .                 \tag{1}
$$
Extra gains are nonnegative multiples of $D$ by the phase. We prove that the target is hit by $E/b$ or
$$
                            x(E/b)\ge E-O_b(1),                     \tag{2}
$$
and that the signed lower edge is never crossed before stopping. We also prove the conclusion at higher coefficients through $2b$ and for ordinary comparisons from a fixed sufficiently large input.

The difficulty in copying [FiniteTracking](FiniteTracking.md) is the speed. A delay of $Z/b$ already lets the upper witness move by $Z$ to leading order. We will use a weighted estimate to finish the initial recovery within that time and the finite projection of the upper witness to bound its peak by $Z+O(b)$ through that same clock.

## 1. The short upper witnesses

Write $u=|\mathcal P_r|$. Then $u<b/2$ by [HalfCell, Section 1](../rivers/HalfCell.md). For each incoming phase parameter $p'$ in the orbit there is an upper comparison at $d$ with that parameter, from some local clock $i_0$, reaching
$$
                 lB-\Gamma_n(d)\quad\text{by }lS,\qquad
                               1\le l\le u .                        \tag{3}
$$
The initial height is at most $H_n=b^4 n^{12}$.

Indeed the original test is at clock length $bS$ and position target $bB$. Choose $l$ so that $\sigma^{lS}p'$ is the original phase extended to the deadline, possible by transitivity. Use the last $l$ clock cells and subtract $(b-l)B$ in position and $(b-l)S$ in time on the final nonnegative excess reaching the near target. To check this, the finite estimate (5) of FastBracket applies on each successive cell to any nonnegative excess over its position pivot. Its inherited entry is at most $2b$ and a fresh one is at most $D(n+1)+2b$. The original entry fits the first cell's larger allowance. The time prefixes add exactly, and in position subadditivity gives the upper inequality. Hence the near target cannot have been attained before the last cell, and the asserted entry and phase follow. Stop the resulting witness $U$ on first attaining (3).

If $i_0\le I$, then throughout the part of this witness up to $I$,
$$
                                 U\le Z+O(b) .                       \tag{4}
$$
For this use [FiniteSpeedB, Sections 1–2](FiniteSpeedB.md) on the smaller target $Z=bI$, with a sufficiently large **constant** parameter there. Its upper proof needs only the absolute coefficient bound, the fixed upper margin $2-U_{\rm av}-d/b$ where $U_{\rm av}\le1$ is its translated fractional-part average, and the ceiling at $d+1-2D$. The lower coefficient assumption of that note concerns the zero-phase conclusion. These upper estimates apply here, exactly as in [TwoStates, Section 3](TwoStates.md). The entry $H_n$ is below the fixed multiple of $Z/b^3$ required there. Thus any first hit of $Z$ occurs within $b^{n_0}$ clocks of $I$, with $n_0$ absolute. In this final range a fresh crossing from below gives excess at most $D+d+s(I-1-i)$, hence $O(b)$, by complementing the clock at input $i$. From an excess $O(b)$ the next step before $I$ falls below $Z$ since the time digit sum is at least $D(p-1-n_0)$. This proves (4) and excludes completion of (3) by $I$.

## 2. A bound during a wait

Use aligned position levels $Y$ which are positive multiples of $B$ and clocks $C_Y=Y/b$. Put $q=\nu_b(Y)\ge n$ and
$$
    M_q=\max(W+\Gamma_n(d)+1,Dq+2b),\qquad
    R_q=\begin{cases}
              Z+2Z/b^4,&q\le Z/b^{10},\\
              3b M_q,&q>Z/b^{10}.
        \end{cases}                                                 \tag{5}
$$
All these bounds are below $b^q/2$. On a nonnegative deficit $v=Y-1-x$ in the last $b^{q-1}$ clocks before $C_Y$, while below the level and within the last $b^q$ spatial positions, complementation gives
$$
                        v'\le F(v)-D-a-s(C_Y-1-t).                 \tag{6}
$$
From floor $M_q$ the peak is at most $R_q$. For large $q$ in (5) this follows from the unrestricted ceiling of [SpeedB, Section 1](SpeedB.md) since $-D-a<-\lceil D/2\rceil-3$. For the first case use the pivot $Y_*=Z+Z/b^4>M_q$ in (6). Its digit sum is two, so the excess has the same ceiling with coefficient increased by two. Crossings into the excess have height at most $D(p+1)+2b$. Their peak $O(b^2(p+1))$ is below $Z/b^4$ and proves (5).

Suppose a level $Y\le E$ is reached within its last $b^{q-1}$ clocks or approached from below to distance at most $W+\Gamma_n(d)$ there. In the latter case use (6) until a hit or its clock. Once attained, wait for its clock, stopping at the target if reached. As in [SpeedFront, Section 2](SpeedFront.md), on a fall before $C_Y$ take the highest differing position $q'$ of $x$ and $bt$, and the next multiple $Y'$ of $b^{q'}$ above $bt$. Then $q'\ge q$, $Y\le Y'\le x$, $\nu_b(Y')=q'$ and $C_{Y'}-t\le b^{q'-1}$. On this fall the new deficit is at most $D(q'-1)-a-2\le M_{q'}$. Continue with (6) at this level or resume waiting if already back above it. All charts are justified by (5) up to a first failure. This gives a matched start at this or a higher level with $x(C_Y)\ge Y-1-R_q$ for the level finally used. If the final level $E$ was only approached, we use below the stronger fixed-floor consequence of (6).

## 3. Recovering in time to start the comparison

At a matched start put $z=x-Y$ and $i=t-C_Y$. At the origin put $Y=C_Y=0$ and $q=N$, which is in the second case of (5) for all sufficiently large $h$ at fixed base. In a group of $l$ cells as in (3), stop for a wait if a new level is attained by its clock in its own cell. This includes reaching it before the first step of that cell.

At a negative input $z=-1-v$, before a stop the lower inequality in this coordinate gives
$$
                    v'\le F(v)+1-Dq-a+s(i).                        \tag{7}
$$
The aligned prefix of the time costs at most $s(C_Y)+s(i)$ by subadditivity. The position identity uses $-b^q\le z<0$. At any fresh fall below zero the deficit starts at most at $D(n+1)+2b$ by the matched prefix inequality of Section 4 below. Throughout $0\le i<lS$, $s(i)\le D(n-1)+l-1$, so the coefficient after $F(v)$ in (7) is at most $l-D-a$. It is below $-\lceil D/2\rceil-3$. Indeed if $u<b/3$ use $a>-0.01b$. Otherwise the whole period is at least $b/3$, so the discrepancy estimate of [GroupSpeed](GroupSpeed.md) gives $\Xi=1/2+o(1)$ by $\Xi\ge1-U_{\rm av}$. Then $a/b=1/2+o(1)$ and $l\le u<b/2$. By the ceiling of SpeedB every fresh deficit is $O(b^2(n+1))=o(Z)$.

For $q>Z/b^{10}$ an initial deficit of size at most $R_q$ is eliminated by clock $I$. In fact through local clock $b^{14}$, while $v\le R_q$ the bound on $s(v)+s(i)+1+|a|$ is below $Dq/2$. This follows from $\log_b R_q=O(1+p+\log_b q)$ and the exponential lower bound on $q$. Each step in (7) therefore reduces the deficit by at least $Dq/2$. The ratio $R_q/(Dq)$ is $O(b^{11})$, so these clocks suffice even with the allowed delay at the origin.

For $q\le Z/b^{10}$ the starting clock is zero locally. Suppose $z(0)<0$. We prove return by clock $I$ directly. If $z(0)\ge-Z$, add $Z$ in position. Otherwise add $2Z$. Write $y=z+jZ$ with $j=1$ or $2$ accordingly. Initially $0\le y<Z$, and for $j=2$ we have $y(0)\ge Z-3Z/b^4$. Until $y$ reaches $jZ$, the local rule gives
$$
                y'\ge F(y)+a+D(q-p)-j-s(i).                        \tag{8}
$$
This follows by complementation below $jZ$. In particular the new coefficient is at least $12\,000\,000 b$ since $q-p\ge D_0$. No negative output precedes the hit by [SpeedB, part 1](SpeedB.md), whose barrier proof is uniform at the present growing order $p$ and the one-digit targets $Z,2Z$. The barrier before the final extra step uses only the inequalities for its internal carry orders. Its final digit margin holds since $p\to\infty$.

If there is no hit by $I$, the ordinary digits of $y$ through these clocks coincide with $S_p(y)=s(y\bmod Z)+\lfloor y/Z\rfloor$. Use the lower weight in [TightSpeed, Section 3](TightSpeed.md) with fixed $\epsilon=1/40$, $k_*=1000$ and coefficient reduced to $12\,000\,000 b$. Here $C_2=11\,000\,000$ and the weight gain in [HigherSpeed, (5)](HigherSpeed.md) is at least $1+c_0(\log b)/b$ for some absolute $c_0>0$. The integral between $y(0)/Z$ and $y(I)/Z$ is at most one for $j=1$. For $j=2$ it is at most $e^{-\lambda}+6/b^4$ since the normalized integral over $[1,2]$ equals $e^{-\lambda}$, the weight parameter $\lambda$ is positive and the density is at most two on $[0,2]$. This is also a contradiction. This proves return by $I$ with the small relative excess of the initial deficit included.

## 4. Following the witness and finishing

Begin tracking at the later of the first nonnegative return and $i_0$, using the original clock when the entry is nonnegative. If $i_0$ is later, then $U(i_0)\le H_n$ and a fresh negative deficit is $o(Z)$ by Section 3. Otherwise $z\ge0$ and (4) applies. In both cases $U-z\le W$ unless we have already stopped for a wait. This is before completion of the witness.

At local time $i=t_1S+v$, $0\le v<S$, until the first stop we have $z<(t_1+1)B$. For $z\ge0$ write $z=t_2B+w$ with $0\le t_2\le t_1<l$, $0\le w<B$. Writing $M=Y/B$, the prefix inequality is
$$
      s(M+t_2)-s(M+t_1)\ge t_2-t_1,\qquad
      s(Y+z)-s(C_Y+i)\ge s(z)-s(i),
$$
by subadditivity and $l<b$. This holds also at the origin on the nonnegative side. For $z<0$, (7) supplies the lower signed rule of order at least $n$.

The difference $U-z$ is $2\bmod D$. For every $0\le w\le W$ in that residue one has $F(w)\le W+2$. Indeed below $Z$ use $Dp<b^2$, and at or above $Z$ remove its leading digit and use the one-unit inequality through $b^2$ of [ExactLiftMargins](ExactLiftMargins.md). If $0\le z\le U$ this gives $U'-z'\le F(U-z)-2\le W$ by subadditivity. The same holds for $z<0$ since $-W\le z<0$ and
$$
             1+s(U)=s(B+U)\le s(B+z)+s(U-z)
                              =Dn-s(-1-z)+s(U-z).
$$
Here $U<lB$ before the hit. If $z>U$, the difference after the step is at most $D(n+1)-2<W$ by the digit bound on $U$. Thus the comparison persists through the witness stop or an earlier wait.

At success we are within $W+\Gamma_n(d)$ below the matched target $Y+lB$ or have reached it. If an intervening level was attained use the waiting rule. Otherwise this near attainment must be in the last cell of the group because $W+\Gamma_n(d)<B$. It therefore qualifies for Section 2. The construction progresses by at least one aligned level at each group. Continue while the matched start is below $E-bB$. A wait can advance further than planned but not past the target before it has been hit.

If the new matched level is in $[E-bB,E)$, its order is at most $n+1$ because $E$ is divisible by $b^{n+2}$. Its deficit bound at the cut and its remaining distance to $E$ are fixed at this base. A fixed floor below $E$ stays bounded in deficit by (6) through the deadline, since these clocks are in the last $b^{\nu_b(E)-1}$ positions of the time chart. This proves (2) and likewise handles a direct near attainment of $E$. The negative-coordinate argument in Section 3 and the positive-level waits keep all the required signed and ordinary charts valid.

To raise $a$ to $a+j'$ with $0\le j'\le2b-a$, use the comparison for $x+j'$ at $a$. Subadditivity on nonnegative inputs, and the same inequality after adding $b^N$ to negative inputs, give the allowed nonnegative extra multiples of $D$ as in [LowerTerminal, Section 1](LowerTerminal.md). A near attainment for $x$ followed by no hit is retained by (6) with the actual coefficient. For an ordinary start at clock zero take an initial height in $[B,B+D)$ of the prescribed residue and begin with the first wait. Every pivot is positive, and the deficit bounds keep the comparison positive throughout. Thus ordinary exact witnesses exist with a fixed floor, proving the upper endpoint for the two least coefficients in [FastBracket](FastBracket.md). $\square$

The [integer checks](verify_fast_bracket.py) test the two different orders, clock prefixes, deficit formulas and the two-unit margin. No velocity estimate is taken from a numerical fit.
