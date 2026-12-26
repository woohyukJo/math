# Linear-width intervals in linearly many rows at a single drift

Use $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$ and $T_d(x)=x+s(x)+d$. A phase is $x+d\bmod m$. Its doubling cycle is the label. Fix a sufficiently large base $b$ and a nonzero label. Let $\mathcal P$ be the full stable lift of its negative modulo $D$.

**Theorem.** There is a constant $\epsilon_b>0$ with the following property. For every sufficiently large $h$ put
$$
             P=b^h,\qquad H=Dh,\qquad Q=P/b,\qquad d=P-H-A,
             \qquad \lceil4b/5\rceil\le A\le b .
$$
For all integer pairs $(i,x)$ with
$$
            0\le i\le\epsilon_b P,\qquad x\ge0,\qquad
                    |x-iP|\le\epsilon_b P \tag{1}
$$
on the prescribed label at drift $d$, simultaneously,
$$
 \boxed{\quad
 T_d^{\,Q+1-i}(x)=T_d^{\,Q+1-i'}(x')
 \quad\Longleftrightarrow\quad
 2^{-i}(x+d)\equiv 2^{-i'}(x'+d)\pmod m .
 \quad} \tag{2}
$$
One can take the same constant for all nonzero labels at this base. The coefficient range can be enlarged on individual labels as described in Section 1.

In particular the entire interval $[0,\epsilon_b P]$ merges at equal times by phase on the nonzero labels, using only the single drift $d$. The windows are centered on multiples of $P$. This is significant for large row indices since $i(P-d)$ can be larger than a window. The result complements [SingleDrift](SingleDrift.md), which can position the drift near any prescribed size with an arbitrary residue. The present drift has a special form. Both the window width and the number of rows here have positive ratio to $d$ at a fixed sufficiently large base.

## 1. Coefficients allowed by the speed-$b$ table

Write $U=\sup_z |\mathcal P|^{-1}\sum_{r\in\mathcal P}\{z+r/D\}$ and $L=\log b$. We may use every integer $A$ for which
$$
 \begin{split}
        &\lceil b/2\rceil+10\le A\le(2-U-L^{-2})b,\\
        &\text{every string of }\lfloor b/2\rfloor\text{ consecutive phases in }\mathcal P\\
        &\hspace{18mm}\text{contains at least sixteen occurrences with }D/2\le r<A-12 .
 \end{split} \tag{3}
$$
This includes the displayed range in the theorem. Indeed $1-U\gg1/L$ by [SpeedEnvelope, Section 2](../comparison/SpeedEnvelope.md). Every $2\lceil\log_2 b\rceil+2$ consecutive phases include one with $D/2\le r<3D/4$, by [SpeedB, Section 3](../comparison/SpeedB.md).

Here is the verification of [SpeedBRecords](../comparison/SpeedBRecords.md) at (3). Its upper estimates only need $|A|\le2b$ and, after crossing the upper edge in a cell with starting allowance $\theta=L^{-3}$, the gap
$$
                     2-U-A/b-3\theta-2/b\gg L^{-2}.
$$
In fact the constant in the upper velocity can be taken $1-\frac14 L^{-2}$ for large $b$ in that part of the proof, by the same exponential bound there. The ceiling after the last two maximal clock digits uses $A+1-2D$. If $A$ is close to $3b/2$, then $U\ge1/2$ and the subtraction of $bL^{-2}$ still gives $A+1-2D\le-\lceil D/2\rceil-3$ for large $b$.

For the lower estimate use the barrier in SpeedB, Section 2. At each target $Y=j b^h$ with $1\le j\le b$ and clock $I=Y/b$, the argument of its Section 3 applies if there has been no hit before $I$. Take the last $\lfloor b/2\rfloor$ inputs. The estimates there use only that this length plus twenty is less than $b$. In the notation $\delta=b-A$, $x_i=bi+\delta+r_i+D n_i$, one has $n_i\ge-12$, and
$$
              n_{i+1}\ge n_i+\lfloor2r_i/D\rfloor
                      -\lfloor(\delta+r_i-n_i)/b\rfloor .
$$
The barrier gives the sharper bound
$$
                   n_i\ge(-8b-\delta-r_i)/D>-10
$$
for large $b$. Thus the final floor is at most one, and equality requires $r_i\ge A-10>D/2$ throughout the range. At every occurrence in (3) the count increases. This would give $n_I\ge4$ and $x_I\ge Y+b-A+4D$, whereas the last input below $Y$ gives $x_I\le Y+D+A-1$. Since $A\le3b/2$, this is impossible. Hence the hits have positive leads. The projections and same-tag collision argument in SpeedBRecords are unchanged, yielding a unique stabilized pair for each deadline tag.

For example, on labels of length at least $b^{3/4}$, (3) allows the whole range
$$
                      (1/2+2L^{-2})b\le A\le(3/2-2L^{-2})b .
$$
Here $U=1/2+O(b^{-1/5})$ by [GroupSpeed](../comparison/GroupSpeed.md). On the interval $[1/2,1/2+L^{-2})$ the proportion of orbit points differs from its length by $O(b^{-1/5})$ by the same complete sum estimate applied to an interval indicator (bounded cyclic variation). On a run of $\lfloor b/2\rfloor$ phases the count differs from that proportion times the length of the run by $O(b^{1/2+1/20})$, by [RotationMargins, Section 2](../comparison/RotationMargins.md), again with an interval indicator. This gives the required sixteen occurrences.

## 2. Entering the speed-$b$ comparison at a positive fraction of its clock

Consider the signed depth $y$ with
$$
 y'=\begin{cases}
          F(y)+A-s(t),&0\le y<P,\\
          y+H+A-s(t+1)-s(-1-y),&-P\le y<0 .
       \end{cases} \tag{4}
$$
The clock advances by one. The second rule is the signed lower rule of [BoostedShift](../comparison/BoostedShift.md), (3), at order $h$, with the additional nonnegative multiple $1+s(t)-s(t+1)$ of $D$. Assume $y-t+A-1$ belongs to $\mathcal P$ and doubles. We show that, for a sufficiently small fixed $\eta_b>0$, every start
$$
                    0\le t_0\le\eta_b Q,\qquad |y(t_0)|\le\eta_b P \tag{5}
$$
gives the canonical record at $P$ by clock $Q$.

To specify the constants, take the fixed boost order $m_0$ used as $m$ in BoostedShift, Section 1, with coefficient $A$, and put $U_0=Q/b^{m_0+3}$, $V=U_0/b$. Choose $\eta_b$ below the first-hit allowance of SpeedBRecords and so small that $t_0\le V$ and $|y(t_0)|\le V/10$.

On negative inputs before $V$ the deficit $r=-1-y$ has upper rule
$$
                 r'\le F(r)+1-A-D(h-\log_b V)-s(V-1-t).
$$
By [AnyStride](../comparison/AnyStride.md) its peak up to $V$ is below $V/2$ for large $h$. Fresh crossings are $O_b(h)$. On $[V,U_0)$ while $y<0$, put $z=y+V$ if the negative run at $V$ is still present. The digit complement gives, until $z\ge V$,
$$
               z'\ge F(z)+A+D(h-\log_b V)-1-s(t-V)
$$
by subadditivity in the clock. SpeedB, part 1, gives a return by $V+V/b+1<U_0$, with no fall through $-V$. Every fresh negative input thereafter has deficit at most $D\log_b U_0+O_b(1)$ at entry. Until $U_0$ the preceding reverse estimate with $U_0$ in place of $V$ applies, and at $U_0$ a deficit of at most $D\log_b U_0+o(h)$ recovers within two further clocks.

We may therefore start the shifted barrier of BoostedShift, (4), with shift $U_0$, unless the target was already attained. The changes of shift in its Section 2 use only $A-1\ge\lceil b/2\rceil+8$ and the chosen large boost order. They give
$$
                       y(t)\ge bt-O_b(h)
$$
on the last half of $[0,Q]$ before the hit. On this portion of the argument the inputs after the first launch are positive. The upper projection of SpeedBRecords applies separately to each nonnegative portion since the original height fits the stated allowance and fresh heights are $O_b(h)$. In particular the target cannot have been reached before the last coarse cell. Now use Section 1 of [FiniteClasses](FiniteClasses.md) at the two interior clocks $(b-2)Q/b,(b-1)Q/b$. The bounded delay at the former, the fixed power shift, and the deficit estimate at the latter give a nonnegative excess by the second local clock with height $O_b(h)$. These local steps use the exact positive side of (4) since the global position is large there. The canonical table of Section 1 gives the claimed hit. This also justifies all chart bounds up to the first hit.

## 3. Returning to one ordinary map

Take $i\ge1$ in (1) and assign the position $x$ to clock $t=i-1$ with $x=(t+1)P-1-y$. Then whenever $t<Q-1$ and $-P\le y<P$ the ordinary step under $T_d$ gives exactly (4). The phase relation is
$$
                         y-t+A-1\equiv-(x+d)\pmod D . \tag{6}
$$
For $i=0$ take the first step separately. At clock zero the depth is $H+A-1-F(x)$ and (6) holds for the resulting position.

If necessary, take up to $\alpha$ further steps so the phase is stable. No target or chart edge can be reached in this fixed time, since all steps in (4) change $y$ by $O_b(h)$ and $|y|$ starts below $\epsilon_b P+O_b(h)$. Taking $\epsilon_b<\eta_b/(3b)$ ensures (5) at that time. Thus the first hit is at $Q-\tau$ with $\tau\ge1$, at the position
$$
                              (Q-\tau)P-1-w .
$$
It has used $Q+1-i-\tau$ ordinary steps, including the separate step at row zero when needed. The negative-input formula is only needed strictly before the last input $Q-1$, because the hit has positive lead. The deadline tag projects modulo $m$ to $-2^{Q+1-i}(x+d)$. Equal corrected residues in (2) therefore give equal tags, then equal hit pairs. Advancing another $\tau$ steps under the same $T_d$ proves sufficiency in (2). Necessity follows by doubling the phase. All constants can be made common by taking minima of allowances and maxima of cutoffs over a finite list. $\square$

The [integer checks](verify_linear_rows.py) test the assigned clocks, including row zero, the signs and the phase correction. The result specifies the placement of the windows and does not assert that every pair on an earlier river enters them.
