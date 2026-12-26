# Meeting intervals covering almost a full row on a prescribed label

Put $D=b-1=2^\alpha m$, with $m$ odd, $s=s_b$, $F(x)=x+s(x)$ and $T_e=F+e$ at fixed nonnegative integral $e$. The phase of $x$ is $x+e\bmod m$ and the label is its doubling cycle. For each label $\mathcal R$ let $\lambda(\mathcal R)$ be the number $\Lambda$ of [RotationIteration](../comparison/RotationIteration.md) evaluated on the distribution of the **negatives** of its stable lifts modulo $D$, divided by $D$. There is one stable lift above each phase, the one divisible by $2^\alpha$.

We enlarge the intervals of [LinearWindows](LinearWindows.md). The main step uses the gap between the two **integer** costs supplied by [AllDepthThreshold](../comparison/AllDepthThreshold.md), not the location of their common limiting value. The same intervals are available to previously specified rivers at any sufficiently large scale. Section 6 states the alternative if such a river misses the intervals.

## 1. Width and time

Fix $0<\varepsilon<1/8$. Take $b$ sufficiently large in terms of $\varepsilon$. For any nonempty collection $\mathcal S$ of labels put
$$
 \lambda_+=\max_{\mathcal R\in\mathcal S}\lambda(\mathcal R),\qquad
 \lambda_-=\min_{\mathcal R\in\mathcal S}\lambda(\mathcal R),\qquad
 \Delta=\lambda_+-\lambda_- .
$$
We show below that $\Delta\le7/24$. Fix $0<\gamma<\sqrt{2/D}$ and take $h$ sufficiently large after fixing the base and these constants. Write
$$
 \begin{gathered}
 P=b^h,\qquad u=\lfloor\gamma\sqrt h\rfloor,\qquad
 N=b^{h+u},\quad I=N/b,\quad Q=NP,\\
 W_+=\lfloor (1-\Delta-\varepsilon)P\rfloor,\qquad
 W_-=b^{h-\lceil C_b\sqrt{h\log(2+h)}\rceil},
 \end{gathered}
$$
with $C_b$ sufficiently large. Use all starts of labels in $\mathcal S$ with the following form for a common origin $Y$:
$$
 X=Y+iP+y,\qquad
 0\le i\le I,\qquad -W_-\le y\le W_+,\qquad y\ge0\ \text{if }i=0. \tag{1}
$$

**Theorem.** There are $Y>0$ and $n\le P$ such that for every two of these starts
$$
 T_e^{N-i+n}(X)=T_e^{N-i'+n}(X')
 \quad\Longleftrightarrow\quad
 2^{-i}(X+e)\equiv 2^{-i'}(X'+e)\pmod m . \tag{2}
$$
The negative exponents act by the inverse of doubling modulo $m$. Every start has its first visit at or above $Y+Q$ at exactly the assigned clock $N$, meaning after $N-i$ steps. There is one common placement for the entire assertion.

Thus on one prescribed label we may use the initial fraction $1-\varepsilon$ of **each** row. Even for all labels at once we may use $17/24-\varepsilon$. On a label of period $l$ there are at most $l$ target points in (2). A failure of the congruence excludes agreement at the specified lag only. It does not rule out a later meeting with another lag.

## 2. A bound independent of the cycle

For any doubling-invariant distribution on the circle, the first two endpoints of [RotationIteration, Sections 2–3](../comparison/RotationIteration.md) give
$$
 -g=q_1-1\le\Lambda\le p_1=\theta
$$
in the notation of [UnitRotation, Section 4](../comparison/UnitRotation.md). For a nonzero distribution in the sense $\mu\ne\delta_0$, set
$$
 H=\int_0^{1/2}(1-V(z))\,dz=\int_{1/2}^{1}(V(z)-1)\,dz .
$$
The half-time inequality in UnitRotation gives $\theta\le H$. Direct integration gives
$$
 H=\tfrac12\int\alpha\,d\mu-\int(\alpha-1/2)_+\,d\mu
   =\tfrac12\int\min(\alpha,1-\alpha)\,d\mu .
$$
If $r(\alpha)=\min(\alpha,1-\alpha)$ then $r(\{2\alpha\})\le1-2r(\alpha)$. Invariance yields $H\le1/6$. Also
$$
 g=\tfrac12-\int_{1/2}^{1+\theta}\frac{dz}{V(z)}
  \le\int_{1/2}^1\frac{V(z)-1}{V(z)}\,dz
  \le \frac{H}{1+2H}\le\frac18 ,
$$
using concavity of $x/(1+x)$ for $x\ge0$. At $\mu=\delta_0$ the threshold is zero. This proves $-1/8\le\Lambda\le1/6$ and the claimed bound on $\Delta$.

## 3. The two signed bounds

Set
$$
 \eta=\varepsilon/8,\qquad \delta=\lceil b(\lambda_++2\eta)\rceil,\qquad
 J=\lceil b(\Delta+5\eta)\rceil,\qquad d=P-Dh-1+\delta .
$$
For every selected label and all sufficiently large bases we have
$$
 \delta-1\ge b(\lambda(\mathcal R)+\eta),\qquad
 \delta-J+2\le b(\lambda(\mathcal R)-\eta). \tag{3}
$$
Both costs lie in the range of AllDepthThreshold. Also $1\le J<b$ and
$$
 M=(b-J)b^{h-1}\ge W_++2\eta P
$$
eventually. Define the local trajectory at drift $d$ with signed position $iP+y$ and increase the assigned row $i$ by one per step. For $0\le y<P$ and for $-P\le y<0$ respectively, up to a first failure of these ranges, use
$$
 \begin{aligned}
 y'&=F(y)+s(i)-Dh-1+\delta
     =F(y)+Du+\delta-1-s(N-1-i),\\
 w'&=F(w)+1-\delta-s(i-1),\qquad w=-1-y,\quad w'=-1-y'.
 \end{aligned} \tag{4}
$$
A negative input requires $i\ge1$. Every switch has new magnitude $O_b(h)$ for $i<N$. We give bounds on both sides before forcing a switch.

**Positive portions.** Choose $D\gamma^2/2<\xi<1$. For a portion starting at height $O_b(h)$ the peak is at most $P^\xi$ for all sufficiently large $h$. Indeed by [AnyStride, (9)](../comparison/AnyStride.md) the logarithm to base $b$ of the peak is at most
$$
 (Du+\delta-1)^2/(2D)+O_b(\sqrt h\log(2+h))=(D\gamma^2/2+o(1))h .
$$
For the first positive portion from $y\le W_+$ take the pivot $V=M-b^{h-1}$, which exceeds $W_+$ by a fixed fraction of $P$ for large $b$. Its digit sum is at most $D$. A crossing above it has excess $O_b(h)$, and any continuing excess satisfies the same upper rule with $s(V)$ added to the coefficient by subadditivity. Hence even this portion stays below $V+P^\xi<M-b^{h-1}/2$. In particular no positive portion can skip a row.

**Negative portions.** The shifted comparison phase at clock $i-1$ is
$$
 w-(i-1)-\delta\equiv-(iP+y+d)\pmod D .
$$
After $\alpha$ ordinary steps this is on the stable negative cycle. Any fresh negative portion from $O_b(h)$ then stays at depth $O_b(h^3)$ by the upper cost in (3) and the arbitrary-floor conclusion of AllDepthThreshold. More precisely use cost $\delta$ and the least allowed floor exponent with $b^r$ above the entry bound.

For an initial depth at most $W_-$, use the pivot $L=bW_-$. Once stable, any excess $z=w-L\ge0$ has upper cost $\delta-1$ by subadditivity, since $s(L)=1$, with the correct phase. A fresh excess is $O_b(h)$ and its peak is $O_b(h^3)$. Thus the initial portion stays below $2L$. In these assertions the first $\alpha$ steps before stabilization cost at most $O_b(h)$ in the signed coordinate over that fixed number of steps, by (4). This also covers switches before stabilization. The upper bounds prove validity of both charts by first crossing.

## 4. Forcing a switch and an exact first crossing

If a switch has occurred, every subsequent portion has the small-entry bounds of Section 3. We first force a switch for a path staying on its initial side.

**Starting on the right.** Wait until assigned row $2I$ if the positive portion persists. This row is available after stabilization for every starting index in (1). The pivot estimate gives $y<M-b^{h-1}/2$ there. Use $v=M-1-y$ and $i=2I+j$ with $0\le j<M$. The digits in $M-1$ give exact complementation in $[0,M)$, since its leading digit is $D-J$ and every lower digit is $D$. Thus
$$
 s(y)=Dh-J-s(v),\qquad s(2I+j)=2+s(j)
$$
and the positive rule gives
$$
 v'=F(v)+1-(\delta-J+2)-s(j). \tag{5}
$$
In addition $v-j-(\delta-J+2)\equiv-(iP+y+d)\bmod D$. Its initial value is large enough for nonnegative starting count since $v\ge b^{h-1}/2-1$. The second cost in (3) forces a hit of $M$ by clock $M$ by AllDepthThreshold. The pivot bound rules out an earlier negative $v$. A hit of $M$ is precisely a switch to $y<0$. We have $2I+M<N-h^4$.

**Starting on the left.** Use [SquareRootReturn, Section 4](../comparison/SquareRootReturn.md) at stride one for the increasing comparison in (4) with the bound $2L$. Put
$$
 p=\log_b L+1,\qquad T=N-N/b^2 .
$$
For sufficiently large $C_b$ in the definition of $W_-$ the required exponents $n_p,N_p$ satisfy $n_p,N_p\le h-3$ by that note. We have $b^{N_p}\mid T$. The clock interval $[T-b^{n_p},T)$ lies after all allowed starting rows and ends before $N-h^4-1$. A continuing negative portion would have nonnegative depth below $2L\le b^p$ through the final output. The cited return estimate excludes it, forcing a switch.

**Last rows.** Any negative input in the last $h^4$ steps now has depth $O_b(h^3)$. In (4) its clock satisfies $s(i-1)=D(h+u)-s(N-i)$, so the depth decreases by at least $Dh/2$ per step while nonnegative. A positive input cannot switch back in these last steps because $Du+\delta-1$ exceeds every $s(N-1-i)=O_b(\log h)$ there. Thus at row $N$ every signed offset lies in $[0,P^\xi]$. All earlier rows have offset strictly below $P$, so this is the first exit at $Q$.

## 5. One physical placement

Choose $d_*\in[P/3,P/2]$ congruent to $d+1\bmod D$ by [SingleDrift](SingleDrift.md), for example at scale $\lceil P/3\rceil$. With origin zero it merges all equal phases in $[0,P^\xi]$ at a common time $n\le P$ and only equal phases, since the supplied width is $P^{1-o(1)}$.

Put $\tau=(d+1-d_*)/D$ and $k=2h+u$. Use a positive prefix $V$ ending in a nonzero digit, with $s(V)=d_*-e$, and put
$$
 Y=(V b^\tau-1)b^k,\qquad Z=Y+Q.
$$
Here $Q=b^k$, $\tau\gg_b P$ and $s(Y)+e=d$, $s(Z)+e=d_*$. Inside their respective blocks of widths $Q$ and $Q b^\tau$, the ordinary map at external drift $e$ has exactly these two local drifts. All the terminal steps fit by the bound $P^\xi+P(d_*+Dk)<Q$ for large $h$. The physical shifted residue doubles at each step. Therefore the coincidence at the indicated final visits is equivalent to (2). $\square$

The construction can also be placed just beyond a prescribed large cutoff $M_0$. Put
$$
 H=\lfloor\log_b M_0\rfloor,\quad
 P=b^h\le DH/8<bP,\quad K=\lfloor(1-1/(64b))H\rfloor .
$$
Let $A=U b^K$ be the first multiple above $M_0$, with $E=e+s(U)<P/4$ eventually. Use $d_*-E$ for the weight of $V$, filling digits from the right, and add $A$ to both origins above. Everything fits since
$$
 k+\tau+(d_*-E)/D+2\le H/8+o(H)<K.
$$
Both the entrance and the terminal visits lie in $(M_0,M_0+M_0^{1-1/(128b)})$. The first preceding block has local drift $d-1$, since the prefix ending in $V b^\tau-1$ has nonzero last digit. Steps from earlier positions are $O_b(H)$ by digit length, so they cannot skip this preceding block. Every earlier orbit enters at an offset below $d+Dk=P+O_b(h)$.

## 6. The alternative for an older orbit

In this last placement take **any** start at most $M_0$ of one of the selected labels. Either it reaches one of the target points of its label from (2), or it has $I$ consecutive actual visits
$$
 X_i=Y+(i+1)P-1-v_i,\qquad
 W_-\le v_i<P-W_+\qquad(0\le i<I). \tag{6}
$$
They obey the uninterrupted equation
$$
 v_{i+1}=F(v_i)+1-\delta-s(i)\qquad(0\le i<I-1).
$$
In particular the orbit stays in the last fraction $\Delta+\varepsilon+O(1/P)$ of every one of these rows, and avoids even the very end by the stated lower bound.

Indeed an offset in (1) at any visit gives the first alternative. The first entrance is below $P+O_b(h)$ so it must be in row zero if it misses (1). In row $i$ the right interval at $i$ and the left interval at $i+1$ leave just the gap in (6). On this gap a step changes the offset by $O_b(h)$ after subtracting $P$. Since $W_-\gg_b h$ there is no skip, and since $W_+$ is a positive fraction of $P$ there is no repetition. This proves the assertion inductively. No changes to the original orbit have been made.

Consequently if $r$ disjoint earlier orbits on a label of period $l$ are specified, at least $r-l$ of them must have (6) in this same placement whenever $r>l$. The assertion does not exclude an orbit staying in that gap. Even if the gap could be excluded, one would still need to identify the different corrected phases.

The [integer checks](verify_broad_rows.py) verify the translated comparison, the phase sign and the uniform area bound on finite cycles. They do not assume that small numerical bases meet the asymptotic hypotheses.
