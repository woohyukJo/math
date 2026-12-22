# A movable carry for the two remaining rivers in base six

Use $s=s_6$, $F(x)=x+s(x)$ and $T_e=F+e$ for a fixed nonnegative integer $e$. Let $A=\{1,4\}$ modulo 5. Take $h$ from the unbounded sequence of [SixSigned](SixSigned.md), Section 1, at a sufficiently large index. Put
$$
 P=6^h,\qquad K=5h,\qquad D=P-K-2.
$$
This note uses the same physical rows as [SixReduction](SixReduction.md). The method of moving the carry comes from the base-four argument in [Note 02](../../all_bases/papers/BeyondTernaryRivers/BeyondTernaryRivers.tex), Section 9.

**Theorem.** For each $a=1,\ldots,5$ there are two distinct offsets $u_a,v_a$, depending on $h,a$ alone, with
$$
 0\le u_a,v_a\le 5h+o(h),\qquad
 u_a\equiv a+1,\quad v_a\equiv a-1\pmod5 .
$$
For each allowed integer
$$
 e+1\le d\le D-a+1,\qquad d\equiv-a\pmod5,\qquad
 \tau=(D-a+1-d)/5, \tag{1}
$$
if the two offsets meet under $T_d$ at a point below $6^{\tau+2}P^2$, then every permitted nonzero-label start up to a cutoff at least $P^2$ belongs to one meeting class under $T_e$. Thus if there are three classes in base six for this $e$, at all sufficiently large scales all five pairs must resist every corresponding choice (1) up to the stated bound.

## 1. Placing the sorting intervals

Let $L$ be the base-six repunit with $d-e$ ones. Set
$$
 W=L6^\tau-1,\qquad V=6W+a,\qquad J=6V.
$$
Then $s(W)=d-e-1+5\tau=D-e-a$ and $s(V)+e=D$. On the intervals of width $P^2$ with prefixes $J-1,J,J+1,J+2$ the local drifts are $P-K-c$ with $c=-2,2,1,0$. Indeed $V$ has nonzero units digit, so $s(J-1)=s(V)+4$.

For starts up to $(J-2)P^2$, first cross this boundary. The digit length bound $d-e+\tau+3+2h$ below it gives overshoot less than $P^2$ for large $h$, uniformly in (1). The whole preceding interval with prefix $J-2$ has $s(J-2)+e=D+3$, hence the overshoot into the first sorting interval is at most
$$
 D+3+10h=P+K+1.
$$
This is within the hypothesis used in SixReduction. At each prefix the shifted residue of a position agrees with its local coordinate plus its local drift, by $s(x)\equiv x\bmod5$. All the row and phase conclusions therefore apply unchanged. In particular with $X=(J+2)P^2$, the artificial starts $X,X+3$ have shifted residues $1,4$ and exhaust the two nonzero outputs in SixSigned. They need not themselves lie below the initial cutoff.

## 2. Transporting both representatives

Consider an interval of width $P^2$ and coefficient $c\le1$, with $c$ fixed. Start in row zero at $0\le y\le K+o(h)$ with shifted phase in $A$. Advancing the assigned row $q$ by one gives
$$
 y'=\begin{cases}
 F(y)-c-s(P-1-q),&y\ge0,\\
 y+s(q-1)-s(-1-y)-c,&y<0 .
 \end{cases} \tag{2}
$$
The negative case occurs only at $q\ge1$. On every nonnegative portion, the reverse estimate of Note 02 gives $y\le K+o(h)$ since a return from below has $y\le K+|c|$. Each negative portion starts with $w=-1-y\le K+1$ and follows $w'=F(w)+c-s(q-1)$. Its phase is in $\{2,3\}$ by SixReduction, so [SixForward](SixForward.md), Section 2, bounds $w$ by a fixed polynomial in $h$. These bounds, used up to a hypothetical first violation, exclude skips and repetitions. They also put every input within the chosen interval.

Choose a polynomial number of final rows exceeding the bound on $w$ by a factor of $h$. There $s(q-1)\ge K-O(\log h)$ by complementation, whereas $s(w)=O(\log h)$. An old negative portion ends before the last step and each new negative entry has magnitude $O(\log h)$, so returns in one step. On the last step $F(y)-c$ can be negative only at $c=1,y=0$. This input at $q=P-1$ has shifted residue $q+y+1-c\equiv0$, excluded here. Thus the output after exactly $P$ steps again lies in $[0,K+o(h)]$, with unchanged phase since $4\mid P$.

Starting at $X$ and $X+3$, use the intervals with prefixes $6(V+j)+r$ in increasing order, for $0\le j\le 5-a$ and $0\le r\le5$, beginning at $r=2$ for $j=0$. Their coefficients are $2-j-r\le1$, independently of $d$ and $e$. The last coefficient is $a-8$. Hence after exactly $(6(6-a)-2)P$ steps the two positions are
$$
 Y+u_a,\qquad Y+v_a,\qquad
 Y=36(W+1)P^2=L6^{\tau+2}P^2 .
$$
The offsets are independent of $d,e$ and satisfy the size bounds. As $s(Y)+e=d$, the asserted residues follow. Throughout the suffix of width $6^{\tau+2}P^2$ at $Y$ the true map is $Y+T_d$ on the local coordinate. Since the local paths increase, a meeting below that width proves the assertion. $\square$

## 3. A test with two extra steps

Write $x=\min(u_a,v_a)$ and $y=\max(u_a,v_a)$. If there is an integer $z\ge0$ with
$$
 2z+s(z)=y+F(x),\qquad e+1\le z-F(x)\le D-a+1, \tag{3}
$$
then (1) holds for $d=z-F(x)$. Indeed $3z\equiv y+2x\bmod5$ gives $3d\equiv x+y\equiv2a\bmod5$, hence $d\equiv-a$. The two steps are $T_d(x)=z$ and $T_d(z)=y$. The size bound is automatic.

This test allows a difference of two steps, as required by the order of doubling modulo 5. It is sufficient. Its failure alone says nothing about later intersections. The [nested reduction](SixTail.md) places the same test in successively shorter suffixes.
