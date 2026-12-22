# A movable carry in place of a signed starting case

Fix $b\ge6$, $D=b-1=2^\alpha m$ with $m$ odd and $s=s_b$. Put $F(x)=x+s(x)$, $T_e(x)=F(x)+e$, where $e\ge0$ is fixed. We use $x\ge0$, $x+e>0$, and allow independent iteration counts at meetings.

This result concerns the **number** of meeting classes on one nonzero doubling cycle $\mathcal R$ modulo $m$. It uses two descents at unbounded heights, followed by a choice of local drift that works for all remaining offsets at once. No signed computation at a fixed starting exponent is required.

## 1. Two sets of sufficient hypotheses

Fix a proper divisor $q$ of $b$, put $\rho(i)=s(qi)$ and $L_n=b^n/q$. Take an integer $c$ and one of the following cases.

* **One coefficient** ($\delta=0$). Take $A=\mathcal R$ and use the estimates of [TerminalOffsets](TerminalOffsets.md), Section 1, at $c$ for $\mathcal P=-A$.
* **Alternating coefficients** ($\delta=1$). Write $\mathcal R=A\sqcup B$, $2A=B$ and $2B=A$, where $A$ is preserved by $2^{L_n}$ for all large $n$. Use the estimates at $c$ for $-A$, and the early exit and bounds at $c+1$ for $-B$. No lag estimate on $-B$ is required.

The estimates concern the increasing comparison $v'=F(v)+a-\rho(i)$ at the relevant coefficient $a$. We use the upper exit at index zero for all its nonnegative inputs. At index 1 the short lower-exit alternative in TerminalOffsets is allowed. We assume
$$
 c+\delta\le3D-2q+1.
$$
This mild size condition ensures the final sign in the localization lemma. The concrete applications use $0\le c\le2$.

**Theorem.** Under either set of hypotheses, the permitted starts of label $\mathcal R$ lie in at most $|A|$ meeting classes under $T_e$. This conclusion holds for every fixed $e$. In particular if $|A|=1$ this is the full meeting assertion on the cycle.

## 2. The placement

Choose integers $l\to\infty$, $k=b^l$, $h=b^k$ and put
$$
 P=b^h,\quad Q=P/b,\quad B_0=qP,\quad K=Dh+q-1,\qquad
 G=B_0-K-c-\delta-1 .
$$
Let $J=\lfloor G/3\rfloor$. Choose provisionally any $d\in[J,2J)$ with $d\equiv G+1\bmod D$. For large $l$ we have $d>e$. Let $R$ be the base-$b$ repunit with $d-e$ ones and put
$$
 \tau=(G+1-d)/D,\qquad V=R b^\tau-1,\qquad S=bV+1.
$$
Then $s(V)+e=G$ and $s(V+1)+e=d$. Use the following consecutive intervals:
$$
 \begin{array}{c|c|c}
 \text{start}&\text{width}&\text{coefficient}\\\hline
 (bS-1)P^2&P^2&c+\delta+1-D\\
 (S+j)bP^2,\quad 0\le j\le D-1&bP^2&c+\delta-j .
 \end{array} \tag{1}
$$
The coefficient is defined so the local drift equals $B_0-K$ minus that coefficient. Indeed $bS-1=b^2 V+D$ and $S+j=bV+1+j$. The differing widths ensure that the preliminary interval loses just one leading digit at the transition to the longer intervals. The terminal boundary is
$$
 Y=b^2(V+1)P^2=R b^{\tau+2}P^2 .
$$
At this boundary the local drift becomes $d$. All the preceding coefficients are independent of the choice of $d$.

For starts up to $(bS-2)P^2$ first cross this cutoff. The total digit length bound $d-e+\tau+3+2h$ below it gives overshoot less than $P^2$ for large $l$. In the interval just before the first interval of (1) the prefix has effective weight $G+D-1$. Thus the overshoot into the first interval of (1) is at most
$$
 G+D-1+2Dh=B_0+K+O_{b,q,c}(1).
$$
This bound holds uniformly over all the allowed $d$.

## 3. Coordinates and phases

Within one interval of (1), let $Z$ be the actual point, $Z_0$ the left boundary and $a$ its coefficient. Write $Z=Z_0+i B_0+y$. For $0\le y<B_0$ one has $s(iB_0+y)=\rho(i)+s(y)$, since the units digit of $qi$ is at most $b-q$ and the leading digit of $y$ in units of $P$ is at most $q-1$. Also $s(B_0-1-w)=K-s(w)$ for $0\le w<B_0$. On each update tentatively advance the row $i$ by one and use
$$
 y'=\begin{cases}
 F(y)+\rho(i)-K-a,& y\ge0,\\
 y+\rho(i-1)-s(-1-y)-a,& y<0 .
 \end{cases} \tag{2}
$$
A negative input uses the preceding physical row and is allowed in the last assigned row of the old interval. The numbers of rows are $L_h$ and $L_{h+1}$ respectively.

The physical phase $\chi=2^{-i}(Z+e)\bmod m$ is preserved on a unit advance since $Z+e\equiv qi+y+1-a$. On the positive chart take $v=B_0-1-y$ at index $i$ and on the negative chart take $v=-1-y$ at index $i-1$. Each uses the comparison at coefficient $a$. The respective phases are $-\chi$ and $-2\chi$. An output below zero in the positive chart advances an extra row, leaving a nonnegative coordinate of size at most $K+O(1)$. An output $v'\ge B_0$ in the negative chart repeats the row, with new value $v'-B_0\le K+O(1)$. Each of these two changes interchanges $A,B$ in the alternating case. Restarting the row index at an interval boundary preserves these sets by the assumed rotations.

We call a nonnegative coordinate small if it is at most $K+o(h)$, and a signed coordinate small if its negative magnitude is bounded by a polynomial in $h$ and any nonnegative value has the preceding bound. From a small nonnegative start, positive portions remain small by the reverse estimate, since in a word of $L_n$ rows,
$$
 \rho(i)=Dn-q+1-\rho(L_n-1-i)
$$
and $n=h$ or $h+1$. Every new negative entry and every fresh return from below has magnitude at most $K+O(1)$. No small positive portion can skip a row. Late negative entries below mean beyond the polynomial threshold in TerminalOffsets. Reaching $B_0$ from a fresh negative entry takes more than that many steps, since the gain per step is $O(h)$.

## 4. Preparing the first active interval

The preliminary coefficient is $a_0=c+\delta+1-D\le c-1$. All negative portions are small. The initial overshoot gives row zero with an arbitrary nonnegative coordinate below $B_0$, or row one with a small nonnegative coordinate. Any exit from the original positive chart leaves small signed coordinates. A negative input on the last assigned row of the preliminary interval uses one more old step. The new interval then receives either row one with a small nonnegative coordinate or row zero with coordinate $B_0-1$ minus a polynomially bounded quantity. A skip on the last step also gives a small row-one input.

It suffices to treat a surviving original positive chart with physical phase in $A$. Let
$$
 U=B_0-(q+1+\delta)Q,\qquad E=(q+1+\delta)Q .
$$
The integer $q+1+\delta$ is at most $D$ since $q\le b/2$ and $b\ge6$. In particular $s(U)=D-1-\delta$ and $s(U+Q)=D-\delta$. The nonnegative excess $v-U$ satisfies an **upper inequality** at coefficient $c$ by subadditivity. For the early exit argument one needs equality. In fact, for $0\le z<E$,
$$
 s(U+z)=s(U)+s(z).
$$
To see this, the units digit of $U/Q$ is $b-(q+1+\delta)$, and $\lfloor z/Q\rfloor\le q+\delta$, so there is no carry. The phase is still $-\chi$.

A checkpoint at any input before clock $Q$ would force exit through $E$ by clock $E\le P$, contradicting survival of the chart. In particular the excess cannot be present initially. Each crossing from below enters at most at $D(h-1)+c-2$. Indeed $s(U-1)=s(U)-1+D(h-1)$ and $F(U-1)$ is the maximum below $U$. The last assertion follows by taking the final block of length $Q$ with its fixed prefix, since all earlier blocks are separated at the top by at least $Q$ and digit sums are $O(h)$. The lag estimate gives $v\le U+(1-\eta)Q$ at clock $Q$ if the excess is present.

On $qi=jQ+r$, $1\le j\le D$, the excess over $U+Q$ has coefficient $c+1-j$ and a phase in $-A$. The gap $\eta Q$ delays the first crossing on $j=1$ beyond the polynomial threshold, as each gain is $O(h)$. On the remaining blocks the coefficient is at most $c-1$. Apply the bounds successively, using the polynomial end bound as the next initial ceiling. Thus $v\le U+Q+\operatorname{poly}(h)$ at clock $P$. This gives $y\ge Q/2$.

Consequently the first long interval receives in phase set $A$ only small nonnegative inputs or inputs $y\ge Q/2$ in row zero, and only small nonnegative inputs in row one. In the alternating case, inputs of set $B$ in row zero may be arbitrary.

## 5. The active intervals

Here is the early-entry argument used below. A small nonnegative start in row zero or one enters the negative chart at index 0, 1 or 2. Indeed a surviving first positive output is $o(h)$ so the next step is negative. If entry is at index 2 it has height $K-o(h)$. A bounded nonnegative start in a bounded row enters immediately at height $K+O(1)$. When the negative chart is at its exit coefficient these early entries force a repeat by the early exit theorem with target $B_0=qP$. In the short lower-exit alternative, an output at index $j\le I-1$ gives a bounded positive coordinate in row $j+1$, hence an immediate new entry at index $j+1\le I$ above $R$. This makes the upper exit compulsory. The target clock $qP$ fits in a long interval of $bP$ clock units. Any reset caused by repetition is late.

**One coefficient.** In the first long interval the positive chart at row zero has its exit coefficient $c$, so it must reach $B_0$. From $y\ge Q/2$ this is late, hence the subsequent negative portions are small. From small starts the negative chart forces a repeat as just proved, and all reset entries after it are late and small. Thus every path reaches the next long interval with a small signed coordinate.

**Alternating coefficients.** In the first long interval the coefficient is $c+1$. A positive row-zero chart in phase set $B$ must exit. In phase set $A$ an original large positive coordinate may persist to the end. If its positive chart exits through $B_0$, the negative chart is in $-B$ and enters late. An exit below zero instead skips a row with a small nonnegative coordinate and physical phase in $B$. A small start in phase set $A$ forces a negative-chart repeat and enters phase set $B$.

While the physical phase belongs to $B$ the negative chart may be unrestricted until it repeats. A repeat changes the phase to $A$, and all subsequent negative entries are late in $-B$ so they stay small. Thus at the end a negative input with phase in $A$ has small magnitude. At the final assigned row use the old interval until a negative-chart output $v'<B_0$ is obtained. If $v'<0$ use the next row one with a small nonnegative coordinate. Otherwise an old phase in $B$ gives row zero at $y=B_0-1-v'$ in phase set $A$. For an old phase in $A$, retain row one at $y=-1-v'$ in phase set $A$, since $v'$ is small. A nonnegative arrival in the final assigned row is small or is the surviving original case in phase set $A$.

The second long interval now has coefficient $c$. For $A$, an arbitrary row-zero positive chart reaches $B_0$ by the exit property and all subsequent negative portions are bounded since their phases are in $-B$. This also covers the small signed row-one inputs. For $B$, there are only small nonnegative starts in row zero or one. The negative chart is in $-A$ and forces a repeat, leaving phase in $A$ and all negative portions small. The paths therefore reach the next interval with small signed coordinates in phase set $A$.

## 6. The final carry

The remaining long intervals have coefficients at most $c-1$. In both cases no further repetitions or skips occur, and all the signed coordinates remain small. At an interval change a negative input in the final assigned row still uses the old formula once, sending that coordinate to a small signed input in the new row one. This is the same unit advance and preserves the indicated phase set.

On the last long interval the coefficient is $a=c+\delta+1-D$. At remaining step count $t=L_{h+1}-i$ the rule near its end is (2) of TerminalOffsets with
$$
 K=Dh+q-1,\qquad \epsilon=1,\qquad C=D-2q+2-a=2D-2q+1-c-\delta.
$$
The phase there is $2^{L_{h+1}}\chi$, in $A$, since $qL_{h+1}=bP\equiv1\bmod m$. We have $C-C_0=2D-q-1-\delta\ge0$ and $C+D\ge0$ by hypothesis. The entry size at $U(K)$ is polynomial in $h$. Thus every path reaches a point $Y+y$ with
$$
 y\in [D(h+k),D(h+k)+Dl+o(l)],\qquad y+d\bmod m\in A.
$$
The residue assertion also follows from $s(Y)+e=d$. In particular these are actual nonnegative offsets at the same boundary. The interval bound is independent of the still unspecified $d$, because the entire signed window was covered.

Choose $d$ now, using Section 5 of TerminalOffsets. For large $l$ there is an admissible $d$ for which all offsets in the interval with equal residue modulo $m$ meet at a common step count under $T_d$. This selection is made for the whole interval before following any of the original starts. Its step count is $O((\log\log J)^{1/7})$. The new suffix at $Y$ has width $b^{\tau+2}P^2$ and on it $T_e(Y+x)=Y+T_d(x)$. Even the bound $P^2$ suffices for the extra steps: below $P^2$ each increment is at most $2J+2Dh$, so the total movement is $o(P^2)$. As the possible shifted residues lie in $A$, we obtain at most $|A|$ classes on the initial range.

The cutoffs $(bS-2)P^2$ tend to infinity. If there were $|A|+1$ classes on this label, one fixed representative of each would lie in a common sufficiently large range, contradicting the count. $\square$

## 7. Representative positions in the alternating case

At the beginning $Z_*=(S+1)bP^2$ of the interval of coefficient $c$, we have $Z_*+e\equiv1-c\bmod m$. Take $X=Z_*+((c-1)\bmod m)$, with a least nonnegative offset. Then $m\mid X+e$. The starts $X+j$ for the least nonnegative representatives of $j\in\mathcal R$ are all small row-zero starts. The proof above covered the whole input interval in the signed window, so these artificial starts can be included without changing the drift chosen in Section 6.

For $j\in B$, the negative chart begins at index zero for large $h$ because the initial offset is bounded. It has phase in $-A$, and therefore repeats a row exactly once. For $2j\bmod m\in A$, the negative chart has phase in $-B$ and stays small without a repeat. Neither trajectory skips a row. Their physical phases agree after the repeat and all subsequent row counts through $Y$ are identical. The two offsets then have the same residue, and the common drift gives equal-time agreement on the suffix. Thus $X+j$ meets $X+(2j\bmod m)$ with exactly one more step on the left. The $|A|$ representatives of $A$ exhaust the possible final residues and hence cover the initial range.
