# From finite local tests to a uniform bound on meeting classes

Let $b\ge4$, $D=b-1$, $m$ the odd part of $D$ and $s=s_b$. We consider
$$
 T_e(x)=F(x)+e,\qquad F(x)=x+s(x),\qquad e\ge0,\quad x\ge0,\quad x+e>0 .
$$
Let $\mathcal R$ be one nonzero doubling cycle modulo $m$. Write $N_e(\mathcal R)$ for the number of meeting classes represented by the starts $x+e\bmod m\in\mathcal R$. Meeting allows independent iteration counts.

**Local hypotheses.** Use clock step $q=1$, a fixed integer $a$ as the coefficient $c$ in [FiniteExit](FiniteExit.md) and [FiniteBounds](FiniteBounds.md), and phase set $-\mathcal R$. Suppose the exit, bounded and lag tests there succeed. Equivalently for the proof below, one may supply their required conclusions directly. In the lag estimate one may use any stronger input restriction which the exit lemma forces on a surviving interior segment. We use the signed word of [FiniteSigned](FiniteSigned.md) at $C=1-a$.

**Theorem.** At any sufficiently large integer $k$ define
$$
 R_*=\sum_{\chi\in\mathcal R}|\mathcal O_0(Dk-1,\chi)|.
$$
Under the local hypotheses, $N_e(\mathcal R)\le R_*$ for every fixed nonnegative integer $e$. The same bound works for all $e$. The onset of a useful initial range can depend on $e$.

In particular the number of classes on this cycle is finite. If $R_*=|\mathcal R|$, at each of an unbounded sequence of scales we can take artificial starts at offsets between 0 and $m-1$, one for each residue in the cycle. Their orbits cover all classes on an initial range tending to infinity. The [pairing criterion](FinitePairs.md) can reduce this count further.

## 1. Local rows

For a large exponent $h$ let $P=b^h$, $Q=P/b$, $K=Dh$, $d=P-K-a-1$. First work with $T_d$ on intervals of width $P^2$ with consecutive prefixes $J=b-1,b,b+1$. The effective coefficient $c=a+1-s(J)$ takes the values
$$
 a+1-D,\quad a,\quad a-1 .
$$
For $Z=JP^2+jP+y$, advance $j$ by one with tentative coordinate
$$
 y'=\begin{cases}
 F(y)+s(j)-K-c,&y\ge0,\\
 y+s(j-1)-s(-1-y)-c,&y<0.
 \end{cases} \tag{1}
$$
Here $0\le y<P$ uses $0\le j<P$ and $-P\le y<0$ uses $1\le j\le P$. The shifted residue of the actual position is $Z+d\equiv j+y+1-c\bmod m$. Thus a unit advance preserves $\chi=2^{-j}(Z+d)$. Repetition or skipping a row, and resetting the row index at a new interval, all keep the phase in $\mathcal R$.

For $y\ge0$ write $v=P-1-y$, $i=j$. For $y<0$ write $v=-1-y$, $i=j-1$. The two chart rules are the same:
$$
 v'=F(v)+c-s(i).
$$
Their phases $2^{-i}(v-i+c-1)$ are respectively $-\chi$ and $-2\chi$, both in $-\mathcal R$. If the first chart goes negative there is a row skip, leaving a nonnegative coordinate $O(h)$. If the second reaches $P$ there is a repeat, leaving a new negative chart value $v'-P=O(h)$. This follows by subtracting or adding $P$ from the tentative coordinate in (1).

Call a quantity small if bounded by a fixed polynomial in $h$. On a positive portion starting at $y\le K+o(h)$, the decreasing rule $F(y)-c-s(P-1-j)$ keeps $y\le K+o(h)$ by the reverse estimate of FiniteExit. Every return from below and every skipped-row start is at most $K+O(1)$. There is no skip on such a positive portion. Every fresh negative entry from above has $v\le K+O(1)$. For the negative portions we use the bounded or late-entry estimates of FiniteBounds as applicable. In particular, from any of the stated small floors the sufficient late time is polynomial in $h$.

## 2. The first interval

Consider starts in $[0,(b-1)P^2]$ on the selected label. Their first overshoot into this interval is at most $P+K+O(1)$ by the digit bound below $(b-1)P^2$. Row one therefore starts at a small nonnegative coordinate, or the path begins in row zero. The negative portions stay small since $a+1-D\le a-1$. After an exit from the original positive chart the small bounds apply.

Suppose the original chart from row zero stays in $[0,P)$ through row $P$. The excess $v-(D-1)Q$ on its nonnegative portions has coefficient $a$ with the original phase. Here $0\le v-(D-1)Q<2Q$. Through the first $Q$ clocks an aligned checkpoint at a positive multiple of the test length would force upper exit through $2Q$ by FiniteExit, contradicting confinement. If the initial excess is nonnegative, the only other possibility is the short lower exit in the test. Discard that initial segment in this case. All new entries have size at most $D(h-1)+|a|+3$ by the digit bound at $(D-1)Q-1$ and the original coefficient $a+1-D$. The lag estimate at $Q$ gives
$$
 v_Q\le (D-1)Q+Q/2 .
$$
Here the crossing ceiling can be taken as $D(h-1)+a-2$, using $s((D-1)Q-1)=D(h-1)+D-2$. This also belongs to the floor of the lag test.

For $i=lQ+t$, $1\le l\le D$, the excess over $DQ$ has coefficient $a+1-l$. The gap $Q/2$ delays the first crossing on $l=1$ beyond the sufficient late threshold, since every increment before crossing is $O(h)$. The remaining coefficients are at most $a-1$. Thus $v_P\le DQ+\text{a small bound}$ and $y_P\ge Q/2$ for large $h$.

For a negative input in row $P$ use the old interval once more. This gives either row zero of the next interval with $y\ge P-1-\text{a small bound}$ or row one there with $0\le y\le K+O(1)$. A skip over the last row also gives a small row-one input. Consequently the middle interval receives row-zero inputs at $0\le y\le K+o(h)$ or $Q/2\le y<P$, and row-one inputs at $0\le y\le K+O(1)$.

## 3. The active coefficient

For a start in row zero, the positive chart exits by FiniteExit. If the entry coordinate $y$ is at least $Q/2$, an upper exit is late, again by the step size. A late negative chart then stays small. A short lower exit skips one row, giving a bounded nonnegative coordinate in some row $j\le I$.

For the small nonnegative starts in rows zero and one, a first output still nonnegative is $o(h)$ by (1). Thus the negative chart is entered at index 0, 1 or 2, and an entry at 2 has value $K-o(h)$. A bounded start after a short exit gives immediate negative entry in its own row index, at height $K+O(1)$. Apply the exit theorem. If there is a short negative output in the negative chart, at some clock $i\le I-1$, this gives a bounded nonnegative coordinate in row $i+1$. The next step enters the negative chart at index $i+1\le I$ with height $K+O(1)$, so the large-entry condition forces upper exit. In particular the short-exit alternative does not recur.

An upper exit of the negative chart repeats the row. This is necessarily late since $P$ had to be reached from a value at most $K+O(1)$ in increments of $O(h)$. Every subsequent negative entry is late and remains small. Thus at the last interval the paths have small signed coordinates in assigned row zero with positive coordinates at most $K+o(h)$. This includes negative coordinates still using the old interval on their first update. A repeat on the last input row causes no problem since the same assigned row is then used with the new small negative coordinate.

## 4. The signed word and the count

In the last interval the first update preserves the small bounds, with a negative input using (1) at the previous coefficient $a$ and row $P$. Thereafter $c=a-1$, so no further repeats or skips occur. At $t=P-j$ the rule is precisely (1) of FiniteSigned with
$$
 C=1-a,\qquad \epsilon=1,\qquad K=Dh .
$$
Indeed $s(j-1)=Dh-s(t)$ on the negative side. The signed phase is $2^P\chi$, still in $\mathcal R$, and the inputs at the signed window have polynomial size.

Choose any sufficiently large $k$ in the theorem, and let $h$ run through $b^k,b^{b^k},\ldots$. The count inequality of FiniteSigned with perturbations $-1,0$ gives $r_1(Dh)\le R_*$. Thus all inputs on the local range of Section 2 reach at most $R_*$ positions. If $R_*=|\mathcal R|$, take the artificial starts
$$
 (b+1)P^2+j_r,\qquad j_r=(r+a-2)\bmod m,\qquad r\in\mathcal R,
$$
using least nonnegative representatives. They have shifted residues $r$ in row zero, so they exhaust the outputs since their final phases are distinct.

Finally take the repunit $V$ with $d-e$ digits 1, for $d>e$. For $N=V b^{2h+2}$ the overshoot from any start up to $N$ is at most $D(d-e+2h+2)+e<(b-1)P^2$. On the suffix at $N$ the actual map is $N+T_d$, with the same label on the local coordinate, and all intervals fit since $(b+2)P^2+P<b^{2h+2}$. If $R_*+1$ distinct classes existed on this cycle, their finitely many representatives would belong to one of the unbounded initial ranges. This contradicts the bound on the number of positions, proving the theorem. $\square$

The hypotheses depend only on the base, the phase set and finite comparison data. A successful verification is a sufficient certificate for a uniform upper bound. The proof gives no converse and no terminating procedure for finding the required coefficient.
