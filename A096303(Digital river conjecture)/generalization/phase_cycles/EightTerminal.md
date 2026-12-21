# Joining three phases at a single carry in base eight

Put $s=s_8$, $F(x)=x+s(x)$ and $T_e(x)=F(x)+e$ for a fixed nonnegative integer $e$. The two nonzero doubling cycles modulo 7 are
$$
 A_1=\{1,2,4\},\qquad A_2=\{3,6,5\}=-A_1.
$$
The shifted residue is $x+e\bmod7$. We use a different placement for each cycle. This is permissible for proving sufficiency within a given cycle.

**Local theorem.** Fix $a\in\{1,2\}$ and $e$. At arbitrarily large locations there are intervals of 250 consecutive integers on which *all* starts of label $-A_a$ visit a single point. The three phases have explicitly prescribed visit times. More generally, the same point works for any collection of incoming paths having the three first passage signatures specified below.

The positions of the intervals are part of the assertion. We have not shown that every earlier path reaches one of the required signatures. In particular this theorem does not establish $R_8(e)=3$.

## 1. The three signatures and the terminal rule

Use $H=7h$, $P=8^h$, $B=P^2$, $D=P-H-a$. On a block of width $B$ with drift $D$, write the local position as $(i+1)P-1-v$. While $0\le v<P$ the comparison is
$$
 v'=F(v)+a-s(i),\qquad
 v-i+a-1\equiv-(Z+D)\pmod7,\quad Z=(i+1)P-1-v.
$$
Here $i$ increases by one. The comparison residue doubles on an update. A signature $(t,w)$ means a first passage of $P$ at output clock $P-t$ with value $P+w$. At this update the position becomes $(P-t)P-1-w$. Keep this assigned row, with signed offset $-1-w$. The next update gives offset
$$
 y=H-a-1-F(w)-s(t)
$$
at row $P-t+1$, since $s(P-t-1)=H-s(t)$. On the remaining $t-1$ steps, if $u$ steps are still to be taken, a positive offset obeys
$$
 y'=F(y)-a-s(u-1). \tag{1}
$$
All the offsets used in (1) will lie between 0 and $P$. At the boundary $B$ we use a new drift $d'$.

Here are the required signatures. The column $p$ gives the phase in the example of Section 4. The last column is the number of steps *after* arriving at $B$.

| $a$ | $p$ | $t$ | $w$ | $k$ |
|---:|---:|---:|---:|---:|
|1|4|39|5|8|
|1|2|44|7|3|
|1|1|47|3|1|
|2|5|378|5|26|
|2|3|405|12|7|
|2|6|416|2|0|

## 2. Why two digit sums help

In the first triple the differences of remaining times are 5 and 3. In the second they are 27 and 11. Within either triple these differences are coprime. If the three offsets moved on a single scale at the same leading speed, a larger common integer multiple of that speed after the carry could not divide both gaps. The construction uses two different speeds, with a drop at a power boundary *inside* the suffix.

Take $l\ge5$, $W=7\cdot8^l$ and choose parameters from the following table.

| $a$ | $A$ | $L$ | $j$ | $d$ | $S$ | $v_0$ | $b$ | $d_0$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|1|7|2|47|1|$-1$|3|148|$-6$|
|2|5|3|409|2|10|4|284|$-7$|

Put
$$
 n=l+(A-L)8^l+v_0,\quad s(C)=LW+S,\quad 8\nmid C,\quad X=C8^n,
 \qquad H=X-A(j-1)W+b,\quad d'=dW+d_0. \tag{2}
$$
For definiteness use the least positive $C$ of the indicated digit sum. It has a nonzero units digit. Since $S+b\equiv0\bmod7$, $h=H/7$ is an integer. Also $d'\equiv2-a\equiv D+1\bmod7$.

Write the offset as $y=X+xW+z$ with $0\le z<8^l$. For the bounded integers $x$ used below,
$$
 s(y)=
 \begin{cases}
 AW+S-1+7v_0-s(-7x-1)+s(z),&x<0,\\
 LW+S+s(7x)+s(z),&x\ge0 .
 \end{cases} \tag{3}
$$
For the negative case, the prefix drops to $C-1$ and the next $n-l$ places represent $8^{n-l}+7x$. Their sum is $7(n-l)-s(-7x-1)$. This proves (3) on both sides. All calculations below have $|x|\le2100$, so the separated fields fit.

Thus each ordinary update adds $A$ or $L$ to $x$ according to its sign. After the boundary it adds $A+d$ or $L+d$. The remaining coordinate is independent of $l$. In fact $x$ starts at $-A(j-1)$ and reaches zero after $j-1$ ordinary updates if that many are made. For $a=1$ the three values before the drift change are $-56,-21,0$. The speeds after it are 8 below zero and 3 from zero onwards. They all reach 3 in $8,3,1$ steps. For $a=2$ the values are $-155,-20,21$ and the new speeds are 7 and 5. The first value reaches $-1$ after 22 steps, then 6, then 21 after three more. The second reaches 1 after three steps and 21 after four more. This explains the chosen different step counts.

## 3. The remaining digits

Use the initial value $z=b-a-1-F(w)-s(t)$. At each step add to $z$ the part of (3) after $AW$ or $LW$, together with $-a-s(u-1)$ before the drift change or $d_0$ afterwards. Both updates of $x,z$ use the old sign of $x$. The following are the exact short calculations. The range includes the initial residual and all updates through arrival at the boundary.

| $a$ | $t$ | Range of $z$ | $(x,z)$ at arrival | $(x,z)$ after $k$ more steps |
|---:|---:|---|---|---|
|1|39|125 to 551|$(-56,551)$|$(3,622)$|
|1|44|123 to 580|$(-21,580)$|$(3,622)$|
|1|47|125 to 619|$(0,619)$|$(3,622)$|
|2|378|257 to 9413|$(-155,9413)$|$(21,10298)$|
|2|405|251 to 10065|$(-20,10065)$|$(21,10298)$|
|2|416|267 to 10298|$(21,10298)$|$(21,10298)$|

The extra steps keep $z$ between 0 and 10298. In particular there is no carry out of this field. These calculations prove that the three supplied signatures always suffice. The positions stay positive and much smaller than $P$ as offsets, since they differ from $H$ by $O(W)$ and $W=o(H)$.

## 4. A complete local realization

For large $l$ choose $N$ with nonzero units digit and $s(N)=d'-e$. Put
$$
 \tau=(D+1-d')/7,\qquad M=N8^\tau-1 .
$$
Then $s(M)+e=D$ and $s(M+1)+e=d'$. On the consecutive blocks beginning at $MB,(M+1)B$ the true map on local positions is therefore $T_D,T_{d'}$ respectively.

Take $U=8^5$, $I=P-U$. Use the interval of consecutive starts
$$
 Z_q=MB+(I+1)P-1-I-q,\qquad 0\le q<250 .
$$
Here $Z_q+e\equiv-(q+a-1)\bmod7$. Begin the comparison at clock $I$ with $v=I+q$. Until crossing $P$, the low coordinate $z=v-I$ evolves at local clock $u$ by $z'=F(z)+a-s(u)$, since $I$ is a multiple of $U$ and $z,u<U$. This finite word gives the table in Section 1 for $p=q+a-1\bmod7$. For $a=1$ the three rows have 36 inputs each. For $a=2$ their counts in table order are 35, 36, 36. No negative output occurs before the crossing. In all cases the update giving the signature takes place after $U-t$ steps. There are $t$ further steps through arrival, so the common point is reached after $U+k$ steps.

The common point is $(M+1)B+X+3W+622$ for $a=1$ and $(M+1)B+X+21W+10298$ for $a=2$. This proves the local theorem with finite calculations. Run the [verifier](verify_eight_terminal.py) with `--direct` for the word, all six residual paths and an independent check of the terminal formulas using full octal integers at $l=5$.

## 5. What remains for the global problem

For each label separately it suffices to bring all earlier starts on unbounded initial ranges into the three indicated signatures, at the prescribed scale and with the prefix in Section 4. Two tasks remain. One must propagate the finite passage data to a comparison starting near the beginning of a large block. One must also control the actual entrances generated by the preceding blocks. The calculation from $I=P-U$ proves neither of these statements. In particular the modulus of the shifted start identifies which construction to use but does not place an orbit in the interval of Section 4.
