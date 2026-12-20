# Increasing decimal clocks for the six units modulo 9

Use $s=s_{10}$, $F(x)=x+s(x)$, $G(X)=\max_{0\le x\le X}F(x)$ and $\mathcal U=\{1,2,4,5,7,8\}$ modulo 9. Consider nonnegative runs
$$
 v_{i+1}\le F(v_i)+c-s(i),\qquad v_i-i+c-1\equiv 2^ip,\qquad p\in\mathcal U . \tag{1}
$$
The residue is imposed at every input and output. A negative output ends a run. A floor $H$ permits fresh starts at any clock up to value $H$. We call a run at $c=2$ strictly lagging if $v_i\le i-2$ at all its inputs.

**Bounds.**

* For $c\le1$ and floor 240 the peak is at most 1330, with return to 240 at $10^n$, $n\ge4$.
* For strictly lagging $c=2$ and floor 216 we have $v_{1000}\le234$ if present. From there the peak is at most 1330 with the same returns.
* For $c\le1$ and floor $10^r$, $r\ge3$, put $a=\max(6,r+1)$ and $L=2a+1$. The peak is below $2\cdot10^a$, with return to the floor at $10^n$, $n\ge L$. The same peak holds for $c=2$ when entries begin only at $i\ge10^L$.
* At $c=2$ with floor $9n$ and strict lag, a present endpoint satisfies $v_{10^n}\le10^n/4$ for $n\ge3$.

The feature making the short comparisons reusable is that a shift of the clock by $10^a$ rotates the phase by $7\bmod9$ for every $a\ge1$. There is just one phase needing a sharper entrance bound at such a shift.

## 1. Two comparisons on blocks of 100

For a local clock $t$ use an excess $z\ge0$ with
$$
 z'\le\max(25,F(z))+c-s(t),\qquad z-t+c-1\equiv2^t p . \tag{2}
$$
An injection may use the 25 term alone, at any time. The table operation is to choose the greatest nonnegative input at or below the preceding ceiling in its prescribed residue, take the right side, then round down to the output residue. When no such input exists use 25 alone before adding $c-s(t)$. For magnitudes below 1000, $F$ is nondecreasing on each residue since adding 9 within this range gives at most two carries. Thus only one input is needed. In every table here the columns of consecutive ceilings are read just after each clock with units digit 9.

**Ordinary blocks.** On $t=0,\ldots,99$ use initial ceiling 35 at $c=0$ and 80 at $c=-1$.

| $c$ | $p$ | Output ceilings | Peak |
|---:|---:|---|---:|
|0|1|81, 97, 104, 93, 100, 89, 87, 85, 83, 72|114|
|0|2|70, 101, 96, 91, 104, 90, 94, 80, 75, 52|113|
|0|4|75, 91, 107, 87, 94, 92, 90, 88, 77, 39|124|
|0|5|91, 113, 117, 121, 107, 93, 88, 83, 87, 73|133|
|0|7|96, 112, 101, 99, 88, 95, 84, 91, 71, 51|122|
|0|8|67, 107, 111, 97, 92, 87, 91, 86, 81, 67|123|
|-1|1|91, 107, 87, 94, 92, 90, 88, 77, 39, 1|124|
|-1|2|107, 111, 97, 92, 87, 91, 86, 81, 67, 26|123|
|-1|4|103, 92, 99, 88, 95, 84, 91, 71, 51, 4|113|
|-1|5|101, 96, 91, 104, 90, 94, 80, 75, 52, 2|113|
|-1|7|97, 104, 93, 100, 89, 87, 85, 83, 72, 7|114|
|-1|8|95, 90, 103, 89, 93, 88, 83, 87, 73, 14|112|

For $c\le-1$ subtract $\delta=(-1-c)\bmod9$ from the state, $0\le\delta\le8$, and use the $-1$ row. Indeed $F(x+\delta)\le F(x)+2\delta$, a crossing from below $\delta$ uses at most the injection allowance since $F(x)\le16$ there, and the translated phase is correct. Thus the first case gives peak 133 and end at most 73, the second gives peak at most 132 and end at most 34, including translation.

**Initial blocks at coefficient one.** In (2) take $c=1$. We use two possible starts.

* Row A starts at $t=2$ with ceiling 34, reduced to 9 when $p=4$.
* Row B starts at $t=0$ with ceiling 98. Impose $z\le t+98$ on inputs through $t=99$.

The first two rows for each phase end with identical bounds at time 100. From there the numbered row $j$ uses clocks $100j,\ldots,100j+99$ with no additional restriction. The residue in these rows still uses the full clock $t$.

| Row | $p$ | Output ceilings | Peak |
|---|---:|---|---:|
|A|1|71, 105, 112, 101, 99, 88, 95, 84, 91, 71|122|
|B|1|107, 105, 112, 101, 99, 88, 95, 84, 91, 71|122|
|1|1|105, 112, 101, 99, 88, 95, 84, 91, 71, 51|122|
|A|2|60, 100, 113, 117, 121, 107, 93, 88, 83, 87|133|
|B|2|105, 100, 113, 117, 121, 107, 93, 88, 83, 87|133|
|1|2|100, 113, 117, 121, 107, 93, 88, 83, 87, 73|133|
|A|4|29, 81, 97, 104, 93, 100, 89, 87, 85, 83|114|
|B|4|101, 108, 115, 122, 111, 100, 89, 87, 85, 83|132|
|1|4|108, 124, 158, 192, 199, 188, 195, 184, 191, 171|213|
|2|4|205, 212, 201, 199, 188, 195, 184, 191, 171, 151|222|
|3|4|203, 192, 199, 188, 195, 184, 191, 171, 151, 95|213|
|4|4|93, 100, 89, 87, 85, 83, 72, 7, 5, 3|114|
|A|5|72, 103, 107, 111, 97, 92, 87, 91, 86, 81|123|
|B|5|99, 103, 107, 111, 97, 92, 87, 91, 86, 81|123|
|1|5|121, 161, 201, 196, 191, 204, 190, 194, 180, 175|213|
|2|5|206, 210, 205, 191, 204, 190, 194, 180, 175, 152|222|
|3|5|201, 196, 191, 204, 190, 194, 180, 175, 152, 84|213|
|4|5|97, 92, 87, 91, 86, 81, 67, 26, 3, -2|114|
|A|7|50, 102, 91, 107, 87, 94, 92, 90, 88, 77|124|
|B|7|95, 102, 91, 107, 87, 94, 92, 90, 88, 77|124|
|1|7|120, 136, 170, 204, 193, 200, 189, 187, 185, 183|214|
|2|7|208, 224, 258, 292, 299, 288, 295, 284, 291, 271|313|
|3|7|305, 312, 301, 299, 288, 295, 284, 291, 271, 251|322|
|4|7|303, 292, 299, 288, 295, 284, 291, 271, 251, 195|313|
|5|7|193, 200, 189, 187, 185, 183, 172, 107, 42, -5|214|
|A|8|57, 106, 110, 105, 91, 104, 90, 94, 80, 75|122|
|B|8|93, 106, 110, 105, 91, 104, 90, 94, 80, 75|122|
|1|8|106, 110, 105, 91, 104, 90, 94, 80, 75, 52|122|

The last listed output for each phase is at most 80 and the next block index is between 2 and 6. On the following blocks $t=100q+i$ the coefficient is $1-s(q)$ and the phase is $2^{100q}p$, still in $\mathcal U$. Use the ordinary blocks. The first has strictly negative coefficient and the zero-coefficient blocks, at powers of ten, are isolated. Thus the peak is at most 322 throughout. After time 600 every complete block has peak at most 133. At times 600 and 700 the endpoint bound is 34 since the immediately preceding block has strictly negative coefficient, or is the final listed block for $p=7$ at time 600.

## 2. From small entries at coefficient one

First take $c=1$ and floor 240. At clocks $0,\ldots,39$ use the unrestricted comparison $X'=G(\max(X,240))+1-s(i)$ from 240. Its ten-step ends are $335,424,513,611$. The function $G(X)$ is obtained from $X$ and the nonnegative $10^b\lfloor X/10^b\rfloor-1$ by the highest differing digit. Use the residue of (1) from ceiling 611 for clocks 40 through 99, allowing floor 240 before rounding at every step.

| $p$ | Output ceilings | Peak |
|---:|---|---:|
|1|666, 718, 797, 840, 901, 908|912|
|2|661, 710, 750, 808, 839, 906|907|
|4|687, 730, 800, 816, 850, 902|906|
|5|673, 740, 807, 847, 905, 918|922|
|7|681, 742, 812, 855, 907, 932|932|
|8|685, 716, 783, 841, 908, 939|941|

It follows that $v_{100}\le939$ if present.

For $N=10^n$ with $n\ge2$ use $i=N+t$, $0\le t<9N$. Then $s(i)=1+s(t)$. The excess $z=v-1000$ on its nonnegative portions follows (2) with $c=1$ and local phase $7p$. A crossing from below gives $z'\le26-s(t)$ since $F(999)=1026$. At $N=100$ the gap prevents a crossing through $t=2$ by the bound of 27 on digit sums below 1000. Hence row A applies. We verify its starting bound for every subsequent $N$ by induction.

Given row A at $N$, the peak up to $10N$ is at most 1322. On the last 20 steps the input is bounded by 1133 by the ordinary blocks. Put $i=10N-20+j$, $0\le j<20$. Here $s(i)\ge s(980+j)$ and $i\equiv980+j\bmod9$, with the same residues of the clock modulo 6. Thus the unrestricted comparison with floor 240 from 1133 at clocks $980,\ldots,999$ gives ten-step ends $1060,1000$. For $p=7$ the residue comparison on those same clocks gives
$$
\begin{array}{rrrrrrrrrr}
1118&1112&1099&1099&1098&1095&1088&1082&1069&1060\\
1050&1038&1031&1016&1003&994&993&990&983&977 .
\end{array}
$$
Here also use floor 240. Above 999 try the last four nonnegative candidates on the required residue, since $s(x)\le27$ up to 1133.

At the next power the first two steps therefore give $v\le1026,1034$ by $G(1000)=1026$ and $G(1026)=1035$. For $p=7$ the ceiling 977 instead gives $v\le1000,1009$ by taking the largest $F$ on the prescribed residue at each step. Precisely this phase has $7p\equiv4$. Thus row A always applies, including when the comparison is first entered during a later block.

For smaller coefficients, subtract the least nonnegative representative of $1-c$ modulo 9 from the state as in Section 1. No old state below that representative can cross it since $F(x)\le2x$. This proves the peak 1330.

## 3. The first strict lag estimate

Take $c=2$ with floor 216 and strict lag. On $i=300+t$, $0\le t<700$, put $z=v-200$. Since $s(i)=3+s(t)$ and $s(200+z)\le2+s(z)$, nonnegative excesses obey (2) at $c=1$ with phase $p$. Indeed $2^{300}\equiv1$ and $v-i+1\equiv z-t$. A fresh start has $z\le16$ if present, so its next update is covered by the injection term of (2) since $G(16)=23$. A crossing from below 200 is covered as well by $G(199)=218$. The lag condition gives $z\le t+98$, exactly the input for row B. Thus $v_{1000}\le234$.

For either of the small-entry statements we record the terminal comparison at $10^n$, $n\ge4$, from a peak 1330. On the last 250 steps use the unrestricted comparison
$$
 X'=G(\max(240,X))+2-s(i),\qquad 9750\le i<10000,\quad X_{9750}=1330 .
$$
Higher powers have greater costs there. The successive ten-step ends are
$$
 \begin{array}{rrrrrrrrrr}
1248&1144&1001&982&928&912&900&899&898&895\\
888&862&783&694&589&595&588&562&483&394\\
289&222&221&220&219 .
 \end{array}
$$
This gives the return for $c\le1$. For $c=2$, on $i=N+t$, $N=10^n$, $n\ge3$, $0\le t<9N$, the local coefficient is 1 and the phase is $7p$. The input at $N=1000$ is at most 234. Section 2 bounds the peak by 1330 on this interval and the last 250 steps restore the ceiling 240 at $10N$. Induction proves the strict lag assertion.

## 4. Larger floors

Take $c\le1$. The stated larger-floor bounds follow by strong induction on $r\ge3$. To see the peak, use the pivot $R=10^a$ and first take $3\le r\le25$. We have
$$
 10^r+(9a+1)10^4<R,\qquad 9a\le234.
$$
Thus no crossing is possible during the first $10^4$ clocks. On every subsequent block of that length, subtracting the clock prefix and $R$ from the state gives the excess coefficient $c+1-s(q)\le c$ for the nonzero prefix $q$, and the local phase remains in $\mathcal U$. Explicitly, the phase is $2^{q10^4}p$ because $R\equiv1$ and $q10^4\equiv s(q)$ modulo 9. A crossing injects at most $9a$ by $F(R-1)=R-1+9a$. The small-entry bound applies on each block, restoring the floor for the next.

For $r\ge26$ use $r'=\max(3,\lceil\log_{10}(9a)\rceil)$ and blocks of length $10^{L'}$ with $a',L'$ as in the assertion at $r'$. Then
$$
 r'<r,\qquad 10^r+(9a+1)10^{L'}<R,\qquad 2\cdot10^{a'}<R.
$$
For instance $r'\le3+\log_{10}r$ gives $L'\le15+2\log_{10}r$, enough from $r=26$ onwards. The preceding argument now applies by induction to the excess at floor $10^{r'}$.

Over the last $R$ steps before $10^n$, $n\ge2a+1$, the clock sum is at least $9(a+1)$ and the state sum at most $9a+1$. Such a portion decreases by at least 7 per step until it returns to the floor. This proves the return and completes the induction. For late entries at $c=2$ use blocks of length $10^L$ and remove the nonzero clock prefix alone. This reduces the coefficient to at most 1, giving the same peak and a return at each end.

## 5. Lag at arbitrary depth

At $3\le n\le24$, floor $9n$ is covered by Section 3, so the claimed fraction $1/4$ holds. For $n\ge25$ use strong induction and write $Q=10^{n-1}$ and $M=Q/10$. On the last $M$ clocks before $Q$ subtract $9M$ from both position and clock. The initial excess is absent by strict lag. Crossings into the excess give at most $9(n-2)$ by the digit bound at $9M-1$, and original starts are below the pivot. Thus the translated strict lag comparison, still at $c=2$ in a unit phase, has endpoint at most $M/4$ by induction. This gives
$$
 v_Q\le Q-3M/4 .
$$

On $i=lQ+t$, $1\le l\le9$, the excess over $Q$ has local coefficient $3-l$ and a unit phase. Its fresh entries are at most $9(n-1)$. Put $r=\max(3,\lceil\log_{10}(9n)\rceil)$, with $a,L$ of Section 4. Then $(9n+2)10^L<3M/4$ and $2\cdot10^a<Q$, using $L\le15+2\log_{10}n$ for $n\ge25$. The gap delays every first crossing on $l=1$ beyond the late threshold. A fresh start in this part has an even larger gap. The late estimate and the subsequent bounds at $c\le1$ give $v_{10Q}\le Q+2\cdot10^a<2Q$. This proves the last assertion. $\square$
