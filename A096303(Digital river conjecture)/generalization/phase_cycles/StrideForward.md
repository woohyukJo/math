# Bounds for the even decimal clock

Use the notation of [StrideExit](StrideExit.md). The clock $t=2i$ increases by two per update. We use a comparison
$$
 v'\le F(v)+c-s(t),\qquad v-t+c-2\equiv 2^{t/2}p\pmod9. \tag{1}
$$
States are nonnegative, a negative output ends the run, and a floor $H$ permits a fresh start at any clock up to size $H$. The two phase sets are $A=\{1,4,7\}$ and $B=\{2,5,8\}$. Call a run lagging if $v<t$ at all its inputs with $t\equiv0,2,4\bmod10$.

**Estimates.**

1. With floor 216, the cases $p\in A,c\le1$ and $p\in B,c\le2$ have peak at most 2350. They return to the floor at $10^n$ for $n\ge5$.
2. With floor 216, a lagging run at $p\in A,c=2$ has value at most 440 at 1000, and at most 188 at every $10^n$ with $n\ge4$.
3. For the cases of part 1 with floor $10^r$, $r\ge3$, put $a=\max(7,r+1)$ and $L=2a+1$. The peak is below $2\cdot10^a$ and there is a return to the floor at $10^n$ for $n\ge L$. The same peak holds at $p\in A,c=2$ for entries only at $t\ge10^L$.
4. At $p\in A,c=2$, a lagging run with floor $9n$ has endpoint at most $10^n/2$ at $10^n$, $n\ge3$.

The first two estimates use a common comparison over 500 updates. We give the finite arithmetic and then the argument covering arbitrarily long words.

## 1. How to read the comparisons

For an ordinary row with ceiling $V$, take the maximum of the incoming ceiling and 216 at each input, enforcing any lag test afterwards. Round down to the residue in (1) and take the greatest $F$ on that residue up to the rounded ceiling. Below 1000 only the greatest input is needed, since adding 9 within this range causes at most two carries. Up to 3000 it suffices to try the last four inputs since the digit sum does not exceed 29. Then add $c-s(t)$. Rows marked “all” omit the residue restriction and use $G$ as in StrideExit.

An injection row uses no input floor. It allows an upper output $25+c-s(t)$ at any step, rounded down to the output residue. Thus take the larger of 25 and the greatest eligible $F$ before adding $c-s(t)$ and rounding. If the state is absent or the previous ceiling is negative, use just 25. In both rules a negative ceiling excludes any continuing nonnegative state.

In the specification, $[a,b)$ means the even inputs beginning at $a$ and ending at $b-2$. Each output list gives the ceilings at successive multiples of the spacing, ending at $b$. For example row X begins at input 20 and lists the first ceiling at 50. The peak column counts outputs, excluding the initial ceiling.

| Row | Clocks | $c$ | $V$ | Rule | Spacing |
|---|---|---:|---:|---|---:|
|I|$[0,1000)$|1|25|injection|50|
|II|$[0,100)$|1|500|ordinary|10|
|III|$[300,1000)$|2|299|ordinary with lag test|50|
|IV|$[8700,9000)$|1|1341|ordinary|50|
|V|$[0,1000)$|1|996|ordinary|50|
|VI|$[40,100)$|2|absent|injection|10|
|VII|$[8500,9000)$|1|2341|ordinary|50|
|VIII|$[0,1000)$|$-8$|897|ordinary|50|
|IX|$[0,220)$|2|216|ordinary|20|
|X|$[20,760)$|1|absent|injection|50|
|XI|$[960,1000)$|2|1133|ordinary|10|
|XII|$[0,1000)$|$-16$|2350|ordinary|50|

| Row | $p$ | Ceilings | Peak |
|---|---:|---|---:|
|I|1|107, 87, 123, 82, 94, 86, 101, 54, 90, 40, 7, -1, 5, 3, 3, -2, 1, -7, -1, -3|132|
|I|2|100, 91, 122, 89, 90, 78, 103, 58, 89, 29, 3, 0, 7, -2, 2, -4, 6, -6, 1, -8|133|
|I|4|113, 90, 201, 193, 298, 287, 323, 282, 294, 286, 301, 254, 290, 240, 189, 55, -2, -4, 5, 0|332|
|I|5|106, 85, 191, 191, 222, 189, 190, 178, 203, 158, 189, 129, 94, 1, -1, -1, 3, -3, -2, -5|233|
|I|7|119, 93, 198, 187, 223, 182, 194, 186, 201, 154, 190, 140, 89, 0, 6, -5, 4, -1, 2, -6|232|
|I|8|130, 97, 206, 185, 291, 291, 322, 289, 290, 278, 303, 258, 289, 229, 194, 47, 0, 0, 4, -2|333|
|II|1|556, 613, 651, 702, 737, 782, 814, 835, 864, 897|897|
|II|2|552, 602, 632, 670, 712, 747, 792, 815, 836, 865|865|
|II|4|535, 589, 621, 651, 698, 740, 775, 802, 816, 828|830|
|II|5|531, 578, 629, 673, 700, 714, 735, 764, 797, 805|813|
|II|7|541, 592, 636, 690, 713, 734, 763, 796, 804, 813|815|
|II|8|537, 590, 635, 685, 715, 744, 777, 794, 812, 826|826|
|III|1|316, 287, 323, 282, 294, 286, 301, 254, 290, 240, 207, 190, 196, 194|332|
|III|4|340, 299, 419, 393, 498, 487, 523, 482, 494, 486, 501, 454, 490, 440|532|
|III|7|319, 293, 398, 387, 423, 382, 394, 386, 401, 354, 390, 340, 289, 191|432|
|IV|1|1148, 894, 858, 655, 433, 182|1334|
|IV|4|1154, 924, 873, 595, 367, 185|1331|
|IV|7|1133, 882, 861, 625, 454, 188|1337|
|V|2|1099, 1090, 1130, 1097, 1206, 1185, 1291, 1291, 1322, 1289, 1290, 1278, 1303, 1258, 1289, 1229, 1194, 1047, 1000, 991|1333|
|V|5|1114, 1084, 1199, 1190, 1230, 1197, 1306, 1285, 1391, 1391, 1422, 1389, 1390, 1378, 1403, 1358, 1389, 1329, 1294, 1147|1433|
|V|8|1120, 1096, 1214, 1184, 1299, 1290, 1330, 1297, 1406, 1385, 1491, 1491, 1522, 1489, 1490, 1478, 1503, 1458, 1489, 1429|1533|
|VI|2|9, 8, 17, 4, 7, 9|22|
|VI|5|24, 29, 32, 16, 4, 3|43|
|VI|8|12, 14, 11, 10, 10, 6|23|
|VII|2|2240, 1973, 1992, 1908, 1879, 1762, 1640, 1337, 1086, 849|2336|
|VII|5|2237, 1994, 1989, 1929, 1894, 1747, 1637, 1385, 1155, 897|2342|
|VII|8|2234, 1988, 1986, 1941, 1882, 1705, 1625, 1361, 1125, 864|2342|
|VIII|all|1006, 1001, 1005, 1000, 1004, 999, 1003, 998, 1002, 997, 1001, 994, 1000, 974, 999, 939, 897, 736, 639, 331|1017|
|IX|2|304, 354, 395, 418, 423, 518, 604, 654, 695, 718, 831|831|
|IX|5|280, 357, 416, 448, 498, 602, 670, 747, 815, 865, 987|987|
|IX|8|301, 324, 374, 406, 393, 470, 547, 615, 665, 706, 801|801|
|X|2|99, 106, 106, 110, 95, 105, 84, 91, 91, 32, 8, 9, 6, 4, 4|133|
|X|5|12, 22, 100, 98, 89, 93, 96, 70, 85, 29, 2, 6, 0, 10, -2|114|
|X|8|33, 28, 94, 113, 101, 99, 90, 94, 97, 17, 5, 12, 3, 7, 1|132|
|XI|2|1097, 1066, 1024, 990|1128|
|XI|5|1085, 1060, 1003, 984|1125|
|XI|8|1082, 1045, 991, 996|1122|
|XII|all|2203, 1972, 1998, 1886, 1894, 1667, 1491, 1139, 939, 631, 376, 187, 191, 186, 190, 185, 189, 184, 188, 183|2351|

For any decrease of coefficient by $e\ge0$, subtract $\delta=e\bmod9$, $0\le\delta\le8$, from the state. The residue is correct, and $F(x+\delta)\le F(x)+2\delta$ proves the translated comparison. In the injection rows a crossing from below $\delta$ is covered by 25. In an ordinary row with original comparison coefficient at most 2 such a crossing gives at most 0 in translated coordinates, so one can restart. In particular row I at any coefficient at most one gives peak at most 341 and end at most 8 if started up to 25. At coefficient one its endpoints at 700, 900 and 1000 are at most 240, 0 and 0 respectively.

In all block translations below, a change $t=t_0+j$ changes the phase to $2^{t_0/2}p$ when the coefficient and position are shifted by the corresponding digit sums. The blocks start at multiples of 100, so this phase stays in the original set. Subtracting a position pivot $D$ increases the upper coefficient by $s(D)$ by subadditivity.

## 2. Coefficient one and the lagging case

At coefficient one, even an initial ceiling 500 with subsequent floor 216 gives peak 1341 for all unit phases. Row II gives the bound 897 at 100. On $t=100+j$ through the output at 1000 the excess over 1000 follows row I, since $s(t)=1+s(j)$. A crossing from below injects at most $26-s(j)$ by $G(999)=1026$. The excess starts absent, returns at most at zero after this portion of length 900, and has peak at most 333. On each following block $t=1000q+j$ of length 1000 the excess coefficient is $2-s(q)\le1$ with the same injection allowance. Row I applies successively. This proves the peak.

For a lagging run in $A$ at coefficient two, row III applies beginning at 300 by the lag test. It gives $v_{1000}\le440$. Now use $t=N+j$, $N=10^n$, $n\ge3$, $0\le j<9N$. The local coefficient becomes one. Starting at most at 440 gives the peak just proved, and the last 300 clocks before $10N$ return at most at 188 by row IV. Indeed the costs on that portion of the translated word are at least those in row IV, and the difference in the clock origins by $9N-9000$ preserves the phase and residue. This proves part 2.

## 3. The larger initial ceiling in phase set $B$

First consider the interval $0\le t<9000$ at coefficient one with initial ceiling 996 and floor 216. Row V gives $v_{1000}\le1429$. On $t=1000+j$ the excess $z=v-2000$ has coefficient two with injection bound $27-s(j)$ since $G(1999)=2027$. In the first 20 updates it cannot be reached: below 2000 the increment is at most 28, and $1429+20\cdot28<2000$. Thus row VI applies, giving $z\le9$ at $j=100$. On $100\le j<1000$ remove a prefix of weight one. Row I then suffices, ending with $z\le0$. On $1000\le j<8000$ each length-1000 block has coefficient at most one after removal of its prefix. Every new original entry is below 2000. We have proved the peak $2000+341=2341$ throughout. Row VII on the last 500 clocks gives $v_{9000}\le897$. Its independent output bound for some intermediate clocks is one larger than the already proved peak, which causes no problem for the endpoint.

For a full interval of length 10000 at coefficient one, the remaining 1000 clocks have coefficient $-8$ after subtracting 9000. Row VIII gives peak 1017 there and endpoint at most 331. In particular this full comparison works with the initial ceiling 996 and returns below that ceiling even after translation to any smaller coefficient.

## 4. Coefficient two in phase set $B$

Begin with floor 216. Row IX gives $v_{220}\le987$. Write $t=200+j$, $20\le j<800$. On this portion $s(t)=2+s(j)$, so the excess over 1000 follows the injection rule at coefficient one. Row X therefore applies from absence at 20 and gives $v_{960}\le1004$. Use row XI from the relaxed ceiling 1133 to obtain $v_{1000}\le996$.

For $t=1000+j$, $0\le j<9000$, use Section 3 at coefficient one. This gives peak 2341 and endpoint at most 897. Each following length-10000 block with nonzero prefix has coefficient at most one, so Section 3 supplies the peak 2349 after translation, with endpoints at most 339. Decreasing the original coefficient need not add another translation to this bound: up to 10000 translate the coefficient-two comparison once, and on each subsequent block translate directly from coefficient one. Thus 2350 suffices throughout, also including Section 2. On the last 1000 clocks before $10^n$, $n\ge5$, the effective coefficient is at most $2-18=-16$. Row XII returns below 216, proving part 1.

## 5. Larger floors and lag

For part 3 use strong induction on $r$. Take $P=10^a$. For $3\le r\le23$ there is no crossing of $P$ through clock $10^5$, since
$$
 10^r+(9a+2)10^5/2<P .
$$
On every subsequent length-$10^5$ block remove the nonzero clock prefix and use the excess over $P$. Its coefficient is at most the original coefficient and its phase stays in the same set. At a crossing the excess is at most $9a\le216$, by $G(P-1)=P-1+9a$ and the nonzero clock prefix. Part 1 gives the required peak and a return to 216 at each end.

For $r\ge24$ take $r'=\max(3,\lceil\log_{10}(9a)\rceil)$ and use blocks of length $10^{L'}$ with $a',L'$ as in the assertion at $r'$. Then
$$
 r'<r,\quad 10^r+(9a+2)10^{L'}/2<P,\quad 2\cdot10^{a'}<P,
$$
using $r'\le3+\log_{10}r$ and $L'\le15+2\log_{10}r$. The induction hypothesis now applies to each block of the excess. For the return at $10^n$, $n\ge L$, the final $P/2$ updates have costs at least $9(a+1)$ and state sums at most $9a+1$. A continuing run loses at least 6 per step, enough for the return. This completes the induction. Late entries in $A$ at coefficient two are covered by removing the nonzero prefix on each length-$10^L$ block.

For part 4, the small lag estimate covers $3\le n\le24$. For $n\ge25$ use strong induction and put $Q=10^{n-1}$, $M=10^{n-2}$. On the last $M$ even clock units before $Q$ subtract $9M$ from both clock and position. The excess starts absent by the test at local zero. Crossing entries are at most $9(n-2)$ and original starts are below the pivot. The phase set and lag tests persist. Thus $v_Q\le9M+M/2=Q-M/2$ when present.

On $t=lQ+j$, $1\le l\le9$, use the excess over $Q$ with coefficient $3-l$ and entries at most $9(n-1)$. Put $r=\max(3,\lceil\log_{10}(9n)\rceil)$ with $a,L$ from part 3. Then $(9n+2)10^L<M/2$ and $2\cdot10^a<Q$ since $L\le15+2\log_{10}n$ and $n\ge25$. The gap ensures that any first crossing on $l=1$ is late. The remaining blocks have coefficient at most one. We obtain $v_{10Q}\le Q+2\cdot10^a<2Q$, proving the stated lag estimate. $\square$
