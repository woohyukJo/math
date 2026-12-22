# The intermediate lag estimate for decimal units

> **Historical note.** This fixed gap supports [UnitSeed](UnitSeed.md). See [DecimalPassage](../../base10/notes/DecimalPassage.md) for the estimates used in the current unit proof.

Take $s=s_{10}$, $F(x)=x+s(x)$. Use the unit phases and comparison notation of [UnitForward](../../base10/notes/UnitForward.md).

**Lemma.** For $P=10^5$, allow nonnegative runs with
$$
 v_{i+1}\le F(v_i)+2-s(i),\qquad v_i-i+1\equiv2^i p\pmod9,\qquad p\in\mathcal U .
$$
Assume $v_i\le i-2$ on all inputs, and permit starts of size at most 40000 at arbitrary clocks. At every power $N=10^n$ with $n\ge5$ reached by such a run the endpoint satisfies $v_N<P$.

We will keep a stronger gap at these powers. The phase to use locally at **each** such $N$ is $p'=2^N p=7p$ modulo 9.

## 1. At the first power

On the last 10000 clocks before $P$ translate both position and clock by 90000. The excess starts absent by strict lag. Each crossing into it has size at most 36 by $F(89999)=89999+44$. The original entries are below 90000. The strict comparison at depth 4 in UnitForward gives $v_P\le92500$ if present. Since each increment is at most 47 while below $P$, we have $v<P$ through the next 108 steps, also in the case of a fresh start there.

## 2. After a gap

Suppose $v<P$ through clock $N+108$ when present on $[N,N+108]$. On $i=N+t$, $0\le t<9N$, write $z=v-P$. A crossing injects at most $45-s(t)$ since $s(N+t)=1+s(t)$ and $F(P-1)=P+44$. While nonnegative, $z$ therefore has the comparison
$$
 z'\le\max(43,F(z))+2-s(t),\qquad z-t+1\equiv2^t p'\pmod9 .
$$
Use the injection alone if absent. From absence at $t=108$, the scalar rule in UnitForward, Section 1, gives the following ceilings through $t=300$. Read the outputs after the clock with each units digit 9, beginning with 109. No output exceeds 214.

| $p'$ | Consecutive ceilings |
|---:|---|
|1|32, 75, 91, 107, 87, 94, 92, 90, 88, 77, 120, 136, 170, 204, 193, 200, 189, 187, 185, 183|
|2|27, 67, 107, 111, 97, 92, 87, 91, 86, 81, 121, 161, 201, 196, 191, 204, 190, 194, 180, 175|
|4|35, 96, 112, 101, 99, 88, 95, 84, 91, 71, 105, 112, 101, 99, 88, 95, 84, 91, 71, 51|
|5|30, 79, 101, 96, 91, 104, 90, 94, 80, 75, 106, 110, 105, 91, 104, 90, 94, 80, 75, 52|
|7|29, 81, 97, 104, 93, 100, 89, 87, 85, 83, 108, 124, 158, 192, 199, 188, 195, 184, 191, 171|
|8|33, 91, 113, 117, 121, 107, 93, 88, 83, 87, 100, 113, 117, 121, 107, 93, 88, 83, 87, 73|

For $300\le t<1000$ write $w=z-200$ and $j=t-300$. A nonnegative excess follows (2) of UnitForward at coefficient one and phase $p'$, using $s(300+j)=3+s(j)$, $s(200+w)\le2+s(w)$ and $2^{300}\equiv1\bmod9$. An entry into $z$ is below 200 and any crossing of 200 from below is covered by the injection 25 since $G(199)=218$. From $z_{300}\le183$ in the local clock, $G(183)=196$ and $G(195)=210$ give $z_{301}\le195$ and $z_{302}\le208$. Thus row A of UnitForward applies to $w$, including its sharper input at phase 4. In particular $z\le522$ and $z_{1000}\le234$.

On subsequent segments $t=D+j$, $D=10^a\ge1000$, $0\le j<9D$, the rule on $z$ has coefficient one after the shift by $D$, with new positive entries bounded by 45. Section 2 of UnitForward gives the peak 1330, with return to 240 before every next power by its terminal comparison. Truncate the last such segment at $t=9N$. Hence $v\le P+1330$ throughout.

## 3. The last 330 steps and the first 108

Near the next power $10N$ put $i=10N-1-u$, $y=P-1-v$. Start at $u=329$ with $y\ge-1331$. The input residue and lower update are
$$
 y\equiv u+1-2^{-1-u}p',\qquad
 y'\ge\begin{cases}
 F(y)+7-s(u),&y\ge0,\\
 y+51-s(-1-y)-s(u),&y<0 .
 \end{cases} \tag{1}
$$
Indeed the constants are at least $9(n+1-5)-2$ and $9(n+1)-3$ respectively. At $10N+t$ use
$$
 y\equiv-t-2^t p',\qquad y'\ge F(y)-46+s(t) \quad(y\ge0). \tag{2}
$$
Here $2^{10N}\equiv2^N\bmod9$.

For each step round up to the residue and take the least right side. It suffices to try the first six inputs of each available sign. The variation of digit sum is at most 45 for nonnegative inputs below $P$ and at most 27 for $-1-y\le1330$. Original fresh entries have gap at least 59999 and cannot lower any of the displayed bounds. The first table records three consecutive lower bounds after groups of ten steps for each phase.

| Steps through | 1 | 2 | 4 | 5 | 7 | 8 |
|---:|---|---|---|---|---|---|
|30|-1028, -801, -520|-1035, -778, -494|-1040, -768, -487|-1011, -754, -470|-1043, -762, -472|-1041, -784, -509|
|60|-311, -39, 8|-282, -7, 16|-269, -6, 14|-258, -1, 13|-218, 9, 11|-261, -4, 19|
|90|28, 48, 104|12, 26, 85|16, 27, 92|18, 32, 73|22, 60, 134|24, 47, 115|
|120|151, 216, 299|144, 230, 325|157, 240, 350|132, 209, 313|208, 273, 401|183, 251, 355|
|150|427, 492, 557|456, 524, 592|469, 534, 608|426, 485, 544|502, 549, 641|468, 545, 631|
|180|640, 750, 869|660, 773, 904|673, 801, 902|630, 725, 856|724, 834, 971|708, 821, 961|
|210|1015, 1098, 1172|1026, 1121, 1198|1030, 1113, 1196|1005, 1073, 1150|1027, 1092, 1211|1065, 1151, 1255|
|240|1309, 1446, 1520|1320, 1460, 1537|1324, 1479, 1580|1281, 1412, 1453|1312, 1449, 1541|1368, 1535, 1621|
|270|1612, 1713, 1832|1641, 1763, 1912|1663, 1791, 1919|1530, 1625, 1756|1624, 1734, 1871|1698, 1820, 1960|
|300|1996, 2088, 2162|2025, 2120, 2224|2038, 2130, 2240|1914, 2054, 2158|2017, 2082, 2201|2073, 2150, 2281|
|330|2308, 2445, 2645|2355, 2540, 2752|2377, 2532, 2714|2289, 2438, 2623|2302, 2448, 2621|2412, 2552, 2737|

At the end $v<P$. The continuation (2) gives the next bounds after $10,20,\ldots,100,108$ updates.

| $p'$ | Lower bounds |
|---:|---|
|1|2386, 2127, 1886, 1690, 1449, 1244, 994, 825, 638, 469, 224|
|2|2487, 2231, 1966, 1773, 1571, 1342, 1077, 866, 691, 516, 286|
|4|2464, 2196, 1946, 1741, 1509, 1295, 1063, 858, 680, 511, 275|
|5|2349, 2075, 1846, 1617, 1370, 1105, 876, 701, 490, 279, 40|
|7|2353, 2067, 1853, 1621, 1380, 1130, 889, 720, 533, 319, 65|
|8|2472, 2198, 1951, 1740, 1502, 1282, 1044, 860, 676, 501, 262|

The lower comparisons stay positive over the 108 steps. For instance each displayed endpoint can be read forward: a block of ten steps starting above 460 cannot cross zero. In the final shorter blocks the same scalar rule applies directly. This restores the gap required in Section 2. Induction proves the lemma. $\square$
